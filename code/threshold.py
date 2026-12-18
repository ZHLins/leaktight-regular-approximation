"""Build a rational gap separator for the two-letter table in Section 6."""

import argparse
from bisect import bisect_right
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

CUT = Q(30165, 92416)
MAPS = ((Q(16, 19), Q(3, 76)), (Q(361, 384), Q(69, 1536)))
RHO = max(r for r, _ in MAPS)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def protected_cuts(tau, theta):
    """Invert only branches meeting [0,1] whose slope exceeds theta."""
    best = {}
    pending = [(tau, Q(1))]
    while pending:
        point, slope = pending.pop()
        if not 0 <= point <= 1 or slope <= theta or slope <= best.get(point, 0):
            continue
        # A larger slope at the same cut includes all extensions of a smaller one.
        best[point] = slope
        for r, t in MAPS:
            pending.append(((point - t) / r, slope * r))
    return sorted(best)


def parameters(x, gap, initial):
    require(gap > 0, "gap must be positive")
    require(0 <= initial <= 1, "initial probability must be in [0,1]")
    tau = x + gap / 2
    # Round gap^(2/13) upwards within a factor 9/8 for 0 < gap <= 1.
    theta = Q(1)
    while (theta * Q(8, 9))**13 >= gap**2:
        theta *= Q(8, 9)
    delta = (1 - RHO) * gap / (2 * theta)
    return tau, delta, protected_cuts(tau, theta)


def build(x=CUT, gap=Q(1, 32), initial=Q(0)):
    x, gap, initial = map(Q, (x, gap, initial))
    tau, delta, cuts = parameters(x, gap, initial)
    # Project onto the union of the ordinary mesh and the protected cuts.
    # Only reachable points are materialized.
    points, index, steps = [], {}, []

    def state(p):
        j = bisect_right(cuts, p)
        score = max((p // delta) * delta, cuts[j - 1] if j else Q(0))
        if score not in index:
            index[score] = len(points)
            points.append(score)
        return index[score]

    start = state(initial)
    while len(steps) < len(points):
        p = points[len(steps)]
        steps.append([state(r * p + t) for r, t in MAPS])
    return {"x": str(x), "gap": str(gap), "initial": str(initial),
            "alphabet": ["A", "B"], "start": start, "next": steps,
            "scores": list(map(str, points)), "accept": [p >= tau for p in points]}


def verify(machine, x=CUT, gap=Q(1, 32), initial=Q(0)):
    """Check local rounding obligations for all words, allowing state renumbering."""
    x, gap, initial = map(Q, (x, gap, initial))
    require(isinstance(machine, dict) and machine.get("alphabet") == ["A", "B"],
            "expected a machine on A and B")
    for key, value in (("x", x), ("gap", gap), ("initial", initial)):
        require(machine.get(key) == str(value), f"wrong {key}")
    tau, delta, cuts = parameters(x, gap, initial)
    rows, flags, scores = (machine.get(k) for k in ("next", "accept", "scores"))
    require(all(isinstance(v, list) for v in (rows, flags, scores))
            and len(rows) == len(flags) == len(scores) > 0, "invalid table sizes")
    require(all(isinstance(s, str) for s in scores), "expected rational scores")
    points = list(map(Q, scores))
    require(all(0 <= p <= 1 for p in points), "score outside [0,1]")

    def check_round(p, target):
        require(type(target) is int and 0 <= target < len(points), "invalid state")
        q = points[target]
        require(0 <= p - q <= delta, f"invalid rounding to state {target}")
        require(bisect_right(cuts, p) == bisect_right(cuts, q),
                f"crossed a protected cut on rounding to state {target}")

    check_round(initial, machine.get("start"))
    for i, (p, row, flag) in enumerate(zip(points, rows, flags)):
        require(flag is (p >= tau), f"wrong decision at state {i}")
        require(isinstance(row, list) and len(row) == 2, f"bad row {i}")
        for (r, t), target in zip(MAPS, row):
            check_round(r * p + t, target)


def compact(machine):
    """Minimize the language chosen by build(), keeping no rational readouts."""
    flags, rows = machine["accept"], machine["next"]
    classes = list(map(int, flags))
    while True:
        ids = {}
        refined = []
        for label, (a, b) in zip(classes, rows):
            key = label, classes[a], classes[b]
            refined.append(ids.setdefault(key, len(ids)))
        if refined == classes:
            break
        classes = refined
    representatives = {c: i for i, c in enumerate(classes)}
    reps = [representatives[i] for i in range(len(representatives))]
    return {"alphabet": ["A", "B"], "start": classes[machine["start"]],
            "next": [[classes[j] for j in rows[i]] for i in reps],
            "accept": [flags[i] for i in reps]}


def check_equivalent(machine, dfa):
    """Check the product from the two starts, including the empty word."""
    require(isinstance(dfa, dict) and dfa.get("alphabet") == ["A", "B"], "bad DFA alphabet")
    flags, rows = dfa.get("accept"), dfa.get("next")
    require(isinstance(flags, list) and isinstance(rows, list) and len(flags) == len(rows),
            "inconsistent DFA tables")

    def valid(i):
        return type(i) is int and 0 <= i < len(rows)

    require(valid(dfa.get("start")), "bad DFA start")
    require(all(isinstance(r, list) and len(r) == 2 and all(map(valid, r)) for r in rows),
            "bad DFA transition")
    pending, seen = [(machine["start"], dfa["start"])], set()
    while pending:
        i, j = pending.pop()
        if (i, j) in seen:
            continue
        seen.add((i, j))
        require(machine["accept"][i] is flags[j], "DFA changes a decision")
        pending.extend(zip(machine["next"][i], rows[j]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=Q, default=CUT, help="lower threshold (default 30165/92416)")
    parser.add_argument("--gap", type=Q, default=Q(1, 32), help="positive gap (default 1/32)")
    parser.add_argument("--initial", type=Q, default=Q(0), help="initial probability (default 0)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("-o", "--output", type=Path, help="save the machine as JSON")
    mode.add_argument("--verify", type=Path, help="check a machine against these parameters")
    parser.add_argument("--dfa", type=Path, help="save a compact DFA, or check it with --verify")
    args = parser.parse_args()
    if args.output and args.dfa and args.output.resolve() == args.dfa.resolve():
        parser.error("use different files for the rounding certificate and the compact DFA")
    params = args.x, args.gap, args.initial
    if args.verify:
        machine = json.loads(args.verify.read_text(encoding="utf-8"))
    else:
        machine = build(*params)
    verify(machine, *params)
    if args.dfa and args.verify:
        dfa = json.loads(args.dfa.read_text(encoding="utf-8"))
    else:
        dfa = compact(machine)
    check_equivalent(machine, dfa)
    if args.dfa and not args.verify:
        args.dfa.write_text(json.dumps(dfa, indent=2) + "\n", encoding="utf-8")
    if args.output:
        args.output.write_text(json.dumps(machine, indent=2) + "\n", encoding="utf-8")
    print(f"Verified {len(machine['next'])} rounding states, {len(dfa['next'])} DFA states "
          f"for u={args.initial}, "
          f"reject at or below {args.x}, accept at or above {args.x + args.gap}.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, ZeroDivisionError, OSError) as exc:
        sys.exit(str(exc))
