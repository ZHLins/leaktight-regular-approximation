"""Finite cross-checks. Run with python -B test_construct.py, no packages."""
import copy
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path

from construct import load, synthesize, verify

if not __debug__:
    raise RuntimeError("Use without -O")
HOME = Path(__file__).resolve().parent
example = load(HOME / 'example.json')


def instance(mats, eps):
    return dict(dimension=len(mats[0]),
                letters={str(i): [[str(Q(x, sum(r))) for x in r] for r in m]
                         for i, m in enumerate(mats)}, epsilon=eps)


def check(data, depth, *, forced=False, extra=()):
    out = synthesize(data, max_length=6, max_states=4000, patterns_only=forced)
    assert out["status"] == "ok"
    verify(data, out)
    d = data['dimension']
    letters = data["letters"]
    assert out["symbols"] == sorted(letters)
    matrices = [[[Q(v) for v in row] for row in letters[s]] for s in sorted(letters)]
    eye = [[int(i == j) for j in range(d)] for i in range(d)]
    count = lower = upper = 0
    worst = Q(0)

    def run(w):
        m = eye
        s = out["start"]
        for a in w:
            m = [[sum(row[j] * matrices[a][j][k] for j in range(d))
                  for k in range(d)] for row in m]
            s = out["transition"][s][a]
        return s, m

    # A centre has a real word matrix but need not lead back to its labelled state.
    different = 0
    for i, label in enumerate(out["output"]):
        dest, matrix = run(label["representative"])
        assert matrix == [list(map(Q, row)) for row in label["matrix"]]
        different += dest != i

    def visit(w):
        nonlocal count, lower, upper, worst
        s, m = run(w)
        label = out["output"][s]
        dist = max(sum(abs(x-Q(y)) for x, y in zip(u, v))
                   for u, v in zip(m, label["matrix"]))
        assert dist <= Q(label["bound"]) < Q(data["epsilon"])
        worst = max(worst, dist)
        if "cut" in data:
            c = data["cut"]
            p = sum(m[c["initial"]][k] for k in set(c["final"]))
            x, y = Q(c["x"]), Q(c["y"])
            assert p < x+y or label["accept"]
            assert p > x or not label["accept"]
            lower += p == x
            upper += p == x+y
        count += 1
    for k in range(depth+1):
        for w in product(range(len(letters)), repeat=k):
            visit(w)
    for w in extra:
        visit(w)
    return dict(plan=out["certificate"], states=len(out["output"]), words=count,
                sample_max=str(worst), certificate_max=str(max(Q(r["bound"]) for r in out["output"])),
                hit_lower=lower, hit_upper=upper, centres_in_other_states=different)


def must_reject(call):
    try:
        call()
    except ValueError:
        return
    raise AssertionError("expected rejection")


def main():
    report = {}
    report["mix"] = check(example, 9)
    report["mix_patterns"] = check(example, 8, forced=True)
    assert report["mix_patterns"]["plan"]["mode"] == "patterns"
    boundary = dict(example, cut=dict(initial=0, final=[0], x="1/2", y="1/4"))
    report["both_boundaries"] = check(boundary, 7)
    assert report["both_boundaries"]["hit_lower"] * report["both_boundaries"]["hit_upper"]
    vacuous = dict(example, cut=dict(initial=1, final=[], x="7/8", y="1/4"))
    report["empty_final"] = check(vacuous, 4)
    report["empty_alphabet"] = check(dict(dimension=3, letters={}, epsilon="1/10"), 3)
    swap, unit = [[0, 1], [1, 0]], [[1, 0], [0, 1]]
    report["permutation"] = check(instance([swap, unit], "1/1000"), 8)
    # Waiting on the identity kills every fixed prefix/suffix solution at this precision.
    half = instance([[[1, 1], [0, 2]], unit], "1/2")
    report["waiting"] = check(half, 8, extra=[(1,)*80+(0,)*j+(1,)*80 for j in (1, 5, 125)])
    assert report["waiting"]["plan"]["mode"] == "patterns"
    assert report["waiting"]["centres_in_other_states"] == 204
    endpoints = instance([[[2,1,1,2], [0,4,2,0], [0,1,5,0], [0,0,0,6]],
                          [[1,2,2,1], [0,5,1,0], [0,2,4,0], [0,0,0,6]]], "3/4")
    report["transient_two_closed_classes"] = check(endpoints, 8)
    nested = instance([[[1,1,0], [0,2,0], [0,0,2]],
                       [[2,0,0], [0,1,1], [0,0,2]]], "1/4")
    for name, r in [("length_cap", synthesize(nested, max_length=2)),
                    ("state_cap", synthesize(example, max_states=1))]:
        assert r["status"] == "inconclusive"
        report[name] = r
    leak = instance([[[1,1,0], [0,2,0], [0,0,2]],
                     [[0,0,1], [1,0,0], [0,0,1]]], "1/8")
    paz = instance([[[1,0,1,0], [0,1,0,1], [0,0,2,0], [0,0,0,2]],
                    [[1,1,0,0], [1,1,0,0], [2,0,0,0], [0,2,0,0]]], "1/8")
    for name, x in [("three_state", leak), ("Paz", paz)]:
        m = synthesize(x, max_length=2)
        assert m["status"] == "leak"
        verify(x, m)
        report[name] = m["edge"]
    for wrong_index in (False, 0.0):
        broken = synthesize(leak)
        assert broken["edge"][0] == 0
        broken["edge"][0] = wrong_index
        must_reject(lambda: verify(leak, broken))
    report["rejected_leak_mutations"] = 2
    valid = load(HOME / "example.dfa.json")
    verify(example, valid)
    assert synthesize(example) == valid
    for mutate in (lambda m: m["output"][0].update(bound="1"),
                   lambda m: m["output"][0].update(accept=False),
                   lambda m: m["transition"][0].__setitem__(0, 0),
                   lambda m: m["certificate"].update(suffix=0)):
        broken = copy.deepcopy(valid)
        mutate(broken)
        must_reject(lambda: verify(example, broken))
    report["rejected_mutations"] = 4
    must_reject(lambda: synthesize(dict(example, epsilon=0.125)))
    must_reject(lambda: synthesize(dict(example, epsilon="1/4")))
    must_reject(lambda: synthesize(dict(example, letters={"a":[[1,1], [0,1]]})))
    # Neither a string nor keys of an object should be read as matrix entries.
    for bad in (["01", "10"], [{"0": 0, "1": 0}, [0, 1]], {"01": 0, "10": 0}):
        must_reject(lambda: synthesize(dict(example, letters={"a": bad})))
    report["invalid_inputs"] = 6
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
