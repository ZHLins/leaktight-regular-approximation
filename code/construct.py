"""Certified finite-state approximation of rational stochastic word products.

Python >= 3.10, standard library only.  The matrix convention is P(xy)=P(x)P(y).
See README.md for the termination argument and certificate semantics.
"""
import argparse
from collections import deque
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import sys


def require(test, reason):
    if not test:
        raise ValueError(reason)


def rational(x):
    require(type(x) in (int, str), "use integer or quoted rational, e.g. \"3/7\"")
    return Q(x)


def eye(d):
    return tuple(tuple(Q(i == j) for j in range(d)) for i in range(d))


def mul(a, b):
    cols = tuple(zip(*b))
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in cols)
                 for row in a)


def support(m):
    return tuple(frozenset(i for i, x in enumerate(row) if x) for row in m)


def compose(e, f):
    return tuple(frozenset.union(*(f[i] for i in row)) for row in e)


def as_json(e):
    return [sorted(row) for row in e]


def find_leak(alphabet, identity):
    """Close FGKO pairs. Only accept a witness if BOTH relations are idempotent."""
    pairs = list(dict.fromkeys((e, e) for e in [identity, *alphabet]))
    seen = set(pairs)

    def add(low, high):
        pair = (low, high)
        if pair not in seen:
            seen.add(pair)
            pairs.append(pair)

    # Iteration includes appended entries. The later index handles both orders.
    for t, (u, e) in enumerate(pairs):
        if compose(u, u) == u and compose(e, e) == e:
            rec = {i for i, row in enumerate(u) if all(i in u[j] for j in row)}
            for i in sorted(rec):
                missing = (e[i] - u[i]) & rec
                if missing:
                    return dict(status="leak", low=as_json(u), high=as_json(e),
                                edge=[i, min(missing)])
            add(tuple(row & rec for row in u), e)
        for j in range(t + 1):
            v, f = pairs[j]
            add(compose(u, v), compose(e, f))
            if j != t:
                add(compose(v, u), compose(f, e))
    return None


def l1(x, y):
    return sum(abs(a-b) for a, b in zip(x, y))


def penalty(u, v, e, centre):
    # Unknown middle M has support e.  Each row of M V is in a convex hull.
    # centre = V in the grammar, or the known representative middle times V.
    diam = [max(l1(v[k], centre[j]) for k in row) for j, row in enumerate(e)]
    return max(sum(x*y for x, y in zip(row, diam)) for row in u)


class Task:
    def __init__(self, data):
        d = self.d = data["dimension"]
        require(type(d) is int and d > 0, "invalid dimension")
        letters = data["letters"]
        require(isinstance(letters, dict), "letters must be a JSON object")
        self.symbols = sorted(letters)
        self.alphabet = range(len(letters))
        self.matrices = []
        for name in self.symbols:
            rows = letters[name]
            require(isinstance(rows, list) and len(rows) == d and
                    all(isinstance(row, list) and len(row) == d for row in rows),
                    "expected a square JSON array of arrays for " + name)
            m = tuple(tuple(map(rational, row)) for row in rows)
            require(all(min(r) >= 0 and sum(r) == 1 for r in m),
                    "invalid stochastic matrix " + name)
            self.matrices.append(m)
        self.eps = rational(data["epsilon"])
        require(self.eps > 0, "nonpositive epsilon")
        self.cut = None
        if "cut" in data:
            c = data["cut"]
            i, f = c["initial"], c["final"]
            x, y = rational(c["x"]), rational(c["y"])
            require(isinstance(f, list) and all(type(a) is int and 0 <= a < d
                                                for a in [i, *f]), "invalid readout")
            require(x >= 0 and y > 0 and 2*self.eps <= y, "require x >= 0 and y >= 2 epsilon")
            self.cut = i, frozenset(f), x + y / 2
        self.unit = eye(d)
        self.letter_rel = [support(a) for a in self.matrices]
        self.rel = [support(self.unit)]
        self.reps = [()]
        self.step = []
        ids = {self.rel[0]: 0}
        # Ordinary support monoid with one shortest representative for each element.
        for i, e in enumerate(self.rel):
            nxt = []
            for a, f in enumerate(self.letter_rel):
                g = compose(e, f)
                if g not in ids:
                    ids[g] = len(self.rel)
                    self.rel.append(g)
                    self.reps.append(self.reps[i] + (a,))
                nxt.append(ids[g])
            self.step.append(nxt)

    def matrix(self, word):
        m = self.unit
        for a in word:
            m = mul(m, self.matrices[a])
        return m

    def label(self, word, err):
        require(0 <= err < self.eps, "uncertified output")
        m = self.matrix(word)
        out = dict(representative=list(word), bound=str(err),
                   matrix=[list(map(str, row)) for row in m])
        if self.cut is not None:
            i, f, mid = self.cut
            out["accept"] = sum(m[i][k] for k in f) > mid
        return out


class Ends:
    """Fast plan. Keep a prefix, the support of the middle, and a suffix."""
    def __init__(self, task, p, q):
        self.t, self.p, self.q = task, p, q
        self.cert = dict(mode="ends", prefix=p, suffix=q)
        self.start = ((), None if p+q else 0, ())

    def step(self, node, a):
        u, s, v = node
        if s is None:
            w = u + (a,)
            if len(w) < self.p+self.q:
                return w, None, ()
            return w[:self.p], 0, w[self.p:]
        tail = v + (a,)
        return u, self.t.step[s][tail[0]], tail[1:]

    def result(self, node):
        u, s, v = node
        if s is None:
            return u, Q(0)
        w = self.t.reps[s]
        right = self.t.matrix(v)
        err = penalty(self.t.matrix(u), right, self.t.rel[s], self.t.matrix(w+v))
        return (u+w+v, err) if err < self.t.eps else None


class Patterns:
    """Finite acyclic grammar and subset construction, with no length cap on gaps."""
    def __init__(self, task, n):
        self.t, self.n = task, n
        self.cert = dict(mode="patterns", length=n)
        self.limit = task.eps / (n+1)
        self.mat = {(): task.unit}
        self.gaps = {}
        self.branches = {}
        self.err = {(): Q(0)}
        stacks = set()
        grammar, inside = {}, {}
        # Stack tokens L (letter), G (gap DFA), B (finite choice), F (output).
        stacks.add((("G", frozenset([0]), 0), ("F", ())))
        for size in range(1, n+1):
            for w in product(task.alphabet, repeat=size):
                self.mat[w] = mul(self.mat[w[:-1]], task.matrices[w[-1]])
                if size == 1:
                    grammar[w], inside[w] = (("L", w[0]),), Q(0)
                else:
                    alts, cost = set(), Q(0)
                    for j in range(1, size):
                        u, v = w[:j], w[j:]
                        gap, charge = self.gap(u, v)
                        alts.add(grammar[u] + gap + grammar[v])
                        cost = max(cost, inside[u] + charge + inside[v])
                    inside[w] = cost
                    if len(alts) == 1:
                        grammar[w] = next(iter(alts))
                    else:
                        self.branches[w] = alts
                        grammar[w] = (("B", w),)
                pre, x = self.gap((), w)
                post, y = self.gap(w, ())
                self.err[w] = inside[w] + x + y
                stacks.add(pre + grammar[w] + post + (("F", w),))
        self.start = self.close(stacks)

    def gap(self, u, v):
        U, V = self.mat[u], self.mat[v]
        scores = [penalty(U, V, e, V) for e in self.t.rel]
        allowed = frozenset(i for i, x in enumerate(scores) if x < self.limit)
        # 0 (identity) always qualifies. Trim supports that can never reach a final.
        if allowed not in self.gaps:
            live = set(allowed)
            while True:
                more = {i for i, row in enumerate(self.t.step) if live.intersection(row)}
                if more <= live:
                    break
                live.update(more)
            self.gaps[allowed] = live
        if len(allowed) == 1 and all(i not in self.gaps[allowed] for i in self.t.step[0]):
            return (), Q(0)  # this identity fibre contains only the empty word
        return (("G", allowed, 0),), max(scores[i] for i in allowed)

    def close(self, stacks):
        todo, seen, ready = list(stacks), set(), set()
        while todo:
            s = todo.pop()
            if s in seen:
                continue
            seen.add(s)
            head, rest = s[0], s[1:]
            if head[0] == "B":
                todo.extend(alt + rest for alt in self.branches[head[1]])
            else:
                ready.add(s)
                if head[0] == "G" and head[2] in head[1]:
                    todo.append(rest)
        return frozenset(ready)

    def step(self, node, a):
        nxt = set()
        for stack in node:
            head, rest = stack[0], stack[1:]
            if head[0] == "L" and head[1] == a:
                nxt.add(rest)
            elif head[0] == "G":
                allowed, s = head[1:]
                r = self.t.step[s][a]
                if r in self.gaps.get(allowed, range(len(self.t.rel))):
                    nxt.add((("G", allowed, r),) + rest)
        return self.close(nxt)

    def result(self, node):
        candidates = (s[0][1] for s in node if s[0][0] == "F")
        w = min(candidates, key=lambda w: (self.err[w], len(w), w), default=None)
        return None if w is None else (w, self.err[w])

class ResourceBound(Exception):
    """The requested search budget was exhausted."""


def compile_plan(plan, max_states):
    states, transitions, outputs = [plan.start], [], []
    ids = {plan.start: 0}
    for node in states:
        chosen = plan.result(node)
        if chosen is None:
            return None
        outputs.append(plan.t.label(*chosen))
        row = []
        for a in plan.t.alphabet:
            nxt = plan.step(node, a)
            if nxt not in ids:
                if max_states is not None and len(ids) >= max_states:
                    raise ResourceBound
                ids[nxt] = len(ids)
                states.append(nxt)
            row.append(ids[nxt])
        transitions.append(row)
    return dict(status="ok", symbols=plan.t.symbols, start=0,
                transition=transitions, output=outputs, certificate=plan.cert)


def synthesize(data, max_length=None, max_states=None, patterns_only=False):
    t = Task(data)
    witness = find_leak(t.letter_rel, t.rel[0])
    if witness:
        return witness
    require(max_length is None or max_length >= 0, "negative length limit")
    require(max_states is None or max_states > 0, "nonpositive state limit")
    n = 0
    try:
        while max_length is None or n <= max_length:
            if not patterns_only:
                for p in range(n+1):
                    machine = compile_plan(Ends(t, p, n-p), max_states)
                    if machine is not None:
                        return machine
            machine = compile_plan(Patterns(t, n), max_states)
            if machine is not None:
                return machine
            n += 1
    except ResourceBound:
        return dict(status="inconclusive", reason="state limit", length=n)
    return dict(status="inconclusive", reason="length limit", length=max_length)


def check_index(i, upper):
    require(type(i) is int and 0 <= i < upper, "invalid finite-state index")


def same_json(x, y):
    # Ordinary equality would accept e.g. False or 0.0 for state index 0.
    return json.dumps(x, sort_keys=True) == json.dumps(y, sort_keys=True)


def verify(data, machine):
    """Check only the selected certificate. No synthesis, no finite word horizon."""
    t = Task(data)
    if machine["status"] == "leak":
        require(same_json(find_leak(t.letter_rel, t.rel[0]), machine), "bad leak witness")
        return
    require(machine["status"] == "ok" and machine["symbols"] == t.symbols, "not an output machine")
    cert = machine["certificate"]

    def natural(name):
        k = cert[name]
        require(type(k) is int and k >= 0, "invalid parameter")
        return k

    if cert["mode"] == "ends":
        plan = Ends(t, natural("prefix"), natural("suffix"))
    else:
        require(cert["mode"] == "patterns", "unknown certificate")
        plan = Patterns(t, natural("length"))
    table, labels = machine["transition"], machine["output"]
    require(isinstance(table, list) and isinstance(labels, list) and len(table) == len(labels),
            "inconsistent tables")
    check_index(machine["start"], len(table))
    for row in table:
        require(isinstance(row, list) and len(row) == len(t.symbols), "bad transition row")
        for dest in row:
            check_index(dest, len(table))
    # Verify every reachable pair. Implementations can renumber the DFA states.
    todo = deque([(plan.start, machine["start"])])
    done = set()
    while todo:
        origin, s = todo.popleft()
        if (origin, s) in done:
            continue
        done.add((origin, s))
        chosen = plan.result(origin)
        require(chosen is not None, "uncovered word")
        expected = t.label(*chosen)
        require(same_json(labels[s], expected),
                "invalid output in state " + str(s))
        for a in t.alphabet:
            todo.append((plan.step(origin, a), table[s][a]))
    require(len({s for _, s in done}) == len(table), "unreachable output states")


def load(path):
    def unique(pairs):
        obj = dict(pairs)
        require(len(pairs) == len(obj), "duplicate JSON key")
        return obj
    return json.loads(path.read_text(encoding="utf-8-sig"), object_pairs_hook=unique)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    p.add_argument("-o", "--output", type=Path)
    p.add_argument("--verify", type=Path, help="check a saved machine or leak witness")
    p.add_argument("--max-length", type=int)
    p.add_argument("--max-states", type=int)
    p.add_argument("--patterns-only", action="store_true")
    args = p.parse_args()
    data = load(args.input)
    if args.verify:
        verify(data, load(args.verify))
        print("verified")
        return 0
    m = synthesize(data, args.max_length, args.max_states, args.patterns_only)
    text = json.dumps(m, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        require(args.input.resolve() != args.output.resolve(), "input and output must differ")
        args.output.write_text(text, encoding="utf-8")
    else:
        print(text, end="")
    return {"ok": 0, "leak": 1, "inconclusive": 3}[m["status"]]


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, ZeroDivisionError, OSError, KeyError, TypeError) as exc:
        print("error:", exc, file=sys.stderr)
        sys.exit(2)
