"""Match the bundled example with Example.lean by exact finite comparisons."""
from fractions import Fraction as Q
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent

def require(b, message):
    if not b:
        raise ValueError(message)

def main():
    a = json.loads((HERE / "example.json").read_text("utf-8"))
    d = json.loads((HERE / "example.dfa.json").read_text("utf-8"))
    s = (HERE.parent / "lean" / "Example.lean").read_text("utf-8")
    require(a["dimension"] == 2 and Q(a["epsilon"]) == Q(1, 8) and
            a["cut"] == dict(initial=0, final=[0], x="1/4", y="1/4"), "task")
    require(d["symbols"] == ["a", "b"] and d["status"] == "ok" and d["start"] == 0, "DFA")
    require("w.foldl step 0" in s and "s.val < 7 then 0 else 3/32" in s, "start or bounds")
    def nums(row):
        return [int(k) for k in row.split(",")]
    def mat(rows):
        return [[Q(x) for x in row] for row in rows]
    sources = re.findall(r"!!\[([^]]+)\]", s)
    letters = [mat([r.split(",") for r in z.split(";")]) for z in sources[::-1]]
    require(letters == [mat(a["letters"][k]) for k in d["symbols"]], "input matrices")
    columns = re.findall(r"\(!\[([\d,]+)\] : Fin 11 → S\)", s)
    require([list(row) for row in zip(*map(nums, columns[::-1]))] == d["transition"], "edges")
    flags = re.search(r"def accept .*? := !\[([^]]+)\]", s).group(1).split(",")
    values = [nums(row) for row in re.findall(r"!\[([\d,]+)\]", s.split("def step")[0])]
    require(len(flags) == len(values) == len(d["output"]) == len(d["transition"]) == 11, "size")
    for i, out in enumerate(d["output"]):
        M = [[Q(k,64), 1-Q(k,64)] for k in values[i]]
        require(M == mat(out["matrix"]), f"matrix {i}")
        require(flags[i] == str(out["accept"]).lower(), f"label {i}")
        require(Q(out["bound"]) == (0 if i < 7 else Q(3,32)), f"bound {i}")
        r, X = 0, [[Q(1), Q(0)], [Q(0), Q(1)]]
        for x in out["representative"]:
            require(x in (0,1), "symbol")
            r = d["transition"][r][x]
            X = [[sum(X[j][k]*letters[x][k][u] for k in range(2))
                  for u in range(2)] for j in range(2)]
        require(X == M and r == i, f"representative {i}")
    print("PASS Example.lean / JSON: 2 source matrices, 22 edges, 11 labels, bounds, outputs and representatives")
if __name__ == "__main__":
    main()
