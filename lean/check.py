"""Elaborate both Lean files and audit their #check and #print axioms reports."""

import argparse
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CONTROLS = {
    "pureControl": set(),
    "extControl": {"propext"},
    "choiceControl": {"Classical.choice"},
    "funControl": {"Quot.sound"},
}
REQUIRED = {
    "Example": {"LT.Example.errBound", "LT.Example.cut"},
    "Paper": {"LT.LeakBridge.matrixLeaktight_iff", "LT.Paper.criterion",
              "LT.Paper.separation", "LT.Quant.measureLeastCost"},
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def audit(path, output):
    source = path.read_text(encoding="utf-8")
    require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|"
                          r"partial|opaque|implemented_by|extern)\b", source),
            f"{path.name} contains an unexpected proof token")
    require(not re.search(r"(?i)\b(?:sorryAx|panic|error\(|error:|warning:)", output),
            f"{path.name} has diagnostics")
    queries = re.findall(r"^#print axioms (\S+)", source, re.M)
    signatures = re.findall(r"^#check (\S+)", source, re.M)
    rows = re.findall(r"^'([^']+)' (?:does not depend on any axioms|"
                      r"depends on axioms: \[([^\]]*)\])\s*$", output, re.M)
    found = {key: {a.strip() for a in value.split(",") if a.strip()}
             for key, value in rows}
    require(len(queries) == len(rows) == len(found) and set(queries) == set(found),
            f"{path.name} has missing or duplicate reports")
    require(REQUIRED[path.stem] <= set(found), f"Missing key results for {path.name}")
    for name, axioms in found.items():
        require(axioms <= ALLOWED, f"Unexpected axioms for {name}: {axioms - ALLOWED}")
    for control, expected in CONTROLS.items():
        key = f"{path.stem}Checks.{control}"
        require(found.get(key) == expected, f"Failed control {key}")
    for name in signatures:
        require(re.search(r"^" + re.escape(name) + r"(?:\.\{[^}]*\})?\s", output, re.M),
                f"Missing signature for {name}")
    print(f"{path.name} passed with {len(found) - len(CONTROLS)} project reports, "
          f"{len(CONTROLS)} controls and {len(signatures)} signatures.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--driver", type=Path, help="optional path to the WASM check.mjs driver")
    args = parser.parse_args()
    for stem in REQUIRED:
        path = HERE / (stem + ".lean")
        if args.driver:
            command = ["node", str(args.driver.resolve()), "--strict", str(path),
                       "-D", "warningAsError=true"]
        else:
            command = ["lean", "-DwarningAsError=true", str(path)]
        print(f"Checking {path.name} ...", flush=True)
        run = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = run.stdout.decode("utf-8-sig").replace("\r\n", "\n")
        try:
            require(run.returncode == 0, f"Lean exited with status {run.returncode}")
            audit(path, output)
        except ValueError:
            sys.stderr.write(output)
            raise


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as exc:
        sys.exit(str(exc))
