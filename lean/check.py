"""Elaborate the Lean files and audit their #check and #print axioms reports."""

import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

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
    "BinaryAccuracy": {"Accuracy.matrix_theta", "Accuracy.scalar_theta",
                       "Accuracy.Unary.logarithmic", "Accuracy.Unary.finite_cases"},
    "PressureBarrier": {"PressureBarrier.barrier", "PressureBarrier.unique_pressure"},
    "Threshold": {"Separation.three_theta", "Separation.block_bounds",
                  "Separation.binary_bounds", "Separation.dense_bounds",
                  "Separation.System.quantize", "Separation.System.pressure"},
    "Paper": {"LT.LeakBridge.matrixLeaktight_iff", "LT.Paper.criterion",
              "LT.Paper.traceIff", "LT.Paths.traceWindow",
              "LT.Paper.traceMatrixIff", "LT.TraceEndpoint.sharp",
              "LT.TraceEndpoint.pointwise",
              "LT.Paper.separation", "LT.Quant.measureLeastCost"},
}


# Exact dependencies of the finite certificate proofs. All other theorems
# retain the standard-only policy, including the sharp three-block result.
INTERVAL = "Separation.Three.gridCheck"
BLOCKS = "Separation.Eleven.certificate"
BINARY = "Separation.BinaryUpper.certificate"
COMPUTATIONS = {
    INTERVAL: {INTERVAL},
    BLOCKS: {BLOCKS},
    BINARY: {BINARY},
    "Separation.Three.open_interval": {INTERVAL},
    "Separation.Eleven.block_lower": {BLOCKS},
    "Separation.Eleven.binary_lower": {BLOCKS},
    "Separation.BinaryUpper.binary_upper": {BINARY},
    "Separation.binary_bounds": {BINARY, BLOCKS},
    "Separation.block_bounds": {BLOCKS},
    "Separation.dense_bounds": {INTERVAL, BLOCKS},
}
DATA = {"interval": 8960, "blocks": 32768, "binary": 16384}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def audit(path, output):
    source = path.read_text(encoding="utf-8")
    require(not re.search(r"\b(sorry|admit|axiom|unsafe|sorryAx|"
                          r"partial|opaque|implemented_by|extern)\b", source),
            f"{path.name} contains an unexpected proof token")
    require(not re.search(r"(?i)\b(?:sorryAx|panic|error\(|error:|warning:)", output),
            f"{path.name} has diagnostics")
    count = 3 if path.stem == "Threshold" else 0
    require(len(re.findall(r"\bnative_decide\b", source)) == count,
            f"{path.name} has an unexpected number of compiled decisions")
    queries = re.findall(r"^#print axioms (\S+)", source, re.M)
    signatures = re.findall(r"^#check (\S+)", source, re.M)
    rows = re.findall(r"^'([^']+)' (?:does not depend on any axioms|"
                      r"depends on axioms: \[([^\]]*)\])\s*$", output, re.M)
    found = {key: {a.strip() for a in value.split(",") if a.strip()}
             for key, value in rows}
    require(len(queries) == len(rows) == len(found) and set(queries) == set(found),
            f"{path.name} has missing or duplicate reports")
    require(REQUIRED[path.stem] <= set(found), f"Missing key results for {path.name}")
    certificates = COMPUTATIONS if path.stem == "Threshold" else {}
    require(certificates.keys() <= found.keys(), "Missing certificate reports")
    for name, axioms in found.items():
        extra = axioms - ALLOWED
        expected = certificates.get(name, set())
        require(len(extra) == len(expected) and all(
            any(re.fullmatch(re.escape(c) + r"\._native\.native_decide\.ax_\d+(?:_\d+)*", dep)
                for dep in extra) for c in expected),
            f"Unexpected axiom dependencies for {name}: {extra}")
    for control, expected in CONTROLS.items():
        key = f"{path.stem}Checks.{control}"
        require(found.get(key) == expected, f"Failed control {key}")
    for name in signatures:
        require(re.search(r"^" + re.escape(name) + r"(?:\.\{[^}]*\})?\s", output, re.M),
                f"Missing signature for {name}")
    print(f"{path.name} passed with {len(found) - len(CONTROLS)} project reports, "
          f"{len(CONTROLS)} controls and {len(signatures)} signatures.", flush=True)


def wasm_source(path, directory):
    # The WASM driver copies a single source into /src and mounts the
    # original input directory at /orig. Relocate only the include paths.
    if path.stem != "Threshold":
        return path
    text = path.read_text(encoding="utf-8")
    (Path(directory) / "data").mkdir()
    for name, length in DATA.items():
        token = f'include_str "data/{name}.txt"'
        values = (HERE / "data" / (name + ".txt")).read_text(encoding="ascii")
        require(text.count(token) == 1 and len(values.splitlines()) == length
                and re.fullmatch(r"(?:[0-9]+\n)+", values),
                f"Bad certificate data for {name}")
        shutil.copyfile(HERE / "data" / (name + ".txt"), Path(directory) / "data" / (name + ".txt"))
        text = text.replace(token, f'include_str "../orig/data/{name}.txt"')
    target = Path(directory) / path.name
    target.write_text(text, encoding="utf-8")
    return target


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--driver", type=Path, help="optional path to the WASM check.mjs driver")
    parser.add_argument("--only", action="append", choices=tuple(REQUIRED),
                        help="check one file stem, repeatable (default: all)")
    args = parser.parse_args()
    for stem in args.only or REQUIRED:
        path = HERE / (stem + ".lean")
        print(f"Checking {path.name} ...", flush=True)
        with tempfile.TemporaryDirectory() as temp:
            if args.driver:
                source = wasm_source(path, temp)
                command = ["node", str(args.driver.resolve()), "--strict", str(source),
                           "-D", "warningAsError=true"]
            else:
                command = ["lean", "-DwarningAsError=true", str(path)]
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
