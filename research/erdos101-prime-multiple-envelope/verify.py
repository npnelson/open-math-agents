"""Build the pinned dependencies in a temporary directory, then audit the research theorems."""
import argparse
import os
from pathlib import Path
import re
from runpy import run_path
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
PREVIOUS = run_path(str(HERE.parent / "erdos101-semiprime-probes/verify.py"))
MODULES = ["PrimeEnvelope", "Transitions", "DivisorRecords", "Obstruction", "FirstFailure"]


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pnt", type=Path, required=True)
    parser.add_argument("--architect", type=Path, required=True)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--first-miss-formula", action="store_true",
                        help="Also build and audit the exact first-failure formula.")
    parser.add_argument("--one-omission", action="store_true",
                        help="Include the following band and its candidate selection theorem.")
    parser.add_argument("--fc", type=Path, default=HERE.parents[1] / ".oma/formal-conjectures")
    args = parser.parse_args()
    architect = ["Architect." + s for s in
                 ["Basic", "Command", "CollectUsed", "Content", "Attribute", "Tactic", "Output", "Load"]]
    research = [(HERE, MODULES)]
    if args.first_miss_formula or args.one_omission:
        research.append((HERE.parent / "erdos101-first-miss-formula", ["Propagation", "ExactMiss"]))
    if args.one_omission:
        research.append((HERE.parent / "erdos101-one-omission",
                         ["OneOmission", "Deletion", "Neighbors", "Exchanges", "FourCandidates", "Selection"]))
    groups = [(args.architect, [*architect, "Architect"]),
              (args.pnt, ["PrimeNumberTheoremAnd." + s for s in PREVIOUS["PNT_MODULES"]]),
              (HERE.parent / "erdos101-arithmetic-parabolas", ["ParabolaLines"]),
              (HERE.parent / "erdos101-factor-swap", ["FactorSwap", "Certificates", "ParabolaExchange", "Sharpness"]),
              *research]
    lean = [args.lake, "env", "lean", "-j", "2"]
    with TemporaryDirectory(prefix="prime-envelope-", dir=args.fc.resolve().parent) as out:
        env = {**os.environ, "LEAN_PATH": out}
        for root, modules in groups:
            for name in modules:
                file = Path(*name.split("."))
                dest = (Path(out) / file).with_suffix(".olean")
                dest.parent.mkdir(parents=True, exist_ok=True)
                print(f"Building {name}", flush=True)
                subprocess.run([*lean, f"--root={root.resolve()}", "-o", dest,
                                (root.resolve() / file).with_suffix(".lean")],
                               cwd=args.fc, env=env, timeout=600, check=True)
        names = ["WeakPNT"]
        for root, modules in research:
            for module in modules:
                source = (root / f"{module}.lean").read_text(encoding="utf-8")
                names.extend("PrimeEnvelope." + name for name in re.findall(r"^theorem (\w+)", source, re.M))
        last_module = research[-1][1][-1]
        program = "\n".join([f"import {last_module}", *["#print axioms " + name for name in names]]) + "\n"
        result = subprocess.run([*lean, "--stdin"], cwd=args.fc, env=env, input=program, capture_output=True,
                                text=True, encoding="utf-8", timeout=120)
        print(result.stdout, end="")
        print(result.stderr, end="")
        result.check_returncode()
        for name in names:
            prefix = "'" + re.escape(name) + "' "
            if re.search(prefix + "does not depend on any axioms", result.stdout):
                continue
            match = re.search(prefix + r"depends on axioms: \[([^\]]*)\]", result.stdout)
            if not match or set(re.split(r",\s*", match[1].strip())) - PREVIOUS["ALLOWED"]:
                raise RuntimeError(f"Missing or unexpected axiom report for {name}")
        print(f"Audited {len(names) - 1} research theorems and WeakPNT.")


if __name__ == "__main__":
    main()
