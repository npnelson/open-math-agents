"""Rebuild the research modules and audit their public theorems with the pinned Lean environment."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RESEARCH = [
    "ProbeGeometry", "PrimeBands", "SemiprimeCriterion", "FiniteFeasibility",
    "FiniteCriterion", "PrimePowerBarrier", "BaseBarrier",
]
PNT_MODULES = [
    "Mathlib.Analysis.Asymptotics.Asymptotics", "Mathlib.Algebra.Notation.Support",
    "Sobolev", "Fourier", "SmoothExistence", "Wiener",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--pnt", type=Path, required=True, help="PrimeNumberTheoremAnd source root")
    cli.add_argument("--architect", type=Path, required=True, help="LeanArchitect source root")
    cli.add_argument("--lake", default="lake")
    cli.add_argument("--fc", type=Path, default=ROOT / ".oma/formal-conjectures")
    args = cli.parse_args()
    modules = [
        (args.architect, ["Architect." + m for m in
                          ["Basic", "Command", "CollectUsed", "Content", "Attribute", "Tactic", "Output", "Load"]]
         + ["Architect"]),
        (args.pnt, ["PrimeNumberTheoremAnd." + m for m in PNT_MODULES]),
        (HERE.parent / "erdos101-arithmetic-parabolas", ["ParabolaLines"]),
        (HERE.parent / "erdos101-factor-swap", ["FactorSwap", "Certificates", "ParabolaExchange"]),
        (HERE, RESEARCH),
    ]
    with TemporaryDirectory(prefix="semiprime-check-", dir=args.fc.resolve().parent) as folder:
        env = {**os.environ, "LEAN_PATH": folder}
        lean = [args.lake, "env", "lean", "-j", "2"]
        for root, names in modules:
            for name in names:
                path = Path(*name.split("."))
                output = (Path(folder) / path).with_suffix(".olean")
                output.parent.mkdir(parents=True, exist_ok=True)
                source = (root.resolve() / path).with_suffix(".lean")
                print(f"Building {name}", flush=True)
                subprocess.run([*lean, f"--root={root.resolve()}", "-o", output, source],
                               cwd=args.fc, env=env, check=True, timeout=600)
        targets = ["WeakPNT"]
        for name in RESEARCH:
            namespace = "SemiprimeProbes." + ("Feasibility." if name == "FiniteFeasibility" else "")
            source = (HERE / f"{name}.lean").read_text(encoding="utf-8")
            targets.extend(namespace + t for t in re.findall(r"^theorem (\w+)", source, re.M))
        inputs = ["import FiniteCriterion", "import PrimePowerBarrier", "import BaseBarrier",
                  *[f"#print axioms {t}" for t in targets],
                  "set_option maxHeartbeats 900000",
                  "theorem positiveDecisionCheck : SemiprimeProbes.uniformTest 2 3 = true := by cbv",
                  "theorem negativeDecisionCheck : SemiprimeProbes.uniformTest 1 2 = false := by cbv",
                  "#print axioms positiveDecisionCheck", "#print axioms negativeDecisionCheck"]
        audit = subprocess.run([*lean, "--stdin"], cwd=args.fc, env=env,
                               input="\n".join(inputs) + "\n", capture_output=True, text=True,
                               encoding="utf-8", timeout=180)
        print(audit.stdout, end="")
        print(audit.stderr, end="")
        audit.check_returncode()
        for target in [*targets, "positiveDecisionCheck", "negativeDecisionCheck"]:
            prefix = "'" + re.escape(target) + "' "
            if re.search(prefix + "does not depend on any axioms", audit.stdout):
                continue
            report = re.search(prefix + r"depends on axioms: \[([^\]]*)\]", audit.stdout)
            if not report or set(re.split(r",\s*", report[1].strip())) - ALLOWED:
                raise RuntimeError(f"Missing or unexpected axiom report for {target}")
        print(f"Audited {len(targets) - 1} research theorems and WeakPNT; both decision examples passed.")


if __name__ == "__main__":
    main()
