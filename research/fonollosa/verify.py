"""Build the research theorem from pinned Lean sources and check its axioms."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


UPSTREAM = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
# Git blobs from JaviSoto/open-math-agents at 140fb3765725b20a8bb4975bc781e65557beb347.
MODULES = {
    "WeightedModulus": "4dac3281bed5f956d841e9d2357462753c2873ea",
    "CyclicCount": "94a501f8873f36296555070bbff7874d466539e1",
    "CyclicSurplus": "ec3c14cc10c364d3560e1b70e66664b210266769",
    "CyclicSurplusFinal": "c8c11287b78fa7e7d74519a8833c9f61270d40e2",
    "CyclicSurplusSeven": "adcb3e91f0ca6c44b561850cbb27fafe4c7b150e",
    "CyclicPairs": "f2d45478acca029b04bcd993a2e5258ab36dafa7",
    "CyclicReturn": "ea8f41a9939d09d3836dfc1c5d79b941ad5c294d",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", required=True, type=Path, help="directory of the pinned modules")
    parser.add_argument("--fc", type=Path, default=Path(".oma/formal-conjectures"))
    parser.add_argument("--lake", default="lake")
    args = parser.parse_args()
    fc = args.fc.resolve()
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=fc, text=True).strip()
    if commit != UPSTREAM:
        raise SystemExit(f"formal-conjectures is at {commit}, expected {UPSTREAM}")
    subprocess.run([args.lake, "build", "FormalConjectures.Arxiv.«2607.08366».MinModulus"],
                   cwd=fc, check=True)

    with tempfile.TemporaryDirectory(prefix="fonollosa-") as work:
        root = Path(work)
        env = dict(os.environ, LEAN_PATH=work)
        lean = [args.lake, "env", "lean", "-R", work]
        for module, expected in MODULES.items():
            name = module + ".lean"
            data = (args.sources / name).read_bytes().replace(b"\r\n", b"\n")
            header = f"blob {len(data)}\0".encode()
            if hashlib.sha1(header + data).hexdigest() != expected:
                raise SystemExit(f"Unexpected source contents for {name}")
            (root / name).write_bytes(data)
            subprocess.run([*lean, "-o", root / (module + ".olean"), root / name],
                           cwd=fc, env=env, check=True)

        guard = """
example {n N : ℕ} (hn : 3 ≤ n) (hN : 0 < N) (A : Finset (ZMod N))
    (size : A.card = n) (valid : _root_.Arxiv.«2607.08366».IsValidMod A) :
    21 * 2 ^ (n - 1) ≤ 16 * N :=
  _root_.FonollosaResearch.modulus_twenty_one_sixteen hn hN A size valid
"""
        audits = {
            "CyclicLowerBound.lean": (guard, ["return_bound_of_four_nsmul_ne_zero",
                                              "packing_of_order_three", "modulus_twenty_one_sixteen"]),
            "Sharpness.lean": ("", ["sharp_example_valid", "sharp_example_saving"]),
        }
        for name, (type_check, declarations) in audits.items():
            source = Path(__file__).with_name(name).read_text(encoding="utf8")
            theorems = [f"FonollosaResearch.{d}" for d in declarations]
            target = root / name
            target.write_text(source + type_check + "".join(f"\n#print axioms {t}" for t in theorems)
                              + "\n", encoding="utf8")
            result = subprocess.run([*lean, target], cwd=fc, env=env, encoding="utf8",
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(result.stdout, flush=True)
            result.check_returncode()
            for theorem in theorems:
                if f"'{theorem}' does not depend on any axioms" in result.stdout:
                    continue
                report = re.search(rf"'{re.escape(theorem)}' depends on axioms: \[(.*?)\]",
                                   result.stdout, re.DOTALL)
                if not report or set(map(str.strip, report[1].split(","))) - ALLOWED:
                    raise SystemExit(f"Missing or unapproved axiom report for {theorem}")


if __name__ == "__main__":
    main()
