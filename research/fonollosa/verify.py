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
    "BinaryPrefix": "bf30d515edeb2168d0084ba0c5b56fd52a304a88",
    "AffineDoubling": "157a0bf80dc8114733df5c34054d728a04b4f2e6",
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
        path_guard = """
example {m k : ℕ} (mpos : m > 0) (hk : k ≥ 3) (S : Finset (ZMod m))
    (ok : _root_.Arxiv.«2607.08366».IsValidMod S) (t g : ZMod m)
    (hi : Set.InjOn (fun i : ℕ => t + 2^i • g) (Finset.range k : Finset ℕ))
    (hs : ∀ i < k, t + 2^i • g ∈ S) :
    _root_.Arxiv.«2607.08366».minModulus k * 2^(S.card-k) ≤ m :=
  _root_.FonollosaResearch.PathPacking.modulus mpos hk S ok t g hi hs
"""
        successor_guard = """
example {m : ℕ} (hm : 0 < m) (S : Finset (ZMod m))
    (valid : _root_.Arxiv.«2607.08366».IsValidMod S) {p q r : ZMod m}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (pq : p ≠ q) (rq : r ≠ q) (pr : p ≠ r)
    (path : r-q = 2 • (q-p)) (stop : q + 3 • (r-q) ∉ S)
    (E : Finset (S.erase q)) (ext : ∀ x ∈ E, x.val ≠ r) :
    8 * _root_.FonollosaResearch.shortReturnCharge (fun x : S.erase q => x.val-q) E (r-q)
      ≤ 3 * 2^E.card :=
  _root_.FonollosaResearch.nonextending_successor_charge hm S valid hp hq hr pq rq pr path stop E ext
"""
        audits = {
            "CyclicLowerBound.lean": (guard, ["return_bound_of_four_nsmul_ne_zero",
                                              "packing_of_order_three", "modulus_twenty_one_sixteen",
                                              "three_add_one_bound", "charge_of_no_two"]),
            "Sharpness.lean": ("", ["sharp_example_valid", "sharp_example_saving"]),
            "TriplePacking.lean": (successor_guard, ["triple_short_hit", "triple_first_hit",
                                        "triple_separation", "triple_modulus", "successor_no_two",
                                        "triple_successor_no_two", "nonextending_successor_charge"]),
            "PathPacking.lean": (path_guard, ["PathPacking.modulus"]),
            "UniformIncidence.lean": ("", ["UniformIncidence.three_faces_table"]),
            "ExchangeClosure.lean": ("", ["ExchangeClosure.mixed_table", "ExchangeClosure.one_table",
                                         "ExchangeClosure.second_profiles", "ExchangeClosure.two_table",
                                         "ExchangeClosure.fifty_offsets", "ExchangeClosure.packing_ceiling_certificate",
                                         "ExchangeClosure.forced_sum"]),
            "ComplementaryLayers.lean": ("", ["ComplementaryLayers.through_forty",
                                             "ComplementaryLayers.endpoints"]),
        }
        for name, (type_check, declarations) in audits.items():
            source = Path(__file__).with_name(name).read_text(encoding="utf8")
            theorems = [f"FonollosaResearch.{d}" for d in declarations]
            target = root / name
            target.write_text(source + type_check + "".join(f"\n#print axioms {t}" for t in theorems)
                              + "\n", encoding="utf8")
            output = ["-o", root / "CyclicLowerBound.olean"] if name == "CyclicLowerBound.lean" else []
            result = subprocess.run([*lean, *output, target], cwd=fc, env=env, encoding="utf8",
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
