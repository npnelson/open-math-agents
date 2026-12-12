import UpperSelect
import PencilOrder
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Normed.Algebra.Spectrum
open Matrix
open scoped Matrix.Norms.Operator ComplexOrder
open OMA.Physics.refined_bmv_general_lower_bound

/-! The hypotheses on the unordered roots that follow just from an
affine matrix pencil. E is the inverse of the signed diagonal at a cut. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
variable {d : ℕ} {r : ℂ → Fin d → ℂ} {E B D : CMatrix d} {l R : ℝ}

def quotientMatrix (E B : CMatrix d) (z : ℂ) := z • E - E*B
def quotientRoots (E B : CMatrix d) (r : ℂ → Fin d → ℂ) :=
  ∀ z, entries (r z) = (quotientMatrix E B z).charpoly.roots

theorem quotientRoots.vieta (hr : quotientRoots E B r) : VietaFamily r := by
  let M : Matrix (Fin d) (Fin d) ℂ[X] := Matrix.of fun i j =>
    X * C (E i j) - C ((E*B) i j)
  have he (z : ℂ) : M.map (evalRingHom z) = quotientMatrix E B z := by
    ext i j
    simp [M, quotientMatrix]
    exact mul_comm _ _
  intro i
  let n := d-(i.val+1)
  refine ⟨C ((-1:ℂ)^(i.val+1)) * (M.charpoly.coeff n), fun z => ?_⟩
  have hn : (quotientMatrix E B z).charpoly.natDegree = d := by
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hc := Polynomial.coeff_eq_esymm_roots_of_splits
    (IsAlgClosed.splits (quotientMatrix E B z).charpoly) (k := n) (by rw [hn]; unfold n; omega)
  rw [hn, show d - n = i.val+1 by unfold n; omega,
    (Matrix.charpoly_monic _).leadingCoeff, one_mul, ← hr z] at hc
  have ht : eval z (M.charpoly.coeff n) = (quotientMatrix E B z).charpoly.coeff n := by
    rw [← he, Matrix.charpoly_map, coeff_map]
    rfl
  rw [eval_mul, eval_C, ht, hc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  rfl

theorem quotientRoots.root (hr : quotientRoots E B r) (z : ℂ) (i : Fin d) :
    (quotientMatrix E B z).charpoly.IsRoot (r z i) := by
  apply isRoot_of_mem_roots
  rw [← hr z]
  exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i,rfl⟩

theorem quotientRoots.bounded (hr : quotientRoots E B r) : tupleBound r := by
  intro z
  have hc : Continuous (fun w => ‖quotientMatrix E B w‖) := by unfold quotientMatrix; fun_prop
  refine ⟨‖quotientMatrix E B z‖+1,?_⟩
  filter_upwards [(hc.tendsto z).eventually (gt_mem_nhds (lt_add_one _))] with w hw
  intro i
  let : Nonempty (Fin d) := ⟨i⟩
  exact (spectrum.norm_le_norm_of_mem (Matrix.mem_spectrum_of_isRoot_charpoly
    (hr.root w i))).trans hw.le

#print axioms quotientRoots.vieta
#print axioms quotientRoots.bounded
end
end RefinedBMVShift
