import WordMean
import PencilComparison
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Spectral frames and concrete matrices for the statement in WordMean. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {d : ℕ}

abbrev Rotation (d : ℕ) := unitary (CMatrix d)

def diagR (a : Fin d → ℝ) : CMatrix d := diagonal fun i => (a i : ℂ)
def synth (U : Rotation d) (a : Fin d → ℝ) : CMatrix d :=
  (U : CMatrix d) * diagR a * star (U : CMatrix d)

theorem rotation_relations (U : Rotation d) : BasisRelations (U : CMatrix d) where
  rows := by
    intro i j h
    have hu : (U : CMatrix d) * (U : CMatrix d)ᴴ = 1 := U.property.2
    simpa only [mul_apply, conjTranspose_apply, one_apply_ne h, proj,
      Complex.star_def] using congrArg (fun A : CMatrix d => A i j) hu
  cols := by
    intro k l h
    have hu : (U : CMatrix d)ᴴ * (U : CMatrix d) = 1 := U.property.1
    simpa only [mul_apply, conjTranspose_apply, Complex.star_def, one_apply_ne h.symm,
      mul_comm] using congrArg (fun A : CMatrix d => A l k) hu

theorem synth_apply (U : Rotation d) (a : Fin d → ℝ) (i j : Fin d) :
    synth U a i j = component (U : CMatrix d) a i j := by
  unfold synth diagR
  rw [mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_diagonal, star_eq_conjTranspose, conjTranspose_apply, Complex.star_def]
  unfold proj
  ring

theorem middle_trace (U : Rotation d) (a v : Fin d → ℝ) :
    middle (U : CMatrix d) a v = ((diagR a * synth U v)^2).trace.re := by
  have hh (j i : Fin d) : synth U v j i = conj (synth U v i j) := by
    rw [synth_apply, synth_apply]
    simp only [component, proj, map_sum, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold middle entryForm
  rw [pow_two, trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply, mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold diagR
  rw [diagonal_mul, diagonal_mul, hh j i, ← synth_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

theorem exp_diag (x : Fin d → ℝ) :
    exp (diagR x) = diagR (fun i => Real.exp (x i)) := by
  unfold diagR
  rw [Matrix.exp_diagonal, Pi.exp_def]
  congr 1
  funext i
  rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

theorem scaled_spectral {H : CMatrix d} (h : H.IsHermitian) (t : ℝ) :
    let V : CMatrix d := h.eigenvectorUnitary
    star V * exp (t • H) * V = diagR (fun i => Real.exp (t * h.eigenvalues i)) := by
  let V : CMatrix d := h.eigenvectorUnitary
  have hV : IsUnit V := Unitary.isUnit_coe
  have he : V⁻¹ = star V := Matrix.inv_eq_left_inv h.eigenvectorUnitary.property.1
  have hd : star V * H * V = diagR h.eigenvalues := by
    have h₀ := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h₀
    exact h₀
  change star V * exp (t • H) * V = _
  rw [← he, ← Matrix.exp_conj' V _ hV, he, Matrix.mul_smul, Matrix.smul_mul, hd]
  have hscale : t • diagR h.eigenvalues = diagR (fun i => t * h.eigenvalues i) := by
    ext i j
    by_cases hij : i = j <;> simp [diagR, hij, Complex.real_smul]
  rw [hscale, exp_diag]

theorem exp_positive {K : CMatrix d} (h : K.IsHermitian) : (exp K).PosDef := by
  let B := exp ((1/2:ℝ) • K)
  have hb : B.IsHermitian := (h.smul (show IsSelfAdjoint (1/2:ℝ) from rfl)).exp
  have he : Bᴴ * B = exp K := by
    rw [hb.eq]
    unfold B
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul,
      show (1/2:ℝ)+1/2=1 by norm_num, one_smul]
  rw [← he]
  exact PosDef.conjTranspose_mul_self B (mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_exp _))

def boost (p : ℝ) (x : Fin d → ℝ) := fun i => Real.exp ((1+p)*x i/2)

structure Frame (H K : CMatrix d) (p : ℝ) where
  V : Rotation d
  U : Rotation d
  x : Fin d → ℝ
  y : Fin d → ℝ
  basis : ∀ t : ℝ, star (V : CMatrix d) * exp (t • H) * (V : CMatrix d) =
    diagR (fun i => Real.exp (t * x i))
  product : star (V : CMatrix d) * exp K * (V : CMatrix d) =
    diagR (roots p x) * synth U (fun i => Real.exp (y i)) * diagR (roots p x)

theorem frame_exists (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian) (p : ℝ) :
    Nonempty (Frame H K p) := by
  let V : CMatrix d := hH.eigenvectorUnitary
  let x := hH.eigenvalues
  let D := diagR (boost p x)
  let T := diagR (roots p x)
  have hs : Dᴴ = D := by
    simp [D, diagR]
  have ht : T * D = 1 := by
    unfold T D diagR
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul]
    simp only [roots, rootT, boost, ← Real.exp_add, show -(1+p)*x i/2+(1+p)*x i/2 = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  have hV : IsUnit V := Unitary.isUnit_coe
  have hD : IsUnit D := ⟨⟨D, T, mul_eq_one_comm.mp ht, ht⟩, rfl⟩
  let A := star V * exp K * V
  have ha : A.PosDef := (exp_positive hK).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr hV)
  have hc : (D * A * D).PosDef := by
    simpa only [hs] using ha.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hD)
  let y := fun i => Real.log (hc.1.eigenvalues i)
  refine ⟨hH.eigenvectorUnitary, hc.1.eigenvectorUnitary, x, y, scaled_spectral hH, ?_⟩
  have he : D * A * D = synth hc.1.eigenvectorUnitary (fun i => Real.exp (y i)) := by
    have hz := hc.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hz
    simp only [y, Real.exp_log (hc.eigenvalues_pos _)]
    exact hz
  change A = T * _ * T
  rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ht, Matrix.one_mul,
    Matrix.mul_assoc, mul_eq_one_comm.mp ht, Matrix.mul_one]

#print axioms middle_trace
#print axioms frame_exists
end
end RefinedBMVShift
