import DensityDifferences

/-! Unconditional Bernstein word signs on the full quadratic strip. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable {l R : ℝ} {M : MomentArray}

theorem quadratic_strip (hl : l < R) (h : ∀ u v, 0 ≤ quadAt M u v 0)
    (he : quadAt M 2 (-l-R) 0 ≤ quadAt M 0 (R-l) 0) (α β : ℕ) (hα : α+β ≤ 2) :
    0 ≤ (dx 1 (-l))^[α] ((dx (-1) R)^[β] M) 0 0 := by
  have h0 := h 0 1
  have h1 := h 1 (-l)
  have h2 := h (-1) R
  unfold quadAt at h0 h1 h2 he
  have hp := sub_pos.mpr hl
  have hα' : α ≤ 2 := by omega
  have hβ' : β ≤ 2 := by omega
  interval_cases α <;> interval_cases β <;> try omega
  all_goals simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, dx]
  · linarith only [h0]
  · apply nonneg_of_mul_nonneg_right _ hp
    linarith only [h2, he]
  · linarith only [h2]
  · apply nonneg_of_mul_nonneg_right _ hp
    linarith only [h1, he]
  · linarith only [he]
  · linarith only [h1]

theorem quadratic_sign {U : Rotation d} {y a : Fin d → ℝ} (hl : l < R)
    (ha : ∀ i, a i ∈ Icc l R) (hy : ∀ i, y i ∈ Icc l R)
    (hb : ∀ i, rotDiag U y i ∈ Icc l R) (α β γ δ : ℕ) (hα : α+β ≤ 2) :
    0 ≤ differenceTest (mixedMoment a (synth U y)) l R α β γ δ := by
  have hc (i : Fin d) : (2*a i+(-l-R))^2 ≤ (R-l)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (ha i).1) (sub_nonneg.mpr (ha i).2)]
  exact quadratic_strip hl (fun u v => quad_pos hl.le hy hb a u v γ δ)
    (quad_le hl.le hy hb a 2 (-l-R) (R-l) hc γ δ) α β hα

theorem quadratic_spectral {B : CMatrix d} {a : Fin d → ℝ} (hB : B.IsHermitian)
    (hl : l < R) (ha : ∀ i, a i ∈ Icc l R) (hy : ∀ i, hB.eigenvalues i ∈ Icc l R)
    (hb : ∀ i, (B i i).re ∈ Icc l R) (α β γ δ : ℕ) (hα : α+β ≤ 2) :
    0 ≤ differenceTest (mixedMoment a B) l R α β γ δ := by
  have he : synth hB.eigenvectorUnitary hB.eigenvalues = B := by
    have hh := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hh
    exact hh.symm
  have hb' : ∀ i, rotDiag hB.eigenvectorUnitary hB.eigenvalues i ∈ Icc l R := by
    unfold rotDiag
    rwa [he]
  simpa only [he] using quadratic_sign hl ha hy hb' α β γ δ hα

#print axioms quadratic_spectral
end
end RefinedBMVShift
