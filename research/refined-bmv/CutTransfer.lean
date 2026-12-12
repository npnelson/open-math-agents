import AlgebraicSigns
import BoxDifferences
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Signed one-dimensional moment functions suffice. Only integrability
of the individual weighted moments is needed. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section

open MeasureTheory
variable {M : MomentArray} {Q : ℝ → ℕ → ℝ} {μ : Measure ℝ} {l R : ℝ}

def cutMatches (μ : Measure ℝ) (M : MomentArray) (Q : ℝ → ℕ → ℝ) :=
  ∀ j k, Integrable (fun t => t^j * Q t k) μ ∧ M j k = ∫ t, t^j * Q t k ∂μ

theorem combine_moments {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {p : ℝ → ℝ} (u v : ℝ) (he : ∀ t, p t = u*f t + v*g t) :
    Integrable p μ ∧ u*(∫ t, f t ∂μ)+v*(∫ t, g t ∂μ) = ∫ t, p t ∂μ := by
  rw [funext he]
  refine ⟨(hf.const_mul u).add (hg.const_mul v),?_⟩
  rw [integral_add (hf.const_mul u) (hg.const_mul v),integral_const_mul,integral_const_mul]

theorem cutMatches.y (h : cutMatches μ M Q) (u v : ℝ) (n : ℕ) :
    cutMatches μ ((dy u v)^[n] M) (fun t => (stepQ u v)^[n] (Q t)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro j k
    rw [Function.iterate_succ_apply', dy,(ih j (k+1)).2,(ih j k).2]
    refine combine_moments (ih j (k+1)).1 (ih j k).1 u v (fun t => ?_)
    dsimp only
    rw [Function.iterate_succ_apply',stepQ]
    ring

theorem cutMatches.x (h : cutMatches μ M Q) (u v : ℝ) (n : ℕ) :
    cutMatches μ ((dx u v)^[n] M) (fun t k => (u*t+v)^n * Q t k) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro j k
    rw [Function.iterate_succ_apply', dx,(ih (j+1) k).2,(ih j k).2]
    refine combine_moments (ih (j+1) k).1 (ih j k).1 u v (fun t => ?_)
    dsimp only
    ring

theorem cutMatches.sign (h : cutMatches (volume.restrict (Icc l R)) M Q)
    (hs : ∀ t ∈ Icc l R, ∀ γ δ, 0 ≤ signQ l R (Q t) γ δ) :
    wordSigns M l R := by
  intro α β γ δ
  have e := (((((h.y (-1) R δ).y 1 (-l) γ).x (-1) R β).x 1 (-l) α) 0 0).2
  rw [differenceTest, e]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [pow_zero, one_mul, neg_mul, neg_add_eq_sub, ← sub_eq_add_neg]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.1) _)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (hs t ht γ δ))

#print axioms cutMatches.sign
end
end RefinedBMVShift
