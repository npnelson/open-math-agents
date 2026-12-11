import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace RefinedIntegral

/-- The sign forced by the scalar inverse. Here s,t,u denote the sines
    at theta, r theta, (1+r) theta, and F denotes c^(1/q) R^(-r). -/
theorem radial_bounds {R a b F s t u U V : ℝ}
    (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) (hF : 0 < F)
    (hs : 0 < s) (ht : 0 < t) (hU : u ≤ U*t) (hV : u ≤ V*s)
    (h : 0 < F*(R*u-a*t)-b*R*s) :
    a < R*U ∧ b < F*V := by
  constructor
  · by_contra! hn
    have h₁ : R*u ≤ a*t := calc
      _ ≤ R*(U*t) := mul_le_mul_of_nonneg_left hU hR.le
      _ = R*U*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hn ht.le
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hF.le (sub_nonpos.mpr h₁)
    linarith [show 0 < b*R*s by positivity]
  · by_contra! hn
    have h₁ : F*(R*u) ≤ b*R*s := calc
      _ ≤ F*(R*(V*s)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hV hR.le) hF.le
      _ = F*V*(R*s) := by ring
      _ ≤ b*(R*s) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = b*R*s := by ring
    linarith [show 0 < F*(a*t) by positivity]

/-- Exact first nontrivial coefficient for the planar threshold example. -/
theorem threshold_gap : (11:ℝ)/20 < 2 - 2 * Real.log 2 := by
  have hl : Real.log 2 < (7:ℝ)/10 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2)]
    have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 7/10) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    linarith
  linarith

/-- Cross-multiplied square comparison for the fourth slice moment. -/
theorem slice_gap :
    (7507543 : ℕ)^2 * 10 * 8^2 < 10023^2 * 2 * 16000^2 := by
  decide +kernel

#print axioms radial_bounds
#print axioms threshold_gap
#print axioms slice_gap
end RefinedIntegral
