import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Local algebra in the argument of General.md. This file does not formalize
the analytic integral formula, pinching measure, or full matrix theorem. -/
namespace RefinedBMVShift

open Real

theorem tangent (x y : ℝ) :
    exp y * (1 + (x - y)) ≤ exp x := by
  calc
    _ ≤ exp y * exp (x - y) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos y).le
      linarith only [Real.add_one_le_exp (x - y)]
    _ = exp x := by rw [← exp_add, show y + (x - y) = x by ring]

/-- (10) after taking logarithms of both positive eigenvalues. -/
theorem pair_loss (m l k : ℝ) (hm : 2 ≤ m) :
    (m-1)*exp (m*l) - m*exp ((m-1)*l+k) + exp (m*k) ≤
      (m-1)*(exp (m*l/2) - exp (m*k/2))^2 := by
  have h₁ := mul_le_mul_of_nonneg_left
    (tangent ((m-1)*l+k) (m*l/2 + m*k/2)) (show 0 ≤ m by linarith)
  have h₂ := mul_le_mul_of_nonneg_left
    (tangent (m*k) (m*l/2 + m*k/2)) (sub_nonneg.mpr hm)
  rw [exp_add] at h₁ h₂
  have h₃ : exp (m*l) = exp (m*l/2)^2 := by
    rw [pow_two, ← exp_add, show m*l/2 + m*l/2 = m*l by ring]
  have h₄ : exp (m*k) = exp (m*k/2)^2 := by
    rw [pow_two, ← exp_add, show m*k/2 + m*k/2 = m*k by ring]
  rw [h₃, h₄]
  rw [h₄] at h₂
  linarith only [h₁, h₂]

/-- Earlier, weaker variant of (11), given the harmonic-mean lower bound from Jensen's inequalities.
Here u,v are the two square roots of eigenvalues of T. -/
theorem gram_bound (p u v R : ℝ) (hp : 0 ≤ p) (hu : 0 < u)
    (hR : 2*p*u^2*v^2 ≤ (u^2+v^2)*R) :
    p*(u^2+v^2)-2*R ≤ 2*p*(u-v)^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < u^2+v^2 by positivity)
  have h := mul_nonneg hp (show 0 ≤ (u-v)^4 by positivity)
  linarith only [hR, h]

/-- The interpolation coefficient in (8), after clearing denominators. -/
theorem kernel_algebra (a b x y : ℝ) :
    (a-b)*(x+y) - (a*x-b*y) = a*y-b*x := by ring

/-- Real polarization of the clipping step with nonpositive cross term. -/
theorem clipping (upper lower total qPos qNeg cross goal : ℝ)
    (hsum : upper + lower = total)
    (hclip : lower ≤ qNeg)
    (hsplit : total = qPos + qNeg - 2*cross)
    (hsign : cross ≤ 0) (hpos : goal ≤ qPos) :
    goal ≤ upper := by linarith

/-- Earlier absorption estimate, before strengthening (11). -/
theorem absorption (p m r e loss : ℝ) (hr : 1 ≤ r) (he : 0 ≤ e)
    (hp : (m-1)*p = 1)
    (h : 2*(1+r)*loss ≤ (m-1)*(2*p*e)) :
    loss ≤ e/2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1+r) by linarith)
  have h₁ := mul_le_mul_of_nonneg_right hr he
  have h₂ := congrArg (fun t : ℝ => 2*t*e) hp
  linarith only [h, h₁, h₂]

#print axioms pair_loss
#print axioms gram_bound
#print axioms kernel_algebra
#print axioms clipping
#print axioms absorption

end RefinedBMVShift
