import GeneralChecks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The strengthened estimate (11), by a direct hyperbolic argument.
Write the two positive spectral values as exp(s+x), exp(s-x), x ≥ 0.
This proof avoids differentiating a measure-valued representation. -/

namespace RefinedBMVShift
open Real

private theorem from_zero {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hz : f 0 = 0) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun y _ => (h y).continuousAt.continuousWithinAt)
      (fun y _ => (h y).hasDerivWithinAt)
      (fun y hy => hg y (Set.mem_Ici.mp (interior_subset hy)))
  simpa only [hz] using hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx

private theorem cosh_support (x y : ℝ) :
    cosh x + sinh x * (y - x) ≤ cosh y := by
  rw [cosh_eq, cosh_eq, sinh_eq]
  linarith only [tangent y x, tangent (-y) (-x)]

set_option maxHeartbeats 800000 in
private theorem aux_sinh (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (p+2)*(p+3)*sinh (p*x) + p*(1-p)*sinh ((p+2)*x) - 4*p*(p+2)*sinh x := by
  let a := (p+2)*(p+3)
  let b := p*(1-p)
  let c := 4*p*(p+2)
  let f0 := fun y : ℝ => a * sinh (p*y) + b * sinh ((p+2)*y) - c * sinh y
  let f1 := fun y : ℝ => a * p * cosh (p*y) + b * (p+2) * cosh ((p+2)*y) - c * cosh y
  let f2 := fun y : ℝ => a * p * p * sinh (p*y) + b * (p+2) * (p+2) * sinh ((p+2)*y) - c * sinh y
  let f3 := fun y : ℝ => a * p * p * p * cosh (p*y) + b * (p+2) * (p+2) * (p+2) * cosh ((p+2)*y) - c * cosh y
  have d0 : ∀ y, HasDerivAt f0 (f1 y) y := by
    intro y
    have h := (((((hasDerivAt_id' y).const_mul p).sinh).const_mul (a)).add
      ((((hasDerivAt_id' y).const_mul (p+2)).sinh).const_mul (b))).sub
        ((Real.hasDerivAt_sinh y).const_mul c)
    convert h using 1 <;> first | rfl | (unfold f1; ring)
  have d1 : ∀ y, HasDerivAt f1 (f2 y) y := by
    intro y
    have h := (((((hasDerivAt_id' y).const_mul p).cosh).const_mul (a * p)).add
      ((((hasDerivAt_id' y).const_mul (p+2)).cosh).const_mul (b * (p+2)))).sub
        ((Real.hasDerivAt_cosh y).const_mul c)
    convert h using 1 <;> first | rfl | (unfold f2; ring)
  have d2 : ∀ y, HasDerivAt f2 (f3 y) y := by
    intro y
    have h := (((((hasDerivAt_id' y).const_mul p).sinh).const_mul (a * p * p)).add
      ((((hasDerivAt_id' y).const_mul (p+2)).sinh).const_mul (b * (p+2) * (p+2)))).sub
        ((Real.hasDerivAt_sinh y).const_mul c)
    convert h using 1 <;> first | rfl | (unfold f3; ring)
  have t : ∀ y, 0 ≤ y → 0 ≤ f3 y := by
    intro y hy
    have hl := mul_le_mul_of_nonneg_left (cosh_support y (p*y))
      (show 0 ≤ a * p * p * p by unfold a; positivity)
    have hu := mul_le_mul_of_nonneg_left (cosh_support y ((p+2)*y))
      (show 0 ≤ b * (p+2) * (p+2) * (p+2) by
        have : 0 ≤ 1-p := sub_nonneg.mpr hp'
        unfold b
        positivity)
    have : 0 ≤ 1-p := sub_nonneg.mpr hp'
    have hs : 0 ≤ p*(1-p)*(p+2)*(2*p^2+8*p+4)*y*sinh y := by positivity
    dsimp [f3, a, b, c] at *
    linarith only [hl, hu, hs]
  have t2 := from_zero d2 (by simp [f2]) t
  have t1 := from_zero d1 (by simp [f1, a, b, c]; ring) t2
  exact from_zero d0 (by simp [f0]) t1 x hx

/-- Normalized divided-difference inequality, valid for every real p in (0,1]. -/
theorem sinh_gap (p x : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (hx : 0 < x) :
    3*(1+p)*(p - sinh (p*x) / sinh x) ≤ p*(1-p)*(cosh ((1+p)*x)-1) := by
  have h := aux_sinh p hp hp' x hx.le
  have he : sinh ((p+2)*x) - sinh (p*x) = 2*sinh x*cosh ((1+p)*x) := by
    rw [show (p+2)*x = (1+p)*x+x by ring, show p*x = (1+p)*x-x by ring,
        sinh_add, sinh_sub]
    ring
  apply le_of_mul_le_mul_right _ (sinh_pos_iff.mpr hx)
  rw [mul_assoc _ (p - _), sub_mul, div_mul_cancel₀ _ (sinh_pos_iff.mpr hx).ne']
  linarith only [h, congrArg (fun t => p*(1-p)*t) he]

#print axioms sinh_gap

noncomputable def rootT (p x : ℝ) := exp (-(1+p)*x/2)

/-- R of section 6, evaluated at e^x and e^y. -/
noncomputable def resolventGram (p x y : ℝ) :=
  if x = y then p * rootT p x ^ 2 else (exp (-p*y)-exp (-p*x))/(exp x-exp y)

private theorem sharp_ordered (p x y : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (h : y < x) :
    3*(1+p)*(p*(rootT p x ^ 2 + rootT p y ^ 2)-2*resolventGram p x y) ≤
      2*p*(2+p)*(rootT p x-rootT p y)^2 := by
  let s := (x+y)/2
  let t := (x-y)/2
  let w := exp (-(1+p)*s)
  have ht : 0 < t := by unfold t; linarith
  have he : resolventGram p x y = w * (sinh (p*t) / sinh t) := by
    have hn : exp (-p*y)-exp (-p*x) = exp (-p*s) * (2*sinh (p*t)) := by
      rw [sinh_eq, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), mul_sub,
          ← exp_add, ← exp_add, show -p*s+p*t = -p*y by unfold s t; ring,
          show -p*s + -(p*t) = -p*x by unfold s t; ring]
    have hd : exp x-exp y = exp s * (2*sinh t) := by
      rw [sinh_eq, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), mul_sub,
          ← exp_add, ← exp_add, show s+t = x by unfold s t; ring,
          show s + -t = y by unfold s t; ring]
    unfold resolventGram
    rw [if_neg h.ne', hn, hd, mul_div_mul_comm, ← exp_sub,
        mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0),
        show -p*s-s = -(1+p)*s by ring]
  have hsum : rootT p x ^ 2 + rootT p y ^ 2 = 2*w*cosh ((1+p)*t) := by
    unfold rootT w
    rw [cosh_eq, pow_two, pow_two, ← exp_add, ← exp_add,
        show -(1+p)*x/2 + -(1+p)*x/2 = -(1+p)*s + -((1+p)*t) by unfold s t; ring,
        show -(1+p)*y/2 + -(1+p)*y/2 = -(1+p)*s + (1+p)*t by unfold s t; ring,
        exp_add, exp_add]
    ring
  have hmul : rootT p x * rootT p y = w := by
    unfold rootT w s
    rw [← exp_add]
    congr 1
    ring
  have hs := mul_le_mul_of_nonneg_left (sinh_gap p t hp hp' ht) (show 0 ≤ w from (exp_pos _).le)
  rw [he, hsum, show (rootT p x-rootT p y)^2 = 2*w*cosh ((1+p)*t)-2*w by
    linarith only [hsum, hmul]]
  linarith only [hs]

/-- The improved (11), including repeated eigenvalues. -/
theorem sharp_kernel (p x y : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    3*(1+p)*(p*(rootT p x ^ 2 + rootT p y ^ 2)-2*resolventGram p x y) ≤
      2*p*(2+p)*(rootT p x-rootT p y)^2 := by
  rcases lt_trichotomy y x with h | h | h
  · exact sharp_ordered p x y hp hp' h
  · subst y
    simp [resolventGram]
    linarith
  · have he : resolventGram p x y = resolventGram p y x := by
      unfold resolventGram
      rw [if_neg h.ne, if_neg h.ne', ← neg_sub (exp (-p*x)), ← neg_sub (exp y), neg_div_neg_eq]
    rw [he, add_comm (rootT p x ^ 2), sub_sq_comm]
    exact sharp_ordered p y x hp hp' h

#print axioms sharp_kernel
end RefinedBMVShift
