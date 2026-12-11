import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/- Soundness of the differential elimination step. No ordering or
   distinctness of the rates is required, and padding is permitted. -/
namespace RateCertificate
open Finset Set

theorem step (f g : ℝ → ℝ) (r : ℝ) (h : ∀ x, HasDerivAt f (r * f x + g x) x)
    (h0 : 0 ≤ f 0) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ f x := by
  let F := fun y => Real.exp (-r * y) * f y
  have hd (y : ℝ) : HasDerivAt F (Real.exp (-r * y) * g y) y := by
    have h1 : HasDerivAt (fun z : ℝ => -r * z) (-r) y := by
      simpa using (hasDerivAt_id' y).const_mul (-r)
    rw [show Real.exp (-r * y) * g y =
        (Real.exp (-r * y) * -r) * f y + Real.exp (-r * y) * (r * f y + g y) by ring]
    exact h1.exp.mul (h y)
  have hm : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y).deriv]
      exact mul_nonneg (Real.exp_pos _).le (hg _ (interior_subset hy))
  have hv : 0 ≤ F x :=
    (show 0 ≤ F 0 by simpa [F] using h0).trans (hm (self_mem_Ici) hx hx)
  exact nonneg_of_mul_nonneg_right hv (Real.exp_pos _)

variable {ι : Type*} [Fintype ι]

/-- The terminal vector must vanish. Earlier stages must have
nonnegative sums at zero, exactly the values emitted by the verifier. -/
def Valid (a : ι → ℝ) : List ℝ → (ι → ℝ) → Prop
  | [], w => ∀ i, w i = 0
  | r :: rs, w => 0 ≤ ∑ i, w i ∧ Valid a rs (fun i => (a i - r) * w i)

theorem sound (a : ι → ℝ) (rs : List ℝ) (w : ι → ℝ)
    (hv : Valid a rs w) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ ∑ i, w i * Real.exp (a i * x) := by
  induction rs generalizing w x with
  | nil =>
    simp only [Valid] at hv
    simp [hv]
  | cons r rs ih =>
    rw [Valid] at hv
    let u := fun i => (a i - r) * w i
    refine step (fun t => ∑ i, w i * Real.exp (a i * t))
      (fun t => ∑ i, u i * Real.exp (a i * t)) r ?_ ?_ (ih u hv.2) x hx
    · intro y
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply HasDerivAt.fun_sum
      intro i _
      have h : HasDerivAt (fun z : ℝ => a i * z) (a i) y := by
        simpa using (hasDerivAt_id' y).const_mul (a i)
      rw [show r * (w i * Real.exp (a i * y)) + u i * Real.exp (a i * y) =
          w i * (Real.exp (a i * y) * a i) by unfold u; ring]
      exact h.exp.const_mul (w i)
    · simpa using hv.1

#print axioms step
#print axioms sound
end RateCertificate
