import SmoothLimit
import ForwardHinge

/-! Integrate the finite differences before taking any derivative.
The left side below is an integral over slopes. -/
namespace RefinedBMVShift
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

variable {ζ : Measure (ℝ × ℝ)} {J : ℝ → ℝ → ℝ}

theorem diff_integrable
    (hi : ∀ c : ℝ, 0 ≤ c → Integrable
      (fun z : ℝ × (ℝ × ℝ) => J z.1 (z.1*z.2.1+z.2.2+c)) (slopes.prod ζ))
    {h : ℝ} (hh : 0 < h) :
    Integrable (Function.uncurry (diffLine J h)) (slopes.prod ζ) := by
  have h₀ := hi 0 le_rfl
  have h₁ := hi h hh.le
  have h₂ := hi (h+h) (by positivity)
  simp only [add_zero] at h₀
  simp only [← add_assoc] at h₂
  exact (((h₂.sub h₁).div_const h).sub ((h₁.sub h₀).div_const h)).div_const h

theorem diff_integral {a b h : ℝ} (hh : 0 < h) (f : ℝ → ℝ)
    (hi : ∀ c : ℝ, 0 ≤ c → Integrable (fun s => J s (s*a+b+c)) slopes)
    (he : ∀ c : ℝ, 0 ≤ c → (∫ s, J s (s*a+b+c) ∂slopes) = f (b+c)) :
    (∫ s, diffLine J h s (a,b) ∂slopes) = delta2 h f b := by
  have h₀ := hi 0 le_rfl
  have h₁ := hi h hh.le
  have h₂ := hi (h+h) (by positivity)
  have t₀ := he 0 le_rfl
  have t₂ := he (h+h) (by positivity)
  simp only [add_zero] at h₀ t₀
  simp only [← add_assoc] at h₂ t₂
  have hi' := integral_sub ((h₂.sub h₁).div_const h) ((h₁.sub h₀).div_const h)
  simp only [Pi.sub_apply] at hi'
  simp only [diffLine, delta2, fwd]
  rw [integral_div, hi',
      integral_div, integral_div, integral_sub h₂ h₁, integral_sub h₁ h₀, t₂, he h hh.le, t₀]

def strictMass (c : ℝ → ℝ) (u : ℝ) (z : ℝ × ℝ) :=
  if c z.1*z.2 < u then 2*c z.1 else 0

theorem hinge_limit {c : ℝ → ℝ} (hm : Measurable c) (hp : ∀ a, 0 < c a)
    (hi : Integrable (fun z => c z.1) ζ) (u : ℝ) :
    Tendsto (fun n => ∫ z, delta2 (stepSize n) (sqLow (c z.1) u) z.2 ∂ζ)
      atTop (𝓝 (∫ z, strictMass c u z ∂ζ)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => 2*c z.1) ?_ (hi.const_mul _) ?_ ?_
  · intro n
    unfold delta2 fwd sqLow
    fun_prop
  · exact fun n => Eventually.of_forall fun _ => delta_bound (hp _) (step_pos n) u _
  · exact Eventually.of_forall fun _ => delta_limit (hp _) u _

#print axioms hinge_limit
#print axioms diff_integral
end
end RefinedBMVShift
