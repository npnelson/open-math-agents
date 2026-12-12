import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A local inverse of exp gives the product formula for any differentiable
curve through 1 in a real Banach algebra. No matrix logarithm is assumed. -/
namespace RefinedBMVShift
open NormedSpace Filter
open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A]

theorem power_limit {f : ℝ → A} {X : A} (h₀ : f 0 = 1) (h : HasDerivAt f X 0) :
    Tendsto (fun j : ℕ => (f (j:ℝ)⁻¹)^j) atTop (𝓝 (exp X)) := by
  let I := ContinuousLinearEquiv.refl ℝ A
  have he : HasStrictFDerivAt exp (I : A →L[ℝ] A) 0 := hasStrictFDerivAt_exp_zero
  let g := he.localInverse exp I 0
  have hz : f 0 = exp (0:A) := by rw [h₀, exp_zero]
  have hg : g (f 0) = 0 := by rw [hz]; exact he.localInverse_apply_image
  have hd : HasDerivAt (g ∘ f) X 0 :=
    he.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq _ h hz.symm
  have ht : Tendsto (fun j : ℕ => (j:ℝ)⁻¹) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun j : ℕ => (j:ℝ) • g (f (j:ℝ)⁻¹)) atTop (𝓝 X) := by
    simpa only [Function.comp_def, zero_add, hg, sub_zero, inv_inv] using
      hd.tendsto_slope_zero_right.comp ht
  have hf := h.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
  rw [hz] at hf
  apply ((exp_continuous.tendsto _).comp hs).congr'
  filter_upwards [hf.eventually he.eventually_right_inverse] with j hj
  change exp ((j:ℝ) • g (f (j:ℝ)⁻¹)) = _
  rw [Nat.cast_smul_eq_nsmul, exp_nsmul]
  exact congrArg (fun v : A => v ^ j) hj

theorem symmetric_product_limit (X Y : A) :
    Tendsto (fun j : ℕ =>
      (exp ((j:ℝ)⁻¹ • X) * exp ((j:ℝ)⁻¹ • Y) * exp ((j:ℝ)⁻¹ • X))^j)
      atTop (𝓝 (exp (X+Y+X))) := by
  apply power_limit (f := fun t : ℝ => exp (t • X) * exp (t • Y) * exp (t • X))
  · simp
  have hx := hasDerivAt_exp_smul_const X (0:ℝ)
  have hy := hasDerivAt_exp_smul_const Y (0:ℝ)
  simpa only [zero_smul, exp_zero, one_mul, mul_one, Pi.mul_def] using (hx.mul hy).mul hx

#print axioms symmetric_product_limit
end RefinedBMVShift
