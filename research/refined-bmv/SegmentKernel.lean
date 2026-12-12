import KernelSigns
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Identify the coefficient in the integrated quadratic form with the
power average along a segment in the spectrum of the first letter. -/

namespace RefinedBMVShift
open Real Set
noncomputable section

private theorem seg_int (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (r+1)*(b-a)*(∫ t in (0:ℝ)..1, (a+t*(b-a))^r) = b^(r+1)-a^(r+1) := by
  let f := fun t : ℝ => a+t*(b-a)
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < f t := by
    unfold f
    rcases le_total a b with h|h
    · exact add_pos_of_pos_of_nonneg ha (mul_nonneg ht.1 (sub_nonneg.mpr h))
    · linarith only [mul_le_mul_of_nonpos_right ht.2 (sub_nonpos.mpr h), hb]
  have hc (x : ℝ) : ContinuousOn (fun t => f t ^ x) (Icc (0:ℝ) 1) :=
    (show ContinuousOn f (Icc 0 1) by unfold f; fun_prop).rpow_const
      (fun t ht => Or.inl (hp _ ht).ne')
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun t => f t^(r+1)) ((r+1)*(b-a)*f t^r) t := by
    have h : HasDerivAt f (b-a) t := by
      simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (b-a)).const_add a)
    have h' := h.rpow_const (p := r+1) (Or.inl (hp _ (Ioo_subset_Icc_self ht)).ne')
    exact h'.congr_deriv (by rw [add_sub_cancel_right]; ring)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hc _)
    hd ((continuousOn_const.mul (hc r)).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul] at he
  simpa [f] using he

private theorem root_eq (p x : ℝ) :
    (exp x)^(1+p) * (rootT p x)^2 = 1 := by
  unfold rootT
  rw [← exp_mul, pow_two, ← exp_add, ← exp_add,
      show x*(1+p)+(-(1+p)*x/2 + -(1+p)*x/2) = 0 by ring, exp_zero]

private theorem root_shift (p x : ℝ) :
    exp x * (rootT p x)^2 = exp (-p*x) := by
  unfold rootT
  rw [pow_two, ← exp_add, ← exp_add]
  congr 1
  ring

theorem segment_kernel {ι : Type} (p : ℝ) (hp : -1 < p) (x : ι → ℝ) (i j : ι) :
    L p x i j = (roots p x i)^2 * (roots p x j)^2 *
      ∫ t in (0:ℝ)..1, (exp (x i)+t*(exp (x j)-exp (x i)))^(1+p) := by
  have h₂ : 0 < 2+p := by linarith
  unfold L avg roots resolventGram
  split
  · next h =>
    simp only [h, sub_self, mul_zero, add_zero]
    simp only [intervalIntegral.integral_const, sub_zero, one_smul]
    rw [div_eq_iff h₂.ne']
    have he := root_eq p (x j)
    linear_combination -(2+p)*rootT p (x j)^2 * he
  · next h =>
    let a := exp (x i)
    let b := exp (x j)
    let v := (rootT p (x i))^2
    let w := (rootT p (x j))^2
    have hab : a-b ≠ 0 := sub_ne_zero.mpr (fun he => h (exp_injective he))
    have he := seg_int a b (1+p) (exp_pos _) (exp_pos _)
    rw [rpow_add (show 0 < b from exp_pos _) (1+p) 1, rpow_one,
        rpow_add (show 0 < a from exp_pos _) (1+p) 1, rpow_one] at he
    have hv : a^(1+p)*v = 1 := root_eq _ _
    have hw : b^(1+p)*w = 1 := root_eq _ _
    rw [← root_shift p (x j), ← root_shift p (x i)]
    change (2*((v+w)/2)+(b*w-a*v)/(a-b))/(2+p) =
      v*w*∫ t in (0:ℝ)..1, (a+t*(b-a))^(1+p)
    apply (div_eq_iff h₂.ne').mpr
    apply mul_right_cancel₀ hab
    rw [add_mul, div_mul_cancel₀ _ hab]
    linear_combination v*w*he - a*w*hv + b*v*hw

#print axioms segment_kernel
end
end RefinedBMVShift
