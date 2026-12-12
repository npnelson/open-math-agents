import RightRamp

/-! Move a one-sided difference of an arbitrary integrable test onto
a difference of two hinge sums by translation. The density uses the
lower hinges. Equal total traces give the same difference for upper hinges. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter
noncomputable section
variable {d : ℕ}

def lineDensity (x y : Fin d → ℝ) (w : ℝ) :=
  ∑ i, (max (w-x i) 0 - max (w-y i) 0)

def LineMarginal (ζ : Measure (ℝ × ℝ)) (s : ℝ) (x y : Fin d → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Integrable g →
    (∫ z, g (s*z.1+z.2) ∂ζ) = ∫ w, g w * lineDensity x y w

private theorem density_bound (x y : Fin d → ℝ) (w : ℝ) :
    ‖lineDensity x y w‖ ≤ ∑ i, |y i-x i| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs]
  simpa only [sub_sub_sub_cancel_left] using
    abs_max_sub_max_le_abs (w-x i) (w-y i) 0

private theorem cut_sum (x y : Fin d → ℝ) (w h : ℝ) (g : ℝ → ℝ) :
    (g w * lineDensity x y w - g w * lineDensity x y (w-h))/h =
      (∑ i, g w * ramp h 1 (w-x i)) - ∑ i, g w * ramp h 1 (w-y i) := by
  simp only [lineDensity, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ramp, mul_one, sub_right_comm w h]
  ring

theorem marginal_difference {ζ : Measure (ℝ × ℝ)} {s : ℝ} {x y : Fin d → ℝ}
    (hm : LineMarginal ζ s x y) {g : ℝ → ℝ} (hg : Integrable g)
    {h : ℝ} (hh : 0 < h) :
    (∫ z, (g (s*z.1+z.2)-g (s*z.1+z.2+h))/h ∂ζ) =
      (∑ i, rampIntegral g h (x i)) - ∑ i, rampIntegral g h (y i) := by
  have hc : Continuous (lineDensity x y) := by unfold lineDensity; fun_prop
  have hi : Integrable (fun w => g w * lineDensity x y w) :=
    hg.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall (density_bound x y))
  have hj : Integrable (fun w => g (w+h) * lineDensity x y w) :=
    (hg.comp_add_right h).mul_bdd hc.aestronglyMeasurable (Eventually.of_forall (density_bound x y))
  have hk : Integrable (fun w => g w * lineDensity x y (w-h)) :=
    hg.mul_bdd (hc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun w => density_bound x y (w-h))
  have he : (∫ w, g (w+h) * lineDensity x y w) = ∫ w, g w * lineDensity x y (w-h) := by
    simpa only [add_sub_cancel_right] using
      integral_add_right_eq_self (μ := volume) (fun w => g w * lineDensity x y (w-h)) h
  have hI (v : Fin d → ℝ) (i : Fin d) (_ : i ∈ Finset.univ) := cut_integrable hg hh (v i)
  have ha := integrable_finsetSum _ (hI x)
  have hb := integrable_finsetSum _ (hI y)
  have hs := hm (fun w => (g w - g (w+h))/h) ((hg.sub (hg.comp_add_right h)).div_const h)
  rw [hs]
  simp only [div_mul_eq_mul_div, sub_mul, integral_div, integral_sub hi hj, he]
  rw [← integral_sub hi hk, ← integral_div]
  simp_rw [cut_sum]
  rw [integral_sub ha hb, integral_finsetSum _ (hI x), integral_finsetSum _ (hI y)]
  rfl

#print axioms marginal_difference
end
end RefinedBMVShift
