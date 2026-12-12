import SegmentMoments

/-! A hinge averaged along a segment. Its mixed-sign remainder is
exactly one squared norm, including arbitrary complex entries. -/
namespace RefinedBMVShift
open MeasureTheory Set
noncomputable section

def segHinge (x y : ℝ) := ∫ t in (0:ℝ)..1, max (linePt x y t) 0

private theorem linear_area (x y c : ℝ) :
    (∫ t in (0:ℝ)..c, linePt x y t) = x*c+c^2*(y-x)/2 := by
  unfold linePt
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((show Continuous (fun t : ℝ => t*(y-x)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id, smul_eq_mul]
  ring

theorem segHinge_symm (x y : ℝ) : segHinge x y = segHinge y x := by
  have he : ∀ t, max (linePt y x (1-t)) 0 = max (linePt x y t) 0 := by
    intro t
    unfold linePt
    congr 1
    ring
  have hi := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
    (fun t => max (linePt y x t) 0) 1
  simpa only [segHinge, he, sub_self, sub_zero] using hi

theorem segHinge_cross {x y : ℝ} (hx : 0 < x) (hy : y ≤ 0) :
    segHinge x y = x^2/(2*(x-y)) := by
  have hd : 0 < x-y := by linarith
  let c := x/(x-y)
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : c*(x-y) = x := div_mul_cancel₀ x hd.ne'
  have hi : Continuous (fun t => max (linePt x y t) 0) := by unfold linePt; fun_prop
  rw [segHinge, ← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable 0 c) (hi.intervalIntegrable c 1)]
  have left : (∫ t in (0:ℝ)..c, max (linePt x y t) 0) = ∫ t in (0:ℝ)..c, linePt x y t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hc] at ht
    apply max_eq_left
    unfold linePt
    linarith [mul_le_mul_of_nonneg_right ht.2 hd.le]
  have right : (∫ t in c..1, max (linePt x y t) 0) = ∫ _ in c..(1:ℝ), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hc'] at ht
    apply max_eq_right
    unfold linePt
    linarith [mul_le_mul_of_nonneg_right ht.1 hd.le]
  rw [left, right, linear_area]
  simp only [intervalIntegral.integral_zero, add_zero]
  unfold c
  field_simp
  ring

def segResidual (x y : ℝ) (H L : ℂ) :=
  segHinge x y * Complex.normSq (H+L) - (x+y)/2 * Complex.normSq H -
    (max x 0 + max y 0) * innerR H L

theorem cross_square {x y : ℝ} (hx : 0 < x) (hy : y ≤ 0) (H L : ℂ) :
    segResidual x y H L = Complex.normSq ((y:ℂ)*H+(x:ℂ)*L) / (2*(x-y)) := by
  have hd : 0 < x-y := by linarith
  rw [segResidual, segHinge_cross hx hy, max_eq_left hx.le, max_eq_right hy]
  simp only [innerR, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
  field_simp
  ring

private theorem ordered_residual {x y : ℝ} (h : y ≤ x) (H L : ℂ) :
    0 ≤ segResidual x y H L := by
  rcases le_or_gt x 0 with hx|hx
  · have hy := h.trans hx
    have he : segHinge x y = 0 := by
      unfold segHinge
      conv_rhs => rw [← intervalIntegral.integral_zero (a := (0:ℝ)) (b := 1) (μ := volume) (E := ℝ)]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      apply max_eq_right
      unfold linePt
      exact add_nonpos hx (mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr h))
    rw [segResidual, he, max_eq_right hx, max_eq_right hy]
    simpa only [zero_mul, zero_add, sub_zero, zero_sub, neg_nonneg] using
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (add_nonpos hx hy)
        (by norm_num : (0:ℝ) ≤ 2)) (Complex.normSq_nonneg H)
  rcases le_or_gt y 0 with hy|hy
  · rw [cross_square hx hy]
    exact div_nonneg (Complex.normSq_nonneg _) (by linarith)
  have he : segHinge x y = (x+y)/2 := by
    trans ∫ t in (0:ℝ)..1, linePt x y t
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      apply max_eq_left
      unfold linePt
      linarith [mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr h)]
    rw [linear_area]
    ring
  have he' : segResidual x y H L = (x+y)/2*Complex.normSq L := by
    rw [segResidual, he, max_eq_left hx.le, max_eq_left hy.le]
    simp only [innerR, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  rw [he']
  exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)

theorem segResidual_nonneg (x y : ℝ) (H L : ℂ) : 0 ≤ segResidual x y H L := by
  rcases le_total y x with h|h
  · exact ordered_residual h H L
  · rw [segResidual, segHinge_symm, add_comm x y, add_comm (max x 0)]
    exact ordered_residual h H L

#print axioms cross_square
#print axioms segResidual_nonneg
end
end RefinedBMVShift
