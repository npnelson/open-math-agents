import HingeDensity

/-! The chord bound and the sharp comparison with a constant multiplier. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

theorem chord_hinge (x y : ℝ) : segHinge x y ≤ (max x 0 + max y 0)/2 := by
  trans ∫ t in (0:ℝ)..1, linePt (max x 0) (max y 0) t
  · apply intervalIntegral.integral_mono_on zero_le_one
      ((show Continuous (fun t => max (linePt x y t) 0) by unfold linePt; fun_prop).intervalIntegrable _ _)
      ((show Continuous (linePt (max x 0) (max y 0)) by unfold linePt; fun_prop).intervalIntegrable _ _)
    intro t ht
    unfold linePt
    apply max_le
    · nlinarith [mul_le_mul_of_nonneg_left (le_max_left y 0) ht.1,
        mul_le_mul_of_nonneg_left (le_max_left x 0) (sub_nonneg.mpr ht.2)]
    · nlinarith [mul_nonneg ht.1 (le_max_right y 0),
        mul_nonneg (sub_nonneg.mpr ht.2) (le_max_right x 0)]
  unfold linePt
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((show Continuous (fun t : ℝ => t*(max y 0-max x 0)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id, smul_eq_mul]
  exact le_of_eq (by ring)

theorem chord_matrix (x : Fin d → ℝ) {H : CMatrix d} (hH : H.IsHermitian) :
    (∑ i, ∑ j, segHinge (x i) (x j) * Complex.normSq (H i j)) ≤
      ∑ i, max (x i) 0 * ((H^2) i i).re := by
  have hsq (i : Fin d) : ((H^2) i i).re = ∑ j, Complex.normSq (H i j) := by
    rw [sq, show H*H = H*Hᴴ by rw [hH.eq]]
    simp only [mul_apply, conjTranspose_apply, Complex.star_def, Complex.re_sum,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add, Complex.normSq_apply]
  have hs (i j : Fin d) : Complex.normSq (H j i) = Complex.normSq (H i j) := by
    rw [show H j i = star (H i j) from (congrArg (fun M : CMatrix d => M j i) hH.eq).symm]
    simp
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (chord_hinge (x i) (x j)) (Complex.normSq_nonneg (H i j))) ?_
  have he : (∑ i, ∑ j, max (x j) 0 * Complex.normSq (H i j)) =
      ∑ i, ∑ j, max (x i) 0 * Complex.normSq (H i j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs i j]
  simp_rw [hsq, mul_sum, show ∀ i j, (max (x i) 0 + max (x j) 0)/2 * Complex.normSq (H i j) =
    (max (x i) 0 * Complex.normSq (H i j) + max (x j) 0 * Complex.normSq (H i j))/2
      from fun _ _ => by ring]
  simp only [← sum_div, sum_add_distrib, he]
  exact le_of_eq (by ring)

variable (U : Rotation d) (y c : Fin d → ℝ)

theorem rotDiag_hinge (i : Fin d) (t : ℝ) :
    max (rotDiag U y i-t) 0 ≤ rotDiag U (fun j => max (y j-t) 0) i := by
  rw [← rotDiag_shift, rotDiag_sum, rotDiag_sum]
  exact max_le (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_left _ _)
    (Complex.normSq_nonneg _)) (sum_nonneg fun j _ => mul_nonneg (Complex.normSq_nonneg _)
      (le_max_right _ _))

theorem sqDensity_le (r : ℝ) (hc : ∀ i, c i ^ 2 ≤ r ^ 2) (t : ℝ) :
    sqDensity U y c t ≤ sqDensity U y (fun _ => r) t := by
  have h := chord_matrix (fun i => y i-t) (synth_herm (star U) c)
  rw [rotDiag_dual] at h
  have he : segEval y (synth (star U) (fun _ => r)) (fun v => max (v-t) 0) =
      ∑ i, r^2 * rotDiag U (fun j => max (y j-t) 0) i := by
    have ht := rotDiag_dual U (fun _ => r) (fun j => max (y j-t) 0)
    rw [← ht, sq, synth_mul, synth_const, synth_const]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i]
    · simp [linePt, Complex.normSq_apply]; ring
    · intro j _ hj
      simp [Matrix.one_apply_ne (Ne.symm hj)]
    · simp
  unfold sqDensity hingeLoss
  rw [he, shifted_hinge]
  refine le_trans (sub_le_sub h (le_refl _)) ?_
  simp only [← sum_sub_distrib, ← mul_sub]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i)
    (sub_nonneg.mpr (rotDiag_hinge U y i t))

#print axioms sqDensity_le
end
end RefinedBMVShift
