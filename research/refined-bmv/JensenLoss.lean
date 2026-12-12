import FinitePinching
import Mathlib.Analysis.Complex.JensenFormula

/-! A positive candidate density for the elliptic problem. The exceptional
value is only used at eigenvalues of the complex matrix. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory MeromorphicOn Metric Real Set Matrix
noncomputable section
variable {d : ℕ}

def detLine (M : CMatrix d) (z : ℂ) := (M + z • star M).det

theorem analytic_detLine (M : CMatrix d) (z : ℂ) :
    AnalyticAt ℂ (detLine M) z := by
  change AnalyticAt ℂ (fun w : ℂ => (M + w • star M).det) z
  simp only [Matrix.det_apply', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

def jensenLoss (M : CMatrix d) :=
  if M.det = 0 then 0 else
    circleAverage (fun z => Real.log ‖detLine M z‖) 0 1 - Real.log ‖M.det‖

theorem jensenLoss_nonneg (M : CMatrix d) : 0 ≤ jensenLoss M := by
  unfold jensenLoss
  split
  · exact le_rfl
  next h =>
    have ha : AnalyticOnNhd ℂ (detLine M) (closedBall 0 |(1:ℝ)|) :=
      fun z _ => analytic_detLine M z
    have he : detLine M 0 = M.det := by simp [detLine]
    rw [ha.circleAverage_log_norm one_ne_zero (he.symm ▸ h : detLine M 0 ≠ 0),
      he, add_sub_cancel_right]
    apply finsum_nonneg
    intro w
    by_cases hw : w ∈ closedBall (0:ℂ) |(1:ℝ)|
    · apply mul_nonneg (mod_cast ha.divisor_nonneg w)
      by_cases hz : w = 0
      · simp [hz]
      simp only [mem_closedBall, dist_zero_right, abs_one] at hw
      simp only [zero_sub, norm_neg, one_mul]
      exact Real.log_nonneg ((one_le_inv₀ (norm_pos_iff.mpr hz)).mpr hw)
    simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hw]

theorem measurable_jensenLoss {M : ℝ × ℝ → CMatrix d} (h : Continuous M) :
    Measurable (fun w => jensenLoss (M w)) := by
  have hd : Continuous (fun w => (M w).det) := h.matrix_det
  have hz : MeasurableSet {w | (M w).det = 0} :=
    (isClosed_eq hd continuous_const).measurableSet
  unfold jensenLoss
  refine Measurable.ite hz measurable_const (Measurable.sub ?_ hd.measurable.norm.log)
  simp only [circleAverage, smul_eq_mul, intervalIntegral.integral_of_le
    (by positivity : (0:ℝ) ≤ 2*π)]
  apply Measurable.const_mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  apply Measurable.log
  apply Continuous.measurable
  unfold detLine
  fun_prop

#print axioms measurable_jensenLoss
#print axioms jensenLoss_nonneg
end
end RefinedBMVShift
