import WordMoments
import BoxDifferences

/-! No powers in the second coordinate. The diagonal terms cancel,
leaving nonnegative segment integrals for every first degree. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ} {l R : ℝ} {a : Fin d → ℝ} {B : CMatrix d}

theorem line_inside (ha : ∀ i, a i ∈ Icc l R) (i j : Fin d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    linePt (a i) (a j) t ∈ Icc l R := by
  unfold linePt
  constructor
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr (ha j).1),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (ha i).1)]
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr (ha j).2),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (ha i).2)]

theorem seg_step (a : Fin d → ℝ) (B : CMatrix d) {f : ℝ → ℝ} (hf : Continuous f)
    (j : ℕ) (u v : ℝ) :
    segEval a B (fun t => ((u*t+v)*f t)*t^j) =
    u * segEval a B (fun t => f t*t^(j+1)) + v * segEval a B (fun t => f t*t^j) := by
  simp only [segEval, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  have hc (n : ℕ) : Continuous (fun t => f (linePt (a i) (a k) t) * linePt (a i) (a k) t^n) := by
    unfold linePt
    fun_prop
  rw [mul_left_comm u, mul_left_comm v, ← mul_add]
  congr 1
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (((hc (j+1)).const_mul u).intervalIntegrable _ _) (((hc j).const_mul v).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [pow_succ]
  ring

def matchesX (a : Fin d → ℝ) (B : CMatrix d) (M : MomentArray) (f : ℝ → ℝ) :=
  ∀ j, 2 * M j 0 = segEval a B (fun t => f t*t^j) -
    ∑ i, f (a i)*a i^j*(B i i).re^2

theorem matchesX.mul {M : MomentArray} {f : ℝ → ℝ} (h : matchesX a B M f)
    (hf : Continuous f) (u v : ℝ) (n : ℕ) :
    matchesX a B ((dx u v)^[n] M) (fun t => (u*t+v)^n*f t) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro j
    rw [Function.iterate_succ_apply', dx, mul_add, mul_left_comm (2:ℝ) u,
      mul_left_comm (2:ℝ) v, ih, ih]
    simp_rw [pow_succ' (u*_+v), mul_assoc (u*_+v) ((_+_)^n)]
    rw [seg_step a B (f := fun t => (u*t+v)^n*f t) (by fun_prop)]
    rw [mul_sub, mul_sub v, sub_add_sub_comm, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    exact sum_congr rfl (fun i _ => by rw [pow_succ]; ring)

theorem segment_sign (ha : ∀ i, a i ∈ Icc l R) (hb : B.IsHermitian) (α β : ℕ) :
    0 ≤ differenceTest (mixedMoment a B) l R α β 0 0 := by
  have h : matchesX a B (mixedMoment a B) (fun _ => 1) := by
    intro j
    have he := segment_moments hb (wordDual_power (diagR a) B) j
    change wordDual (diagR a) B (mon j 2) = _ at he
    rw [wordDual_mon] at he
    norm_num [mixedMoment, wordLoss, he]
    ring
  have hm := ((h.mul continuous_const (-1) R β).mul (by fun_prop) 1 (-l) α) 0
  unfold differenceTest
  simp only [Function.iterate_zero_apply]
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 2)
  rw [hm]
  simp only [one_mul, mul_one, neg_mul, pow_zero, neg_add_eq_sub, ← sub_eq_add_neg]
  apply sub_nonneg.mpr
  refine Finset.sum_le_sum (fun i _ => le_trans ?_ (Finset.single_le_sum
    (f := fun j => Complex.normSq (B i j) * ∫ t in (0:ℝ)..1,
      (linePt (a i) (a j) t-l)^α * (R-linePt (a i) (a j) t)^β) ?_ (mem_univ i)))
  · have hi : (B i i).re^2 ≤ Complex.normSq (B i i) := by
      rw [Complex.normSq_apply]; nlinarith [sq_nonneg (B i i).im]
    simp only [linePt, sub_self, mul_zero, add_zero, intervalIntegral.integral_const,
      sub_zero, one_smul]
    rw [mul_comm (Complex.normSq _)]
    exact mul_le_mul_of_nonneg_left hi (mul_nonneg (pow_nonneg (sub_nonneg.mpr (ha i).1) _)
      (pow_nonneg (sub_nonneg.mpr (ha i).2) _))
  · intro j _
    apply mul_nonneg (Complex.normSq_nonneg _)
    refine intervalIntegral.integral_nonneg zero_le_one (fun t ht => ?_)
    have hh := line_inside ha i j ht
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hh.1) _) (pow_nonneg (sub_nonneg.mpr hh.2) _)

#print axioms segment_sign
end
end RefinedBMVShift
