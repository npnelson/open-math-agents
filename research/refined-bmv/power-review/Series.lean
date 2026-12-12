import ExtraGap

/-! Exact summation and quantitative bounds for every finite truncation. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace Filter Finset
open scoped Topology
noncomputable section
variable {d : ℕ} {H K : CMatrix d} {n m : ℕ}

def increment (H K : CMatrix d) (m j : ℕ) :=
  reversal H K (2^j*m) + remainderHS H K (2^j*m)

theorem increment_nonneg (hH : H.IsHermitian) (hK : K.IsHermitian) (m j : ℕ) :
    0 ≤ increment H K m j :=
  add_nonneg (reversal_nonneg _ _ _) (remainder_nonneg hH hK _)

theorem finite_doubling (H K : CMatrix d) (m l : ℕ) :
    ∑ j ∈ range l, increment H K m j = slice H K m - slice H K (2^l*m) := by
  have h (j : ℕ) : increment H K m j =
      slice H K (2^j*m) - slice H K (2^(j+1)*m) := by
    rw [increment, ← dyadic_step, pow_succ', Nat.mul_assoc]
  simp only [h]
  simpa only [pow_zero, one_mul] using sum_range_sub' (fun j => slice H K (2^j*m)) l

theorem dyadic_series (hH : H.IsHermitian) (hK : K.IsHermitian) (hm : 0 < m) :
    HasSum (increment H K m) (slice H K m - (exp (H+K)).trace.re) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (increment_nonneg hH hK m)]
  have ht : Tendsto (fun j : ℕ => 2^j*m) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right (2^j) hm)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  simp only [finite_doubling]
  exact tendsto_const_nhds.sub ((slice_limit H K).comp ht)

theorem product_series (hH : H.IsHermitian) (hK : K.IsHermitian) (n : ℕ) (hm : 0 < m) :
    HasSum (increment (n • H) (m • K) m)
      (testProduct H K n m - (exp (n • H + m • K)).trace.re) := by
  rw [← slice_test H K n m hm]
  exact dyadic_series (hH.smul (show IsSelfAdjoint n from rfl))
    (hK.smul (show IsSelfAdjoint m from rfl)) hm

def wordCorrection (H K : CMatrix d) (n m : ℕ) :=
  if 2 ≤ m then gap n m * commutatorGap H K n m else 0

theorem wordCorrection_nonneg (H K : CMatrix d) (n m : ℕ) :
    0 ≤ wordCorrection H K n m := by
  unfold wordCorrection
  split
  · apply mul_nonneg _ (hsSquare_nonneg _)
    unfold gap
    split <;> positivity
  · exact le_rfl

theorem word_bound (hn : 0 < n) (hl : n ≤ m) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    testProduct H K n m + wordCorrection H K n m ≤
      averageTrace n m (exp H) (exp K) := by
  unfold wordCorrection
  split
  · exact quantitative_matrix hn hl (by assumption) hH hK
  · rw [add_zero]
    exact ordered_product_bound hn hl hH hK

theorem quantitative_series (hn : 0 < n) (hl : n ≤ m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (l : ℕ) :
    (exp (n • H + m • K)).trace.re + wordCorrection H K n m +
      ∑ j ∈ range l, increment (n • H) (m • K) m j ≤
        averageTrace n m (exp H) (exp K) := by
  have hm := hn.trans_le hl
  have hh := product_series hH hK n hm
  have hb := hh.summable.sum_le_tsum (range l) (fun j _ =>
    increment_nonneg (hH.smul (show IsSelfAdjoint n from rfl))
      (hK.smul (show IsSelfAdjoint m from rfl)) m j)
  rw [hh.tsum_eq] at hb
  linarith [word_bound hn hl hH hK]

end
end RefinedBMVShift
#print axioms RefinedBMVShift.product_series
#print axioms RefinedBMVShift.quantitative_series
