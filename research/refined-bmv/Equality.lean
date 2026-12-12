import Rigidity
import GoldenCase

/-! Equality characterization for the refined BMV lower bound.
The product comparison is only asserted with the smaller count first. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace Finset
noncomputable section
variable {d : ℕ} {H K : CMatrix d}

variable {n m : ℕ}

theorem ordered_product_bound (hn : 0 < n) (h : n ≤ m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) :
    testProduct H K n m ≤ averageTrace n m (exp H) (exp K) := by
  by_cases hm : 2 ≤ m
  · obtain ⟨F⟩ := frame_exists H K hH hK (offset n m)
    refine le_trans (le_add_of_nonneg_right ?_) (quantitative_bound hn h hm F)
    apply mul_nonneg
    · unfold gap
      split <;> positivity
    · unfold energy entryForm
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  · have hn' : n = 1 := by omega
    have hm' : m = 1 := by omega
    subst n m
    rw [product_single,single_pair]

theorem ordered_product_eq_iff (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) :
    averageTrace n m (exp H) (exp K) = testProduct H K n m ↔ Commute H K := by
  constructor
  · intro he
    obtain ⟨F⟩ := frame_exists H K hH hK (offset n m)
    apply frame_rigid hn hm hH hK F
    have hh := quantitative_bound hn h hm F
    rw [he,add_le_iff_nonpos_right] at hh
    have hp : 0 < gap n m := by
      have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      unfold gap
      split <;> positivity
    apply le_antisymm
    · exact nonpos_of_mul_nonpos_right hh hp
    · unfold energy entryForm
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  · intro hc
    exact le_antisymm ((commuting H K hc n m).le.trans
      (exponential_le_product hH hK n m (hn.trans_le h))) (ordered_product_bound hn h hH hK)

theorem ordered_lower_rigid (hn : 0 < n) (h : n ≤ m)
    (hH : H.IsHermitian) (hK : K.IsHermitian)
    (he : averageTrace n m (exp H) (exp K) = (exp (n • H + m • K)).trace.re) :
    Commute H K := by
  by_cases hm : 2 ≤ m
  · apply (ordered_product_eq_iff hn h hm hH hK).mp
    exact le_antisymm (he.le.trans (exponential_le_product hH hK n m (hn.trans_le h)))
      (ordered_product_bound hn h hH hK)
  have hn' : n = 1 := by omega
  have hm' : m = 1 := by omega
  subst n m
  rw [one_smul,one_smul] at he
  have ht : (1/2:ℝ) ≠ 0 := by norm_num
  exact (exp_transfer hK ht (exp_transfer hH ht (one_rigid hH hK he.le)).symm).symm

theorem lower_eq_iff (hn : 0 < n) (hm : 0 < m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) :
    averageTrace n m (exp H) (exp K) = (exp (n • H + m • K)).trace.re ↔ Commute H K := by
  refine ⟨fun he => ?_,fun hc => commuting H K hc n m⟩
  rcases le_total n m with h|h
  · exact ordered_lower_rigid hn h hH hK he
  · rw [exchange,add_comm (n • H)] at he
    exact (ordered_lower_rigid hm h hK hH he).symm

theorem strict_lower (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hc : ¬ Commute H K) :
    (exp (n • H + m • K)).trace.re < averageTrace n m (exp H) (exp K) :=
  lt_of_le_of_ne (OMA.Physics.refined_bmv_general_lower_bound.main d n m hd hn hm H K hH hK)
    (fun e => hc ((lower_eq_iff hn hm hH hK).mp e.symm))

#print axioms ordered_product_bound
#print axioms ordered_product_eq_iff
#check lower_eq_iff
#print axioms lower_eq_iff
#print axioms strict_lower
end
end RefinedBMVShift
