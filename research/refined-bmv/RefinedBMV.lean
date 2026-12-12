import BuildSeries

/-! Unconditional refined BMV lower bound. The statement of main and
the word definitions in WordMean follow the proposal in PR 217870.
The quantitative comparison is proved before exchanging the counts. -/

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
variable {d : ℕ}

theorem all_word_signs (d : ℕ) : CountableSigns d :=
  countable_of_cut (cut_of_series (simple_series d))

open NormedSpace in
theorem quantitative_bound
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) := by
  exact quantitative_of_series (simple_series d) hn h hm F

#print axioms all_word_signs
#print axioms quantitative_bound
end RefinedBMVShift

namespace OMA.Physics.refined_bmv_general_lower_bound

theorem main (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) := by
  exact RefinedBMVShift.general_of_series d n m hd hn hm H K hH hK
    (RefinedBMVShift.simple_series d)

#check main
#print axioms main
end OMA.Physics.refined_bmv_general_lower_bound
