import RefinedBMVStandalone
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! Transport from position subsets to Boolean words and from Hermitian
generators to the real continuous functional calculus of positive matrices.
This module imports no conjecture statements. -/
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open OMA.Physics.refined_bmv_general_lower_bound NormedSpace
namespace RefinedBMVShift
variable {d : ℕ}

theorem bool_mean (A B : CMatrix d) (n m : ℕ) :
    ((∑ w ∈ Finset.univ.filter
        (fun w : Fin (n + m) → Bool => (Finset.univ.filter (w · = true)).card = n),
      (List.ofFn fun i => if w i then A else B).prod.trace) / (n + m).choose n : ℂ).re =
      averageTrace n m A B := by
  rw [Complex.div_natCast_re,Complex.re_sum,averageTrace]
  congr 1
  let pick (w : Fin (n+m) → Bool) := Finset.univ.filter (w · = true)
  let mark (s : Finset (Fin (n+m))) := fun i => decide (i ∈ s)
  have inv (s) : pick (mark s) = s := by ext; simp [pick,mark]
  refine Finset.sum_nbij' pick mark ?_ ?_ ?_ (fun s _ => inv s) ?_
  · intro w hw
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp hw).2⟩
  · intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change (pick (mark s)).card = n
    rw [inv,(Finset.mem_powersetCard.mp hs).2]
  · intro w _
    funext i
    simp [mark,pick]
  · intro w _
    simp [word,pick]

theorem empty_first (H K : CMatrix d) (m : ℕ) :
    averageTrace 0 m (exp H) (exp K) = (exp (m • K)).trace.re := by
  have e := commuting K K (Commute.refl _) 0 m
  rw [zero_smul,zero_add] at e
  rw [← e]
  simp [averageTrace,word]

theorem all_natural_counts (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (n m : ℕ) :
    (exp (n • H + m • K)).trace.re ≤ averageTrace n m (exp H) (exp K) := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · exact (commuting H K (show Commute H K from Subsingleton.elim (H*K) (K*H)) n m).symm.le
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [zero_smul,zero_add,empty_first]
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · rw [zero_smul,add_zero,exchange,empty_first]
  exact OMA.Physics.refined_bmv_general_lower_bound.main d n m hd hn hm H K hH hK

theorem positive_log_bound (A B : CMatrix d) (ha : A.PosDef) (hb : B.PosDef) (n m : ℕ) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
      averageTrace n m A B := by
  have hx : IsSelfAdjoint (cfc Real.log A) := IsSelfAdjoint.log (a := A)
  have hy : IsSelfAdjoint (cfc Real.log B) := IsSelfAdjoint.log (a := B)
  have hs : IsSelfAdjoint ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B) :=
    ((IsSelfAdjoint.all (n:ℝ)).smul hx).add ((IsSelfAdjoint.all (m:ℝ)).smul hy)
  rw [CFC.real_exp_eq_normedSpace_exp hs,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
  have h := all_natural_counts _ _ (Matrix.isHermitian_iff_isSelfAdjoint.mpr hx)
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr hy) n m
  have eA : exp (cfc Real.log A) = A := CFC.exp_log A ha.isStrictlyPositive
  have eB : exp (cfc Real.log B) = B := CFC.exp_log B hb.isStrictlyPositive
  rwa [eA,eB] at h

#print axioms bool_mean
#print axioms positive_log_bound
end RefinedBMVShift
