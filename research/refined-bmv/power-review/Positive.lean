import RefinedBMVQuantitative
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! Quantitative form for positive definite inputs and all natural counts.
The Boolean word bijection and empty word reduction are adapted from the
companion proof at npnelson/open-math-agents@706f81fb109. -/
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

noncomputable def positiveCorrection (A B : CMatrix d) (n m l : ℕ) : ℝ :=
  if 0 < n ∧ 0 < m then correction (cfc Real.log A) (cfc Real.log B) n m l else 0

theorem log_commute_iff {A B : CMatrix d} (ha : A.PosDef) (hb : B.PosDef) :
    Commute (cfc Real.log A) (cfc Real.log B) ↔ Commute A B := by
  have hx := Matrix.isHermitian_iff_isSelfAdjoint.mpr (IsSelfAdjoint.log (a := A))
  have hy := Matrix.isHermitian_iff_isSelfAdjoint.mpr (IsSelfAdjoint.log (a := B))
  have eA : exp (cfc Real.log A) = A := CFC.exp_log A ha.isStrictlyPositive
  have eB : exp (cfc Real.log B) = B := CFC.exp_log B hb.isStrictlyPositive
  constructor
  · intro h
    have he := h.exp_left.exp_right
    rwa [eA,eB] at he
  · intro h
    have he : Commute (exp ((1:ℝ) • cfc Real.log A)) (exp ((1:ℝ) • cfc Real.log B)) := by
      rwa [one_smul, one_smul, eA, eB]
    exact (exp_transfer hy one_ne_zero (exp_transfer hx one_ne_zero he).symm).symm

theorem positive_all {A B : CMatrix d} (ha : A.PosDef) (hb : B.PosDef) (n m l : ℕ) :
    let z := (cfc Real.exp ((n:ℝ) • cfc Real.log A + (m:ℝ) • cfc Real.log B)).trace.re
    let g := positiveCorrection A B n m l
    0 ≤ g ∧ z + g ≤ averageTrace n m A B ∧
      (g = 0 ↔ n = 0 ∨ m = 0 ∨ Commute A B) ∧
      (averageTrace n m A B = z ↔ n = 0 ∨ m = 0 ∨ Commute A B) ∧
      (averageTrace n m A B = z + g ↔ n = 0 ∨ m = 0 ∨ Commute A B) := by
  have hx : IsSelfAdjoint (cfc Real.log A) := IsSelfAdjoint.log (a := A)
  have hy : IsSelfAdjoint (cfc Real.log B) := IsSelfAdjoint.log (a := B)
  have hs : IsSelfAdjoint ((n:ℝ) • cfc Real.log A + (m:ℝ) • cfc Real.log B) :=
    ((IsSelfAdjoint.all (n:ℝ)).smul hx).add ((IsSelfAdjoint.all (m:ℝ)).smul hy)
  have eA : exp (cfc Real.log A) = A := CFC.exp_log A ha.isStrictlyPositive
  have eB : exp (cfc Real.log B) = B := CFC.exp_log B hb.isStrictlyPositive
  have hw : averageTrace n m A B = averageTrace n m (exp (cfc Real.log A)) (exp (cfc Real.log B)) := by
    rw [eA,eB]
  dsimp only [positiveCorrection]
  rw [CFC.real_exp_eq_normedSpace_exp hs, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
    hw, ← log_commute_iff ha hb]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [empty_first]
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · rw [exchange]
    simp [empty_first]
  simp only [if_pos (And.intro hn hm), hn.ne', hm.ne', false_or]
  have hH := Matrix.isHermitian_iff_isSelfAdjoint.mpr hx
  have hK := Matrix.isHermitian_iff_isSelfAdjoint.mpr hy
  obtain ⟨hg,hl,hz,he⟩ := quantitative_all hn hm hH hK l
  exact ⟨hg,hl,hz,lower_eq_iff hn hm hH hK,he⟩

#print axioms positive_all
end RefinedBMVShift
