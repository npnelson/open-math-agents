import EqualSpectral

/-! The optimal correction at four copies for every smaller count,
including unrestricted equal counts. -/
namespace SharpBMV.EqualFour
open Matrix RefinedBMVShift Finset Filter
open OMA.Physics.refined_bmv_general_lower_bound
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
variable {I : Type} [Fintype I] {d : ℕ}

open NormedSpace

/-- The symmetric two-block comparison in every finite dimension. -/
theorem comparison {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    6 * Four.middle A B 4 + testProduct A B 4 4 ≤
      7 * averageTrace 4 4 (exp A) (exp B) := by
  obtain ⟨x,M,P,hr,hp,h⟩ := spectral ha hb
  have hm : Matches M P := h
  have ht := estimate hp (show ∀ i, 0 < Real.exp (x i) from fun i => Real.exp_pos _)
  rw [mean_eq hr hm,balanced_eq hr hm,ordered_eq hr hm] at ht
  linarith only [ht]

theorem equal_four {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    testProduct A B 4 4 + 6/7 * commutatorGap A B 4 4 ≤
      averageTrace 4 4 (exp A) (exp B) := by
  linarith only [comparison ha hb, Four.bridge ha hb 4]

theorem sharp_all_four {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {n : ℕ} (hn : 0 < n) (hl : n ≤ 4) :
    testProduct A B n 4 + sharpCoeff n 4 * commutatorGap A B n 4 ≤
      averageTrace n 4 (exp A) (exp B) := by
  rcases hl.eq_or_lt with h|h
  · subst n
    rw [show sharpCoeff 4 4 = 6/7 by norm_num [sharpCoeff]]
    exact equal_four ha hb
  exact Four.sharp_four_lt ha hb hn h

theorem optimal_all_four {n : ℕ} (hn : 0 < n) (hl : n ≤ 4) :
    IsGreatest {c : ℝ | Triple.Universal n 4 c} (sharpCoeff n 4) := by
  refine ⟨fun _ _ hH hK => sharp_all_four hH hK hn hl, ?_⟩
  intro c hc
  exact upper hn (by decide : 2 ≤ 4) (fun H K => hc H K)

#check comparison
#check equal_four
#check optimal_all_four
#print axioms comparison
#print axioms equal_four
#print axioms optimal_all_four
end
end SharpBMV.EqualFour
