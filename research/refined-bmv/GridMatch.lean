import GammaGrid

/-! Matching the uniform grid of size N+L to the sorted union of the
grids of sizes N and L. The counting argument retains all ties. -/
namespace RefinedBMVShift
open Finset
noncomputable section

private def parts (N L : ℕ) : Fin (N+L) → ℝ :=
  fun i => Sum.elim (@grid N) (@grid L) (finSumFinEquiv.symm i)

def paired (N L : ℕ) := parts N L ∘ Tuple.sort (parts N L)

theorem paired_sum (N L : ℕ) (g : ℝ → ℝ) :
    (∑ i, g (paired N L i)) = (∑ i : Fin N, g (grid i)) + ∑ i : Fin L, g (grid i) := by
  trans ∑ i, g (parts N L i)
  · exact Equiv.sum_comp (Tuple.sort (parts N L)) (g ∘ parts N L)
  trans ∑ i : Fin N ⊕ Fin L, g (Sum.elim (@grid N) (@grid L) i)
  · exact finSumFinEquiv.symm.sum_comp (fun i => g (Sum.elim (@grid N) (@grid L) i))
  rw [Fintype.sum_sum_type]
  rfl

private theorem grid_count (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ i : Fin k, if grid i ≤ x then (1:ℝ) else 0) ≤ k*x := by
  rw [sum_boole]
  let s := univ.filter (fun i : Fin k => grid i ≤ x)
  change (s.card : ℝ) ≤ k*x
  by_cases hs : s.Nonempty
  · let i := s.max' hs
    have hsub : s ⊆ Iic i := fun _ hj => mem_Iic.mpr (le_max' s _ hj)
    have hi : grid i ≤ x := (mem_filter.mp (s.max'_mem hs)).2
    have hk := Nat.zero_lt_of_lt i.isLt
    have hc := card_le_card hsub
    rw [Fin.card_Iic] at hc
    rw [mul_comm]
    refine le_trans ?_ ((div_le_iff₀ (by positivity : (0:ℝ) < k)).mp hi)
    exact_mod_cast hc
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp only [card_empty, Nat.cast_zero]
    positivity

theorem grid_le_paired (N L : ℕ) (i : Fin (N+L)) : grid i ≤ paired N L i := by
  let x := paired N L i
  have hx : 0 < x := by
    unfold x paired
    simp only [Function.comp_apply, parts]
    cases (finSumFinEquiv (m := N) (n := L)).symm (Tuple.sort (parts N L) i) with
    | inl a => exact grid_pos a
    | inr a => exact grid_pos a
  have hsub : Iic i ⊆ univ.filter (fun j => paired N L j ≤ x) :=
    fun j hj => mem_filter.mpr ⟨mem_univ _, Tuple.monotone_sort _ (mem_Iic.mp hj)⟩
  have hc := card_le_card hsub
  rw [Fin.card_Iic] at hc
  have hk := Nat.zero_lt_of_lt i.isLt
  apply (div_le_iff₀ (by positivity : (0:ℝ) < ((N+L:ℕ):ℝ))).mpr
  calc
    _ ≤ ∑ j, if paired N L j ≤ x then (1:ℝ) else 0 := by rw [sum_boole]; exact_mod_cast hc
    _ = _ := paired_sum N L (fun y => if y ≤ x then (1:ℝ) else 0)
    _ ≤ (N:ℝ)*x + (L:ℝ)*x := add_le_add (grid_count N hx.le) (grid_count L hx.le)
    _ = _ := by rw [Nat.cast_add, mul_comm (paired N L i), add_mul]

#print axioms grid_le_paired
end
end RefinedBMVShift
