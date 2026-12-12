import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.OfFn

import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
Definitions from proposed statement lefttosolve2/open-math-agents#217870.
General lower bound of the refined Bessis–Moussa–Villani conjecture.
https://lefttosolve.com/physics/p/refined-bmv-general-lower-bound
-/

namespace OMA.Physics.refined_bmv_general_lower_bound

open scoped BigOperators

abbrev CMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Multiply in increasing order of position. The chosen sites carry A. -/
noncomputable def word {d len : ℕ} (A B : CMatrix d) (sites : Finset (Fin len)) :
    CMatrix d :=
  (List.ofFn (fun j : Fin len => if j ∈ sites then A else B)).prod

/-- Each n-element subset chooses one formal word of n copies of A and m of B. -/
noncomputable def averageTrace {d : ℕ} (n m : ℕ) (A B : CMatrix d) : ℝ :=
  (∑ s ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard n,
    ((word A B s).trace).re) / (Nat.choose (n + m) n : ℝ)

open NormedSpace

variable {d : ℕ}

theorem exchange (n m : ℕ) (A B : CMatrix d) :
    averageTrace n m A B = averageTrace m n B A := by
  unfold averageTrace
  rw [Nat.add_comm m n, Nat.choose_symm_add]
  congr 1
  refine Finset.sum_nbij' (fun s => sᶜ) (fun s => sᶜ) ?_ ?_
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
  · intro s hs
    simp only [Finset.mem_powersetCard] at hs ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hs.2]; omega⟩
  · intro s hs
    simp only [Finset.mem_powersetCard] at hs ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hs.2]; omega⟩
  · intro s _
    simp [word, ite_not]

theorem single_pair (A B : CMatrix d) : averageTrace 1 1 A B = (A * B).trace.re := by
  unfold averageTrace
  rw [Finset.powersetCard_one, Finset.sum_map, Fin.sum_univ_two]
  simp [word, List.ofFn_succ, Matrix.trace_mul_comm B A]

private theorem exp_list (l : List (CMatrix d))
    (h : ∀ a ∈ l, ∀ b ∈ l, Commute a b) :
    (l.map exp).prod = exp l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : Commute a l.sum :=
      Commute.list_sum_right _ _ (fun b hb => h _ (by simp) b (by simp [hb]))
    have hl : ∀ b ∈ l, ∀ c ∈ l, Commute b c :=
      fun b hb c hc => h _ (by simp [hb]) _ (by simp [hc])
    rw [List.map_cons, List.prod_cons, ih hl, List.sum_cons, Matrix.exp_add_of_commute _ _ ha]

private theorem commuting_word (H K : CMatrix d) (h : Commute H K)
    (n m : ℕ) (s : Finset (Fin (n+m))) (hs : s.card = n) :
    word (exp H) (exp K) s = exp (n • H + m • K) := by
  let f := fun j : Fin (n+m) => if j ∈ s then H else K
  have hc : ∀ a ∈ List.ofFn f, ∀ b ∈ List.ofFn f, Commute a b := by
    intro a ha b hb
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' f a).mp ha
    obtain ⟨j,rfl⟩ := (List.mem_ofFn' f b).mp hb
    unfold f
    split <;> split <;> first | exact Commute.refl _ | exact h | exact h.symm
  have hf (i : Fin (n+m)) :
      f i = (if i ∈ s then H else 0) + (if i ∈ sᶜ then K else 0) := by
    by_cases hi : i ∈ s <;> simp [f, hi]
  have he : word (exp H) (exp K) s = ((List.ofFn f).map exp).prod := by
    rw [List.map_ofFn]
    simp [word, f, Function.comp_def, apply_ite exp]
  rw [he, exp_list _ hc, Fin.sum_ofFn]
  simp_rw [hf, Finset.sum_add_distrib]
  rw [Finset.sum_ite_mem_eq s (fun _ => H), Finset.sum_ite_mem_eq sᶜ (fun _ => K),
      Finset.sum_const, Finset.sum_const, Finset.card_compl, Fintype.card_fin, hs,
      Nat.add_sub_cancel_left]

/-- An unconditional equality case of the proposed conjecture. -/
theorem commuting (H K : CMatrix d) (h : Commute H K) (n m : ℕ) :
    averageTrace n m (exp H) (exp K) = (exp (n • H + m • K)).trace.re := by
  unfold averageTrace
  have he := fun s (hs : s ∈ (Finset.univ : Finset (Fin (n+m))).powersetCard n) =>
    congrArg (fun W : CMatrix d => W.trace.re)
      (commuting_word H K h n m s (Finset.mem_powersetCard.mp hs).2)
  rw [Finset.sum_congr rfl he, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ (by
        exact_mod_cast (Nat.choose_pos (show n ≤ n+m by omega)).ne')]

#print axioms exchange
#print axioms single_pair
#print axioms commuting
end OMA.Physics.refined_bmv_general_lower_bound
