import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Root persistence for families of polynomials of bounded degree. No
control on leading coefficients, multiplicities or derivatives is needed. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section

private theorem product_bound (z w : ℂ) (s : Multiset ℂ)
    (h : ∀ a ∈ s, ‖w-z‖ ≤ ‖z-a‖) :
    ‖(s.map (w - ·)).prod‖ ≤ 2^s.card * ‖(s.map (z - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : ‖w-a‖ ≤ 2*‖z-a‖ := by
      linarith [norm_sub_le_norm_sub_add_norm_sub w z a, h a (by simp)]
    have ht := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul]
    refine le_trans (mul_le_mul ha ht (norm_nonneg _) (by positivity)) ?_
    exact le_of_eq (by ring)

/-- A dramatic change of value within a ball forces a nearby zero. -/
theorem root_barrier (p : ℂ[X]) {N : ℕ} (hn : p.natDegree ≤ N) {z w : ℂ}
    (h : 2^N * ‖p.eval z‖ < ‖p.eval w‖) :
    ∃ a : ℂ, ‖z-a‖ < ‖w-z‖ ∧ p.eval a = 0 := by
  by_contra! hbad
  have hs : ∀ a ∈ p.roots, ‖w-z‖ ≤ ‖z-a‖ :=
    fun a ha => le_of_not_gt (fun e => hbad a e (isRoot_of_mem_roots ha))
  apply h.not_ge
  have h1 := product_bound z w p.roots hs
  have h2 : (2:ℝ)^p.roots.card ≤ 2^N :=
    pow_le_pow_right₀ (by norm_num) ((card_roots' p).trans hn)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots w, (IsAlgClosed.splits p).eval_eq_prod_roots z,
    norm_mul, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
    (norm_nonneg _)

/-- With a nonzero witness inside the chosen ball, every sufficiently
small perturbation has a root in that same ball. -/
theorem root_persists (p : ℂ → ℂ[X]) {N : ℕ} (hn : ∀ y, (p y).natDegree ≤ N)
    (hc : ∀ z, Continuous (fun y => (p y).eval z)) {z w b : ℂ}
    (hz : (p b).eval z = 0) (hw : (p b).eval w ≠ 0) :
    ∀ᶠ y in 𝓝 b, ∃ a : ℂ, ‖z-a‖ < ‖w-z‖ ∧ (p y).eval a = 0 := by
  have h : (2:ℝ)^N * ‖(p b).eval z‖ < ‖(p b).eval w‖ := by
    rw [hz, norm_zero, mul_zero]
    exact norm_pos_iff.mpr hw
  filter_upwards [((continuous_const.mul (hc z).norm).tendsto b).eventually_lt
    ((hc w).norm.tendsto b) h] with y hy
  exact root_barrier _ (hn y) hy

#print axioms root_persists
end
end RefinedBMVShift
