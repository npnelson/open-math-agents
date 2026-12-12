import WordMean
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.Roots

/-! Coefficient extraction from the smooth projection formula.
The noncommutative expansion keeps the order of the chosen sites. -/

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix
noncomputable section
variable {d : ℕ}

theorem pencil_expansion (A B : CMatrix d) (N : ℕ) (t : ℝ) :
    (t • A+B)^N = ∑ s : Finset (Fin N), t^s.card • word A B s := by
  let f := MultilinearMap.mkPiAlgebraFin ℝ N (CMatrix d)
  have h : (t • A+B)^N = f ((fun _ => t • A) + (fun _ => B)) :=
    (MultilinearMap.mkPiAlgebraFin_apply_const _).symm
  rw [h, f.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  let c := fun i => if i ∈ s then t else 1
  let z := fun i => if i ∈ s then A else B
  have he : s.piecewise (fun _ => t • A) (fun _ => B) = fun i => c i • z i := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi, c, z]
  have hp : ∏ i, c i = t^s.card := by
    unfold c
    rw [Finset.prod_ite_mem_eq s (fun _ => t), Finset.prod_const]
  rw [he, f.map_smul_univ c z, hp]
  rfl

def coeffTrace (A B : CMatrix d) (N k : ℕ) :=
  ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k, (word A B s).trace.re

theorem trace_expansion (A B : CMatrix d) (N : ℕ) (t : ℝ) :
    ((t • A+B)^N).trace.re =
      ∑ k ∈ Finset.range (N+1), coeffTrace A B N k * t^k := by
  rw [pencil_expansion, ← Finset.powerset_univ, Finset.sum_powerset,
    Finset.card_univ, Fintype.card_fin, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold coeffTrace
  rw [Matrix.trace_sum, Complex.re_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.trace_smul, (Finset.mem_powersetCard.mp hs).2,
      Complex.real_smul, Complex.re_ofReal_mul, mul_comm]

open Polynomial in
private theorem compare_coeff (N n : ℕ) (hn : n ≤ N) (a b : ℕ → ℝ)
    (h : ∀ t : ℝ, (∑ k ∈ Finset.range (N+1), a k * t^k) =
      ∑ k ∈ Finset.range (N+1), b k * t^k) : a n = b n := by
  let p := fun c : ℕ → ℝ => ∑ k ∈ Finset.range (N+1), C (c k) * X^k
  have he : p a = p b := by
    apply Polynomial.funext
    intro t
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact h t
  have hc (c : ℕ → ℝ) : (p c).coeff n = c n := by
    unfold p
    rw [finsetSum_coeff]
    simp [Nat.lt_succ_of_le hn]
  rw [← hc a, ← hc b, he]

abbrev Tests := (ℝ × ℝ → ℝ)
abbrev Functional := Tests →ₗ[ℝ] ℝ

def mon (n m : ℕ) : Tests := fun z => z.1^n * z.2^m
def projects (W : Functional) (A B : CMatrix d) :=
  ∀ (t : ℝ) (N : ℕ), W (fun z => (t*z.1+z.2)^N) = ((t • A+B)^N).trace.re

theorem word_formula (W : Functional) (A B : CMatrix d) (hw : projects W A B) (n m : ℕ) :
    W (mon n m) = averageTrace n m A B := by
  let N := n+m
  have hn : n ≤ N := Nat.le_add_right _ _
  have he (t : ℝ) : (fun z : ℝ × ℝ => (t*z.1+z.2)^N) =
      ∑ k ∈ Finset.range (N+1), ((N.choose k : ℝ)*t^k) • mon k (N-k) := by
    funext z
    rw [add_pow, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.smul_apply, smul_eq_mul, mon, mul_pow]
    ring
  have h := compare_coeff N n hn (fun k => (N.choose k : ℝ)*W (mon k (N-k)))
    (coeffTrace A B N) (by
      intro t
      rw [← trace_expansion, ← hw, he, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, smul_eq_mul]
      ring)
  change (N.choose n : ℝ)*W (mon n (N-n)) = _ at h
  rw [show N-n=m by unfold N; omega] at h
  change W _ = coeffTrace A B N n / (N.choose n : ℝ)
  rw [← h, mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.choose_pos hn).ne')]

#print axioms word_formula
end
end RefinedBMVShift
