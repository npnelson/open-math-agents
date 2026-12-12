import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform weak compositions. Adding a ball in one bin gives both the
normalization recurrence and the weighted deletion identity. -/
namespace SharpBMV
open Finset Real
noncomputable section
variable {m : ℕ}

abbrev Box (m : ℕ) := Fin m → ℕ

def gaps (m q : ℕ) : Finset (Box m) := piAntidiag univ q
def mass (m q : ℕ) : ℝ := (gaps m q).card
def K (k : Box m) (i : Fin m) : ℝ := k i
def bump (i : Fin m) (k : Box m) : Box m :=
  fun j => k j + if j = i then 1 else 0
def dot (k : Box m) (x : Fin m → ℝ) := ∑ i, K k i * x i

@[simp] theorem mem {k : Box m} {q : ℕ} : k ∈ gaps m q ↔ ∑ j, k j = q := by
  simp [gaps]

@[simp] theorem bump_here (i : Fin m) (k : Box m) :
    K (bump i k) i = K k i + 1 := by simp [K,bump]

theorem bump_there {i j : Fin m} (h : j ≠ i) (k : Box m) :
    K (bump i k) j = K k j := by simp [K,bump,h]

theorem dot_bump (i : Fin m) (k : Box m) (x : Fin m → ℝ) :
    dot (bump i k) x = dot k x + x i := by
  simp [dot,K,bump,add_mul,sum_add_distrib,ite_mul]

theorem shift (q : ℕ) (i : Fin m) (f : Box m → ℝ) :
    ∑ k ∈ gaps m (q+1), (if k i = 0 then 0 else f k) =
      ∑ k ∈ gaps m q, f (bump i k) := by
  have e (k : Box m) : (if k i = 0 then 0 else f k) = if k i ≠ 0 then f k else 0 := by split <;> simp_all
  simp_rw [e]
  rw [← sum_filter]
  symm
  refine sum_bij (fun k _ => bump i k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    simp [bump,sum_add_distrib,mem.mp hk]
  · intro k _ l _ he
    funext j
    exact Nat.add_right_cancel (congrFun he j)
  · intro l hl
    obtain ⟨hl,hi⟩ := mem_filter.mp hl
    let k : Box m := fun j => l j - if j = i then 1 else 0
    have he : bump i k = l := by
      funext j
      by_cases h : j = i
      · subst j
        simp [bump,k]
        omega
      · simp [bump,k,h]
    refine ⟨k,?_,he⟩
    have h := mem.mp hl
    rw [← he] at h
    simp [bump,sum_add_distrib] at h
    exact mem.mpr h

theorem marked (q : ℕ) (i : Fin m) (f : Box m → ℝ) :
    ∑ k ∈ gaps m (q+1), K k i * f k =
      ∑ k ∈ gaps m q, (K k i + 1) * f (bump i k) := by
  have hs := shift q i (fun k => K k i * f k)
  simp only [bump_here] at hs
  rw [← hs]
  refine sum_congr rfl fun k _ => ?_
  split
  · simp [K, *]
  · rfl

theorem first (q : ℕ) (i : Fin m) :
    ∑ k ∈ gaps m (q+1), K k i = (∑ k ∈ gaps m q, K k i) + mass m q := by
  simpa [sum_add_distrib,mass] using marked q i (fun _ => 1)

theorem first_eq (q : ℕ) (i j : Fin m) :
    ∑ k ∈ gaps m q, K k i = ∑ k ∈ gaps m q, K k j := by
  induction q with
  | zero =>
    have he : gaps m 0 = {0} := by
      ext k
      simp [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),funext_iff]
    simp [he,K]
  | succ q ih => rw [first, first q j, ih]

theorem first_total (q : ℕ) (i : Fin m) :
    (m:ℝ) * ∑ k ∈ gaps m q, K k i = q * mass m q := by
  calc
    _ = ∑ _j : Fin m, ∑ k ∈ gaps m q, K k i := by simp
    _ = ∑ j : Fin m, ∑ k ∈ gaps m q, K k j :=
      sum_congr rfl (fun j _ => first_eq q i j)
    _ = ∑ _k ∈ gaps m q, (q:ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      unfold K
      rw [← Nat.cast_sum, mem.mp hk]
    _ = _ := by simp [mass,mul_comm]

theorem recurrence (hm : 0 < m) (q : ℕ) :
    ((q:ℝ)+1)*mass m (q+1) = (q+m:ℝ)*mass m q := by
  let i : Fin m := ⟨0,hm⟩
  have h := first_total (q+1) i
  rw [first,Nat.cast_add,Nat.cast_one,mul_add,first_total] at h
  linarith

theorem total_dot (hm : 0 < m) (q : ℕ) (x : Fin m → ℝ) :
    ∑ k ∈ gaps m q, dot k x = ((q:ℝ)/m * ∑ j, x j) * mass m q := by
  have hp : (m:ℝ) ≠ 0 := by positivity
  unfold dot
  rw [sum_comm,mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul]
  apply mul_left_cancel₀ hp
  rw [← mul_assoc,first_total]
  field_simp

def deleted (i j : Fin m) (q : ℕ) (f : Box m → ℝ) :=
  ∑ k ∈ gaps m q, if k j = 0 then (K k i + 1) * f k else 0

theorem delete_eq {i j : Fin m} (h : i ≠ j) (q : ℕ) (f : Box m → ℝ)
    (hf : ∀ k, f (bump i k) = f (bump j k)) :
    deleted i j q f = ∑ k ∈ gaps m q, f k := by
  cases q with
  | zero =>
    apply sum_congr rfl
    intro k hk
    have hz : ∀ l, k l = 0 := by
      simpa [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] using mem.mp hk
    simp [hz,K]
  | succ q =>
    have hs := shift q j (fun k => (K k i+1)*f k)
    simp only [bump_there h, ← hf] at hs
    rw [← marked] at hs
    unfold deleted
    rw [← sub_eq_zero,← sum_sub_distrib]
    refine Eq.trans (b := ∑ k ∈ gaps m (q+1),
      (K k i * f k - (if k j = 0 then 0 else (K k i+1)*f k))) ?_ ?_
    · refine sum_congr rfl fun k _ => ?_
      split <;> ring
    · rw [sum_sub_distrib,hs,sub_self]
end
end SharpBMV
