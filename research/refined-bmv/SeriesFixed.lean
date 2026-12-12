import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace RefinedBMVShift
open PowerSeries Finset
noncomputable section
variable {d : ℕ}

def agrees (n : ℕ) (x y : PowerSeries ℂ) := ∀ k, k < n → coeff k x = coeff k y

theorem agrees.mul {n : ℕ} {x y a b : PowerSeries ℂ}
    (h : agrees n x y) (g : agrees n a b) : agrees n (x*a) (y*b) := by
  intro k hk
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  have e := Finset.mem_antidiagonal.mp hij
  rw [h _ (by omega),g _ (by omega)]

theorem agrees.sub {n : ℕ} {x y a b : PowerSeries ℂ}
    (h : agrees n x y) (g : agrees n a b) : agrees n (x-a) (y-b) := by
  intro k hk
  rw [map_sub,map_sub,h k hk,g k hk]

theorem agrees.sum {n : ℕ} {x y : Fin d → PowerSeries ℂ}
    (h : ∀ i, agrees n (x i) (y i)) : agrees n (∑ i, x i) (∑ i, y i) := by
  intro k hk
  rw [map_sum,map_sum]
  exact sum_congr rfl fun i _ => h i k hk

theorem agrees.step {n : ℕ} {x y : PowerSeries ℂ} (a : PowerSeries ℂ)
    (h : agrees n x y) : agrees (n+1) (a+X*x) (a+X*y) := by
  rintro (_|k) hk
  · simp
  · rw [map_add,map_add,coeff_succ_X_mul,coeff_succ_X_mul,h k (by omega)]

theorem fixed_series (F : (Fin d → PowerSeries ℂ) → Fin d → PowerSeries ℂ)
    (hf : ∀ n x y, (∀ i, agrees n (x i) (y i)) → ∀ i, agrees (n+1) (F x i) (F y i)) :
    ∃ x, F x = x := by
  let v (n : ℕ) := F^[n] 0
  have hs (n : ℕ) : v (n+1) = F (v n) := Function.iterate_succ_apply' _ _ _
  have hr (n m : ℕ) (hn : n ≤ m) : ∀ i, agrees n (v n i) (v m i) := by
    induction n generalizing m with
    | zero => exact fun i k hk => by omega
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m => rw [hs,hs m]; exact hf n _ _ (ih m (by omega))
  let x (i : Fin d) := mk (fun k => coeff k (v (k+1) i))
  have hx (n : ℕ) (i : Fin d) : agrees n (x i) (v n i) := by
    intro k hk
    unfold x
    rw [coeff_mk]
    exact hr (k+1) n hk i k (Nat.lt_succ_self _)
  refine ⟨x,?_⟩
  funext i
  ext k
  rw [hf k _ _ (hx k) i k (Nat.lt_succ_self _), ← hs]
  simp [x]

#print axioms fixed_series
end
end RefinedBMVShift
