import RadixPaths

/-! A uniform endpoint digit must retain information about the outgoing carry.
This rules out sampling one endpoint backwards independently of that carry. -/

namespace Erdos142.RadixPaths.CarryBias
open Finset

def signedDigit (e : Fin 2) (z : Fin 3) : ℤ :=
  (if e=0 then 1 else -1)*((z.val:ℤ)-1)
private def charge (e : Fin 2) (y : Fin 3) : ℤ :=
  if y=1 then -1 else if (e=0 ↔ y=0) then 1 else 0

private theorem row : ∀ e j,
    (if letter 0 e j=1 then (1:ℤ) else 0)-signedDigit (next e j) (letter 2 e j) ≤
      charge e (letter 1 e j) := by decide

theorem bias {I : Type*} [Fintype I] (e : I → Fin 2) (j : I → Fin 6)
    (p : I → ℝ) (hp : ∀ i,0≤p i) (c : Fin 2 → ℝ)
    (middle : ∀ (t : Fin 2) (y : Fin 3), (∑ i,if (e i,letter 1 (e i) (j i))=(t,y)
        then p i else 0)=c t)
    (centre : (∑ i,if letter 0 (e i) (j i)=1 then p i else 0)=c 0+c 1) :
    c 0+c 1 ≤ ∑ i,p i*(signedDigit (next (e i) (j i)) (letter 2 (e i) (j i)) : ℝ) := by
  have q : ∀ t,(∑ y : Fin 3,charge t y)=0 := by decide
  have zero : (∑ i, p i*(charge (e i) (letter 1 (e i) (j i)) : ℝ))=0 := by
    calc
      _ = ∑ v : Fin 2 × Fin 3, (∑ i,if (e i,letter 1 (e i) (j i))=v then p i else 0)*(charge v.1 v.2:ℝ) := by
        simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro i _; simp [ite_mul]
      _ = 0 := by
        rw [Fintype.sum_prod_type]; simp only [middle,←mul_sum,←Int.cast_sum,q,Int.cast_zero,mul_zero,sum_const_zero]
  have h := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left
    (show (if letter 0 (e i) (j i)=1 then (1:ℝ) else 0)-
      (signedDigit (next (e i) (j i)) (letter 2 (e i) (j i)):ℝ) ≤
      charge (e i) (letter 1 (e i) (j i)) by exact_mod_cast row (e i) (j i)) (hp i))
  simp only [mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,centre,zero] at h
  linarith

end Erdos142.RadixPaths.CarryBias
