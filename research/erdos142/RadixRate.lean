import Mathlib

/-! A rational exponential consequence of the binomial matching bound.
This numerical certificate uses exact natural-number arithmetic. -/

namespace Erdos142.RadixPaths
open Finset

private lemma choose_power (a b j : ℕ) : (a.choose b)^j≤(a*j).choose (b*j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ,Nat.add_choose_eq]
    exact (Nat.mul_le_mul_right _ ih).trans (single_le_sum
      (fun p _ => Nat.zero_le ((a*j).choose p.1*a.choose p.2))
      (show (b*j,b)∈antidiagonal (b*j+b) by simp))

set_option maxRecDepth 16000 in
private lemma base_rate :
    29^1200*4096^100 ≤ (10:ℕ)^1200*(Nat.choose 1200 500*Nat.choose 700 400*3888^100) := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 500≤1200),
    Nat.choose_eq_factorial_div_factorial (by decide : 400≤700)]
  decide +kernel

theorem rate_bound (j m : ℕ)
    (h : (1200*j).choose (500*j)*(700*j).choose (400*j)*3888^(100*j)≤3*4096^(100*j)*m) :
    29^(1200*j)≤3*m*10^(1200*j) := by
  have base := Nat.pow_le_pow_left base_rate j
  simp only [mul_pow,←pow_mul] at base
  have count := Nat.mul_le_mul (choose_power 1200 500 j) (choose_power 700 400 j)
  have full := (Nat.mul_le_mul_right (3888^(100*j)) count).trans h
  have comp := base.trans (Nat.mul_le_mul_left (10^(1200*j)) full)
  have bound : 29^(1200*j)*4096^(100*j)≤(3*m*10^(1200*j))*4096^(100*j) := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using comp
  exact Nat.le_of_mul_le_mul_right bound (by positivity)

end Erdos142.RadixPaths
