import Mathlib

/-! Ternary addition read in base five is superadditive. This is the
finite digit inequality behind the radial coupling of the Cantor laws. -/

namespace Erdos142.RadixPaths.Quantile

def lift (a : ℕ) : ℕ :=
  if h : a=0 then 0 else 5*lift (a/3)+a%3
termination_by a
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private theorem digit (a : ℕ) : lift a = 5*lift (a/3)+a%3 := by
  by_cases h : a=0
  · subst a; simp [lift]
  · exact (lift.eq_def a).trans (dif_neg h)

private theorem with_carry (s : ℕ) : ∀ a b c : ℕ, c≤1 → a+b+c=s →
    lift a+lift b+c ≤ lift s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b c hc eq
    by_cases hz : s=0
    · subst s; obtain ⟨rfl,rfl,rfl⟩ : a=0 ∧ b=0 ∧ c=0 := by omega
      simp [lift]
    let j := (a%3+b%3+c)/3
    have jc : j≤1 := by dsimp [j]; omega
    have q : a/3+b/3+j=s/3 := by dsimp [j]; omega
    have carry := ih (s/3) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)) _ _ _ jc q
    have rem : a%3+b%3+c=3*j+s%3 := by dsimp [j]; omega
    rw [digit a,digit b,digit s]; omega

theorem superadditive (a b : ℕ) : lift a+lift b≤lift (a+b) := by
  simpa using with_carry (a+b) a b 0 (by decide) (by omega)

def ones (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b*ones b n+1

private theorem lift_ones (n : ℕ) : lift (ones 3 n)=ones 5 n := by
  induction n with
  | zero => simp [ones,lift]
  | succ n ih =>
    rw [ones,ones,digit]
    have q : (3*ones 3 n+1)/3 = ones 3 n := by omega
    have m : (3*ones 3 n+1)%3 = 1 := by omega
    rw [q,m,ih]

/-- The all-ones ternary offset converges to 1/2 after ternary normalization.
Its base-five increment is at least the all-ones base-five word, which
converges to 1/4 after base-five normalization. -/
theorem half_shift (a n : ℕ) : lift a+ones 5 n ≤ lift (a+ones 3 n) := by
  simpa [lift_ones] using superadditive a (ones 3 n)

end Erdos142.RadixPaths.Quantile
