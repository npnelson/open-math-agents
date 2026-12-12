import UnitMoments

/-! Pair the last Euler factors. The larger of i/r and j/s is always
at least (i+j)/(r+s), so one of the two last factors can be removed
by a probability mixture. No sorting or rationality assumption is needed. -/
namespace RefinedBMVShift
open Real MeasureTheory Set Filter Topology
noncomputable section

def eulerPart (x : ℝ) (n : ℕ) :=
  ∏ k ∈ Finset.range n, (1 + x/((k:ℝ)+1))

def eulerPair (r s : ℝ) (i j : ℕ) (q : ℝ) :=
  eulerPart (r*q) i * eulerPart (s*q) j / eulerPart ((r+s)*q) (i+j)

theorem eulerPart_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < eulerPart x n :=
  Finset.prod_pos (fun k _ => by positivity)

private theorem pair_flip (r s : ℝ) (i j : ℕ) : eulerPair r s i j = eulerPair s r j i := by
  ext q
  unfold eulerPair
  rw [mul_comm (eulerPart _ _), add_comm r, Nat.add_comm i]

private theorem pair_step {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (i j : ℕ)
    (h : r*j ≤ s*((i:ℝ)+1)) (ih : UnitMoments (eulerPair r s i j)) :
    UnitMoments (eulerPair r s (i+1) j) := by
  have he : r/((i:ℝ)+1) ≤ (r+s)/((i:ℝ)+j+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  have eq : eulerPair r s (i+1) j = fun q => eulerPair r s i j q *
      ((1 + r/((i:ℝ)+1)*q)/(1+(r+s)/((i:ℝ)+j+1)*q)) := by
    funext q
    unfold eulerPair eulerPart
    rw [show i+1+j = i+j+1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
      Nat.cast_add]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [eq]
  exact ih.mul (UnitMoments.factor (by positivity) (by positivity) he)

theorem euler_pair_law {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (i j : ℕ) :
    UnitMoments (eulerPair r s i j) := by
  suffices aux : ∀ n i j : ℕ, i+j=n → UnitMoments (eulerPair r s i j) from
    aux _ i j rfl
  intro n
  induction n with
  | zero =>
    intro i j h
    have : i = 0 := by omega
    have : j = 0 := by omega
    subst i j
    rw [show eulerPair r s 0 0 = fun _ => 1 by funext q; simp [eulerPair, eulerPart]]
    exact UnitMoments.one
  | succ n ih =>
    intro i j h
    by_cases hl : r*j ≤ s*i
    · cases i with
      | zero =>
        have hj : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
        simp only [Nat.cast_zero, mul_zero] at hl
        exact (not_lt.mpr hl (mul_pos hr hj)).elim
      | succ i =>
        exact pair_step hr hs i j (by simpa using hl) (ih _ _ (by omega))
    · cases j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero] at hl
        exact (hl (by positivity)).elim
      | succ j =>
        rw [pair_flip]
        apply pair_step hs hr j i
        · simpa using (le_of_not_ge hl)
        · rw [pair_flip]
          exact ih _ _ (by omega)

#print axioms euler_pair_law
end
end RefinedBMVShift
