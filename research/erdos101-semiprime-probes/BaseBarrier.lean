import ProbeGeometry

namespace SemiprimeProbes

open FactorSwap

private theorem ds36 : Nat.divisors 36 = {1,2,3,4,6,9,12,18,36} := by decide
private theorem ds40 : Nat.divisors 40 = {1,2,4,5,8,10,20,40} := by decide

-- The symmetric pair of extreme divisors can be matched immediately.
set_option maxHeartbeats 2200000 in
theorem directions36 (u v n : ℕ) : W 40 u v n ≤ W 36 u v n := by
  suffices half : ∀ x y : ℕ, x≤y → W 40 x y n ≤ W 36 x y n by
    rcases le_total u v with h|h
    · exact half u v h
    · rw [W_symm 40,W_symm 36]
      exact half v u h
  intro x y h
  unfold W divisorEval
  norm_num [ds36,ds40,Finset.sum_insert]
  have term (a b : ℕ) (h : a≤b) := Nat.sub_le_sub_left h n
  have t1 := term (x+36*y) (x+40*y) (by omega)
  have t2 := term (36*x+y) (40*x+y) (by omega)
  have t3 := term (2*x+18*y) (2*x+20*y) (by omega)
  have t4 := term (18*x+2*y) (20*x+2*y) (by omega)
  have mid : (n-(4*x+10*y))+(n-(5*x+8*y))+(n-(8*x+5*y))+(n-(10*x+4*y)) ≤
      (n-(3*x+12*y))+(n-(4*x+9*y))+(n-(6*x+6*y))+(n-(9*x+4*y))+(n-(12*x+3*y)) := by
    omega
  omega

theorem base_fails36 : T 36 15 = 2 ∧ T 40 15 = 3 := by
  unfold T
  rw [backward,backward]
  norm_num [divisorEval,ds36,ds40,strictWeight,Finset.sum_insert]

/-- Even every nonsquare multiplier can miss the base comparison. -/
theorem nonsquare36 (m n : ℕ) (ns : ∀ a : ℕ, a*a ≠ m)
    (c36 : m.Coprime 36) (c40 : m.Coprime 40) : T (m*40) n ≤ T (m*36) n := by
  suffices 2*T (m*40) n ≤ 2*T (m*36) n by omega
  rw [twice_count,twice_count,divisorEval_mul c40,divisorEval_mul c36]
  apply Finset.sum_le_sum
  intro a ha
  have ne : a ≠ m/a := by
    intro he
    have eq := Nat.div_mul_cancel (Nat.mem_divisors.mp ha).1
    rw [←he] at eq
    exact ns a eq
  simp only [one_mul]
  rw [separated c40 ha ne,separated c36 ha ne]
  exact directions36 _ _ _

end SemiprimeProbes
