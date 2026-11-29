import ProbeGeometry

namespace SemiprimeProbes

open FactorSwap

private theorem divisors20 : Nat.divisors 20 = {1,2,4,5,10,20} := by decide
private theorem divisors21 : Nat.divisors 21 = {1,3,7,21} := by decide

theorem base20 (n : ℕ) : T 21 n ≤ T 20 n := by
  unfold T
  rw [backward,backward]
  norm_num [divisorEval,divisors20,divisors21,strictWeight,Finset.sum_insert]
  omega

theorem far20 (u v n : ℕ) (far : 3*u ≤ v) : W 21 u v n ≤ W 20 u v n := by
  unfold W divisorEval
  norm_num [divisors20,divisors21,Finset.sum_insert]
  have term (a b : ℕ) (h : a≤b) := Nat.sub_le_sub_left h n
  have h1 := term (u*20+v) (u*21+v) (by omega)
  have h2 := term (u*10+v*2) (u*7+v*3) (by omega)
  have h3 := term (u*5+v*4) (u*3+v*7) (by omega)
  have h4 := term (u*4+v*5) (u+v*21) (by omega)
  omega

theorem near20 {u v : ℕ} (ord : u≤v) (near : v≤2*u) (n : ℕ) : W 21 u v n ≤ W 20 u v n := by
  unfold W divisorEval
  norm_num [divisors20,divisors21,Finset.sum_insert]
  have term (a b : ℕ) (h : a≤b) := Nat.sub_le_sub_left h n
  have h1 := term (u+v*20) (u+v*21) (by omega)
  have h2 := term (u*20+v) (u*21+v) (by omega)
  have h3 := term (u*4+v*5) (u*3+v*7) (by omega)
  have h4 := term (u*5+v*4) (u*7+v*3) (by omega)
  omega

private theorem pow_gap {p i j : ℕ} (hp : 3≤p) (hij : i<j) : 3*p^i ≤ p^j := by
  calc
    3*p^i ≤ p*p^i := Nat.mul_le_mul_right _ hp
    _ = p^(i+1) := (pow_succ' p i).symm
    _ ≤ p^j := Nat.pow_le_pow_right (by omega) hij

/-- Every individual prime power coprime to both shifts preserves this comparison. -/
theorem prime_power20 {p : ℕ} (hp : p.Prime) (cop : p.Coprime 420) (e n : ℕ) :
    T (p^e*21) n ≤ T (p^e*20) n := by
  have h3 : 3≤p := by
    have hp2 := hp.two_le
    by_contra! hh
    obtain rfl : p=2 := by omega
    revert cop
    decide
  apply lift ((cop.coprime_dvd_right (by decide : 20∣420)).pow_left e)
    ((cop.coprime_dvd_right (by decide : 21∣420)).pow_left e) base20 _ n
  intro a ha he size
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp ha).1
  rw [Nat.pow_div hi hp.pos] at he ⊢
  rcases lt_trichotomy i (e-i) with h|h|h
  · exact far20 _ _ _ (pow_gap h3 h)
  · exact False.elim (he (congrArg (p^·) h))
  · rw [W_symm 21,W_symm 20]
    exact far20 _ _ _ (pow_gap h3 h)

theorem wedge20 {p q : ℕ} (hp : 2*p<q) (hq : q<3*p) :
    W 20 p q (7*p+3*q+1)=0 ∧ W 21 p q (7*p+3*q+1)=1 := by
  unfold W divisorEval
  norm_num [divisors20,divisors21,Finset.sum_insert]
  omega

theorem direction20_iff {u v : ℕ} (ord : u≤v) :
    (∃ n, W 20 u v n < W 21 u v n) ↔ 2*u<v ∧ v<3*u := by
  constructor
  · rintro ⟨n,h⟩
    constructor
    · by_contra! outside
      exact h.not_ge (near20 ord outside n)
    · by_contra! outside
      exact h.not_ge (far20 u v n outside)
  · rintro ⟨lo,hi⟩
    obtain ⟨a,b⟩ := wedge20 lo hi
    exact ⟨7*u+3*v+1,by omega⟩

/-- 253 is the first coprime multiplier with any reversal, over every integer sample size. -/
theorem below253 {m : ℕ} (small : m<253) (cop : m.Coprime 420) (n : ℕ) :
    T (m*21) n ≤ T (m*20) n := by
  have pair (a b : ℕ) (prod : a*b=m) (ord : a≤b) (z : ℕ) : W 21 a b z ≤ W 20 a b z := by
    by_contra! bad
    obtain ⟨lo,hi⟩ := (direction20_iff ord).mp ⟨z,bad⟩
    have ca := cop.coprime_dvd_left (show a∣m from ⟨b,prod.symm⟩)
    have ha : 11≤a := by
      by_contra! h
      interval_cases a <;> first | omega | contradiction
    have hb : 23≤b := by omega
    have := Nat.mul_le_mul ha hb
    omega
  apply lift (cop.coprime_dvd_right (by decide : 20∣420))
    (cop.coprime_dvd_right (by decide : 21∣420)) base20 _ n
  intro a ha _ z
  have prod := Nat.div_mul_cancel (Nat.mem_divisors.mp ha).1
  rcases le_total a (m/a) with h|h
  · exact pair _ _ (by rwa [Nat.mul_comm]) h z
  · rw [W_symm 21,W_symm 20]
    exact pair _ _ prod h z

theorem witness253 : T (253*20) 147 = 0 ∧ T (253*21) 147 = 1 := by
  have sl (k : ℕ) (cop : Nat.Coprime (11*23) k) :
      T (253*k) 147 = W k 11 23 147 :=
    semiprime_slice (p:=11) (q:=23) (n:=147) (k:=k) (by decide) (by decide) (by decide) cop (by decide)
  rw [sl 20 (by decide),sl 21 (by decide)]
  exact wedge20 (p:=11) (q:=23) (by decide) (by decide)

end SemiprimeProbes
