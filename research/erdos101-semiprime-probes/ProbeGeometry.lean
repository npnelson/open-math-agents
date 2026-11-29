import ParabolaExchange

namespace SemiprimeProbes

open FactorSwap

noncomputable abbrev T (k n : ℕ) := (ParabolaLines.fourLines n k).card
def W (k u v n : ℕ) := divisorEval k (fun a b => n-(a+b)) u v
def off (n a b : ℕ) := if a=b then 0 else n-(a+b)

theorem twice_count (k n : ℕ) : 2*T k n = divisorEval k (off n) 1 1 := by
  have f : T k n = divisorEval k (strictWeight n) 1 1 := by
    rw [T,ParabolaLines.exact_count,ParabolaLines.factors,Finset.sum_filter]
    simpa [divisorEval,strictWeight] using Nat.sum_divisorsAntidiagonal (n:=k) (strictWeight n)
  rw [two_mul,congrArg₂ (·+·) f (backward k n)]
  unfold divisorEval
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [strictWeight,off,one_mul]
  split_ifs <;> omega

theorem W_symm (k u v n : ℕ) : W k u v n = W k v u n := by
  let f := fun a b : ℕ => n-(u*a+v*b)
  simpa [W,divisorEval,f,Nat.add_comm] using
    (Nat.sum_divisorsAntidiagonal (n:=k) f).symm.trans (Nat.sum_divisorsAntidiagonal' (n:=k) f)

theorem separated {m k a : ℕ} (cop : m.Coprime k) (ha : a ∈ m.divisors)
    (ne : a ≠ m/a) (n : ℕ) : divisorEval k (off n) a (m/a) = W k a (m/a) n := by
  apply Finset.sum_congr rfl
  intro b hb
  have complement {x y : ℕ} (hy : y ∈ x.divisors) : x/y ∈ x.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hy).1,(Nat.mem_divisors.mp hy).2⟩
  have hn : a*b ≠ (m/a)*(k/b) := fun h =>
    ne (congrArg Prod.fst (cop.mul_injOn_divisors
      (show (a,b) ∈ m.divisors ×ˢ k.divisors from Finset.mem_product.mpr ⟨ha,hb⟩)
      (show (m/a,k/b) ∈ m.divisors ×ˢ k.divisors from
        Finset.mem_product.mpr ⟨complement ha,complement hb⟩) h))
  simp [off,hn]

private theorem interpolate {s : ℕ} (hs : 0<s) (n g : ℕ) :
    n-s*g = (s-n%s)*(n/s-g) + n%s*(n/s+1-g) := by
  have rem := Nat.mod_lt n hs
  have div := Nat.mod_add_div n s
  by_cases h : g≤n/s
  · rw [show n/s+1-g = (n/s-g)+1 by omega,Nat.mul_add,Nat.mul_one,←Nat.add_assoc,
      ←Nat.add_mul,Nat.sub_add_cancel rem.le,Nat.mul_sub]
    have := Nat.mul_le_mul_left s h
    omega
  · have h' := Nat.mul_le_mul_left s (show n/s+1≤g by omega)
    rw [Nat.mul_add,Nat.mul_one] at h'
    rw [Nat.sub_eq_zero_of_le (by omega : n/s≤g),Nat.sub_eq_zero_of_le (by omega : n/s+1≤g)]
    simp only [Nat.mul_zero,Nat.add_zero]
    omega

theorem center (k n s : ℕ) (hs : 0<s) :
    divisorEval k (off n) s s =
      (s-n%s)*(2*T k (n/s)) + n%s*(2*T k (n/s+1)) := by
  rw [twice_count,twice_count]
  simp only [divisorEval,Finset.mul_sum,←Finset.sum_add_distrib,one_mul]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases he : b=k/b
  · simp only [off,if_pos he,if_pos (congrArg (s*·) he),mul_zero,add_zero]
  · simp only [off,Nat.mul_right_inj hs.ne',he,if_false,←Nat.mul_add]
    exact interpolate hs n _

/-- Local inequalities at each unordered pair of multiplier divisors lift to actual line counts. -/
theorem lift {m h k : ℕ} (cmh : m.Coprime h) (cmk : m.Coprime k)
    (base : ∀ n, T k n ≤ T h n)
    (slices : ∀ a ∈ m.divisors, a ≠ m/a → ∀ n, W k a (m/a) n ≤ W h a (m/a) n)
    (n : ℕ) : T (m*k) n ≤ T (m*h) n := by
  suffices 2*T (m*k) n ≤ 2*T (m*h) n by omega
  rw [twice_count,twice_count,divisorEval_mul cmk,divisorEval_mul cmh]
  apply Finset.sum_le_sum
  intro a ha
  simp only [one_mul]
  by_cases he : a=m/a
  · rw [←he,center _ _ _ (Nat.pos_of_mem_divisors ha),center _ _ _ (Nat.pos_of_mem_divisors ha)]
    gcongr <;> apply base
  · rw [separated cmk ha he,separated cmh ha he]
    exact slices a ha he n

private theorem at_prime {p : ℕ} (hp : p.Prime) (f : Weight) (u v : ℕ) :
    divisorEval p f u v = f u (v*p) + f (u*p) v := by
  simp [divisorEval,hp.divisors,hp.ne_one.symm,Nat.div_self hp.pos]

theorem semiprime_slice {k p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (cop : (p*q).Coprime k) (size : n ≤ p*q) : T (p*q*k) n = W k p q n := by
  have hpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr ne
  have big : 1 < p*q := by nlinarith [hp.two_le,hq.two_le]
  have piece (a b : ℕ) (prod : a*b=p*q) (hne : a ≠ b) :
      divisorEval k (off n) a b = W k a b n := by
    have ha : a ∈ (p*q).divisors := Nat.mem_divisors.mpr ⟨⟨b,prod.symm⟩,by positivity⟩
    have eq : p*q/a=b := by rw [←prod,Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors ha)]
    simpa [eq] using separated cop ha (by simpa [eq] using hne) n
  have outer : W k 1 (p*q) n = 0 := by
    unfold W divisorEval
    apply Finset.sum_eq_zero
    intro a ha
    have hc := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp ha).2)
      (Nat.mem_divisors.mp ha).1) (Nat.pos_of_mem_divisors ha)
    have := Nat.le_mul_of_pos_right (p*q) hc
    dsimp
    omega
  have twice := twice_count (p*q*k) n
  rw [divisorEval_mul cop,divisorEval_mul hpq,at_prime hp,at_prime hq,at_prime hq] at twice
  simp only [one_mul] at twice
  rw [piece _ _ (one_mul _) big.ne,piece _ _ (Nat.mul_comm _ _) ne.symm,
      piece _ _ rfl ne,piece _ _ (mul_one _) big.ne',W_symm k q p,W_symm k (p*q) 1,outer] at twice
  omega

end SemiprimeProbes
