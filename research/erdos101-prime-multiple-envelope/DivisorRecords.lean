import PrimeEnvelope
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace PrimeEnvelope

private abbrev tau (h : ℕ) := h.divisors.card

private theorem prime_count {p : ℕ} (hp : p.Prime) (a : ℕ) : tau (p^a) = a+1 := by
  simp [tau,Nat.divisors_prime_pow hp]

private theorem raise_count {p n : ℕ} (hp : p.Prime) (hn : 0<n) (a r : ℕ)
    (ea : n.factorization p=a) (gain : 3*(a+1)≤7*r) :
    10*tau n ≤ 7*tau (p^r*n) := by
  let z := n / p^n.factorization p
  have fac : p^a*z=n := by simpa [z,←ea] using Nat.ordProj_mul_ordCompl_eq_self n p
  have cop : p.Coprime z := Nat.coprime_ordCompl hp hn.ne'
  have old : tau n = (a+1)*tau z := by
    rw [←fac]
    exact (cop.pow_left a).card_divisors_mul.trans (by rw [←prime_count hp a])
  have new : tau (p^r*n) = (r+a+1)*tau z := by
    rw [←fac,←mul_assoc,←pow_add]
    exact (cop.pow_left (r+a)).card_divisors_mul.trans (by rw [←prime_count hp (r+a)])
  rw [old,new,←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem budget_of_powers {n b K a c r s : ℕ}
    (h2 : 2^a≤b) (h3 : 3^c≤b) (enough2 : 2*(K+1+r)≤a) (enough3 : 2*s≤c)
    (form : n=2^r*3^s) : 2*K*n ≤ b := by
  have e2 : (2^(K+1+r))^2≤b := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega : (K+1+r)*2≤a)).trans h2
  have e3 : (3^s)^2≤b := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega : s*2≤c)).trans h3
  have square : (2^(K+1+r)*3^s)^2≤b^2 := by
    rw [mul_pow,pow_two b]
    exact Nat.mul_le_mul e2 e3
  have root : 2^(K+1+r)*3^s ≤ b := by nlinarith
  have kbound : 2*K≤2^(K+1) := by
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n:=K)
    omega
  rw [form,←mul_assoc]
  rw [pow_add (2:ℕ) (K+1) r] at root
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ kbound)).trans root

/-- For every prescribed compression factor, every sufficiently late LCM has a smaller
competitor beating its divisor count by at least a fixed positive proportion. -/
theorem smaller_with_more_divisors (K b : ℕ) (large : 3^(20*(K+2))≤b) :
    ∃ h : ℕ, 0<h ∧ K*h < L b ∧ 50*(L b).divisors.card ≤ 49*h.divisors.card := by
  let a := Nat.log 2 b
  let c := Nat.log 3 b
  have e2 : 20*(K+2)≤a := Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left (by decide : 2≤3) _).trans large)
  have e3 : 20*(K+2)≤c := Nat.le_log_of_pow_le (by decide) large
  have bbig : 12≤b := by
    have := (Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3≤20*(K+2))).trans large
    norm_num at this
    omega
  obtain ⟨q,hq,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (b/2) (by omega)
  have qbig : 4<q := by omega
  have qval : (L b).factorization q=1 := by
    rw [Nat.factorization_lcmUpto _ hq,Nat.log_eq_one_iff']
    exact ⟨by omega,by nlinarith [show b<2*q by omega]⟩
  let z := L b / q^(L b).factorization q
  have zpos : 0<z := Nat.ordCompl_pos q (Nat.lcmUpto_ne_zero _)
  have fac : q*z=L b := by
    have fac := Nat.ordProj_mul_ordCompl_eq_self (L b) q
    change q^(L b).factorization q*z=L b at fac
    simpa only [qval,pow_one] using fac
  have zval {t : ℕ} (ht : t.Prime) (ne : t≠q) : z.factorization t=t.log b := by
    have eq : (L b).factorization t=t.log b := Nat.factorization_lcmUpto b ht
    rw [←fac,Nat.factorization_mul hq.ne_zero zpos.ne',Finsupp.add_apply,hq.factorization] at eq
    simpa [Finsupp.single_eq_of_ne ne] using eq
  let r := a/2-(K+1)
  let s := c/2
  let x := 2^r*z
  have xpos : 0<x := Nat.mul_pos (by positivity) zpos
  have val3 : x.factorization 3=c := by
    dsimp [x]
    rw [Nat.factorization_mul (by positivity) zpos.ne',Finsupp.add_apply,
      Nat.prime_two.factorization_pow]
    simpa [Finsupp.single_eq_of_ne (by decide : (3:ℕ)≠2)] using zval Nat.prime_three (by omega)
  have first := raise_count Nat.prime_two zpos a r (zval Nat.prime_two (by omega))
    (by dsimp [r]; omega)
  have second := raise_count Nat.prime_three xpos c s val3 (by dsimp [s]; omega)
  have card : tau (L b) = 2*tau z := by
    rw [←fac]
    have cop : q.Coprime z := Nat.coprime_ordCompl hq (Nat.lcmUpto_ne_zero _)
    exact cop.card_divisors_mul.trans (by simp [hq.divisors,hq.ne_one.symm,tau])
  have bound := budget_of_powers (Nat.pow_log_le_self 2 (by omega : b≠0))
    (Nat.pow_log_le_self 3 (by omega : b≠0)) (K:=K) (r:=r) (s:=s)
    (by change 2*(K+1+(a/2-(K+1)))≤a; omega) (by change 2*(c/2)≤c; omega) rfl
  refine ⟨3^s*x,Nat.mul_pos (by positivity) xpos,?_,?_⟩
  · rw [mul_assoc 2 K] at bound
    have lt : K*(2^r*3^s)<q := by omega
    rw [←fac]
    calc
      K*(3^s*x) = (K*(2^r*3^s))*z := by dsimp [x]; ring
      _ < q*z := Nat.mul_lt_mul_of_pos_right lt zpos
  · change 50*tau (L b) ≤ 49*tau (3^s*x)
    change 10*tau z ≤ 7*tau x at first
    rw [card]
    omega

end PrimeEnvelope
