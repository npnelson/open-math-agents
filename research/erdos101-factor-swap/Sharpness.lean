import ParabolaExchange

namespace FactorSwap

private theorem eval_prime {p : ℕ} (hp : p.Prime) (f : Weight) (u v : ℕ) :
    divisorEval p f u v = f u (v*p) + f (u*p) v := by
  simp [divisorEval,hp.divisors,hp.ne_one.symm,Nat.div_self hp.pos]

/-- A large prime separates the small divisor from the factor carrying the prime. -/
theorem prime_lift {k p : ℕ} (hk : 0<k) (hp : p.Prime) (hk' : k<p) (n : ℕ) :
    (ParabolaLines.fourLines n (p*k)).card =
      ∑ a ∈ k.divisors, (n-(p*a+k/a)) := by
  have cop : k.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt hk') (Nat.le_of_dvd hk h))).symm
  rw [backward,Nat.mul_comm p k,divisorEval_mul cop]
  unfold divisorEval
  apply Finset.sum_congr rfl
  intro a ha
  change divisorEval p (fun a b => strictWeight n b a) (1*a) (1*(k/a)) = _
  rw [eval_prime hp]
  have ha0 := Nat.pos_of_mem_divisors ha
  have hal := Nat.le_of_dvd hk (Nat.mem_divisors.mp ha).1
  have co0 := Nat.div_pos hal ha0
  have col := Nat.div_le_self k a
  have small : a < k/a*p := lt_of_lt_of_le (lt_of_le_of_lt hal hk')
    (Nat.le_mul_of_pos_left p co0)
  have large : k/a < a*p := lt_of_le_of_lt col (lt_of_lt_of_le hk' (Nat.le_mul_of_pos_left p ha0))
  have small' : ¬p*(k/a)<a := by simpa only [Nat.mul_comm p] using small.not_gt
  have large' : k/a<p*a := by simpa only [Nat.mul_comm p] using large
  simp [strictWeight,small',large',Nat.add_comm,Nat.mul_comm]

def shadow (k b : ℕ) := ∑ a ∈ k.divisors, (b-a)
def loss (k : ℕ) := ∑ a ∈ k.divisors, k/a

theorem prime_lift_bounds {k p : ℕ} (hk : 0<k) (hp : p.Prime) (hk' : k<p) (b : ℕ) :
    let t := (ParabolaLines.fourLines (p*b) (p*k)).card
    t ≤ p*shadow k b ∧ p*shadow k b ≤ t + loss k := by
  dsimp only
  rw [prime_lift hk hp hk',shadow,Finset.mul_sum,loss,←Finset.sum_add_distrib]
  have sandwich (s t z : ℕ) : s-(t+z)≤s-t ∧ s-t≤s-(t+z)+z := by omega
  constructor <;> apply Finset.sum_le_sum <;> intro a ha <;> rw [Nat.mul_sub]
  · exact (sandwich _ _ _).1
  · exact (sandwich _ _ _).2

/-- A finite difference of small divisors yields an infinite family of reversals. -/
theorem shadow_reversal {k h b p : ℕ} (hk : 0<k) (hh : 0<h) (hp : p.Prime)
    (hkp : k<p) (hhp : h<p) (hloss : loss k<p) (different : shadow h b < shadow k b) :
    (ParabolaLines.fourLines (p*b) (p*h)).card <
      (ParabolaLines.fourLines (p*b) (p*k)).card := by
  have le1 := (prime_lift_bounds hh hp hhp b).1
  have le2 := (prime_lift_bounds hk hp hkp b).2
  have gap := Nat.mul_le_mul_left p (show shadow h b+1≤shadow k b by omega)
  rw [Nat.mul_add,Nat.mul_one] at gap
  omega

private theorem shadow_range {k : ℕ} (hk : 0<k) (b : ℕ) :
    shadow k b = ∑ a ∈ Finset.range b, if a∣k then b-a else 0 := by
  have cut : k.divisors.filter (·<b) = (Finset.range b).filter (·∣k) := by
    ext a
    simp [Nat.mem_divisors,hk.ne',and_comm]
  rw [←Finset.sum_filter,←cut,Finset.sum_filter,shadow]
  apply Finset.sum_congr rfl
  intro a ha
  split_ifs <;> omega

private theorem absent_power {p q e : ℕ} (hp : p.Prime) (hc : p.Coprime q) :
    ¬p^(e+1) ∣ p^e*q := by
  intro h
  have bad := (hc.pow_left (e+1)).dvd_of_dvd_mul_right h
  have le := Nat.le_of_dvd (pow_pos hp.pos e) bad
  rw [pow_succ] at le
  have exp := pow_pos hp.pos e
  nlinarith [hp.two_le]

theorem deficient_shadow (a b : ℕ) (defect : a≤2 ∨ b≤1) :
    shadow (11*(2^a*3^b)) 11 < shadow (12*(2^a*3^b)) 11 := by
  let c := 2^a*3^b
  have cp : 0<c := by dsimp [c]; positivity
  change shadow (11*c) 11 < shadow (12*c) 11
  rw [shadow_range (by positivity), shadow_range (k:=12*c) (by positivity)]
  have subset (d : ℕ) (hd : d<11) (div : d∣11*c) : d∣12*c := by
    have cop : Nat.Coprime d 11 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr
      (fun h => (not_le_of_gt hd) (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos div (by positivity)) h)) |>.symm
    exact dvd_mul_of_dvd_right (cop.dvd_of_dvd_mul_left div) 12
  apply Finset.sum_lt_sum
  · intro d hd
    have hd' := Finset.mem_range.mp hd
    split_ifs <;> first | omega | exact False.elim (by aesop)
  obtain ⟨d,hd,hk,hr⟩ : ∃ d : ℕ, d<11 ∧ d∣12*c ∧ ¬d∣11*c := by
    rcases defect with ha|hb
    · refine ⟨2^(a+1),?_,?_,?_⟩
      · interval_cases a <;> decide
      · refine ⟨6*3^b,?_⟩
        dsimp [c]
        rw [pow_succ]
        ring
      · simpa [c,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
          (absent_power (e:=a) (by decide : Nat.Prime 2)
            (((by decide : Nat.Coprime 2 3).pow_right b).mul_right (by decide : Nat.Coprime 2 11)))
    · refine ⟨3^(b+1),?_,?_,?_⟩
      · interval_cases b <;> decide
      · refine ⟨4*2^a,?_⟩
        dsimp [c]
        rw [pow_succ]
        ring
      · simpa [c,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
          (absent_power (e:=b) (by decide : Nat.Prime 3)
            (((by decide : Nat.Coprime 3 2).pow_right a).mul_right (by decide : Nat.Coprime 3 11)))
  exact ⟨d,Finset.mem_range.mpr hd,by simp [hk,hr]; omega⟩

theorem deficient_reversal (a b p : ℕ) (defect : a≤2 ∨ b≤1) (hp : p.Prime)
    (h1 : 12*(2^a*3^b)<p) (h2 : loss (12*(2^a*3^b))<p) :
    (ParabolaLines.fourLines (p*11) (p*(11*(2^a*3^b)))).card <
      (ParabolaLines.fourLines (p*11) (p*(12*(2^a*3^b)))).card := by
  apply shadow_reversal (by positivity) (by positivity) hp h1 _ h2 (deficient_shadow a b defect)
  omega

/-- Exact classification of the exchange under every coprime multiplier, in geometric counts. -/
theorem exchange_iff (a b : ℕ) :
    (∀ m n : ℕ, m.Coprime 66 →
      (ParabolaLines.fourLines n (m*(12*(2^a*3^b)))).card ≤
      (ParabolaLines.fourLines n (m*(11*(2^a*3^b)))).card) ↔ 3≤a ∧ 2≤b := by
  constructor
  · intro all
    by_contra bad
    have defect : a≤2 ∨ b≤1 := by omega
    let k := 12*(2^a*3^b)
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (k+loss k+67)
    have cp : p.Coprime 66 := prime.coprime_iff_not_dvd.mpr
      (fun dv => (by omega : ¬p≤66) (Nat.le_of_dvd (by decide) dv))
    have rev := deficient_reversal a b p defect prime (by change k<p; omega)
      (by change loss k<p; omega)
    exact (not_le_of_gt rev) (all p (p*11) cp)
  · rintro ⟨ha,hb⟩ m n hm
    have k : 12*(2^a*3^b)=2^(a-3+5)*3^(b-2+3) := by
      rw [show a-3+5=a+2 by omega,show b-2+3=b+1 by omega,pow_add,pow_succ]
      ring
    have r : 11*(2^a*3^b)=2^(a-3+3)*3^(b-2+2)*11 := by
      rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb,Nat.mul_comm 11]
    rw [k,r]
    exact geometric_exchange (a-3) (b-2) m n hm

end FactorSwap
