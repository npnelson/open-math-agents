import OneOmission

namespace PrimeEnvelope

private theorem odd_factor_two {z a : ℕ} (odd : Odd z) (dv : z∣2^a) : z=1 := by
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
  cases i with
  | zero => rfl
  | succ i =>
    rw [pow_succ] at odd
    obtain ⟨k,hk⟩ := odd
    omega

private theorem odd_power_expansion (q t : ℕ) (hq : 1≤q) :
    ∃ v, q^(2*t+1)=q+(q-1)*(q+1)*v := by
  induction t with
  | zero => exact ⟨0,by simp⟩
  | succ t ih =>
    obtain ⟨v,eq⟩ := ih
    refine ⟨v+q^(2*t+1),?_⟩
    rw [show 2*(t+1)+1=(2*t+1)+2 by omega,pow_add]
    have sq : (q-1)*(q+1)+1=q^2 := by
      have := Nat.sub_add_cancel hq
      nlinarith only [congrArg (·*(q+1)) this,this]
    calc
      q^(2*t+1)*q^2 = q^(2*t+1)+((q-1)*(q+1))*q^(2*t+1) := by rw [←sq]; ring
      _ = _ := by nth_rw 1 [eq]; ring

private theorem odd_gap {q k a : ℕ} (hq : q.Prime) (odd : Odd q) (hk : 2≤k) (ok : Odd k) :
    q^k+1 ≠ 2^a ∧ q^k ≠ 2^a+1 := by
  obtain ⟨t,rfl⟩ := ok
  obtain ⟨v,eq⟩ := odd_power_expansion q t hq.one_lt.le
  have q1 := Nat.sub_add_cancel hq.one_lt.le
  have lower : q<q^(2*t+1) := by
    simpa using (pow_lt_pow_right₀ hq.one_lt (show 1<2*t+1 by omega))
  have vp : 0<v := by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at eq; omega
  obtain ⟨u,odd⟩ := odd
  have first : Odd (1+(q-1)*v) := by
    refine ⟨u*v,?_⟩
    have : q-1=2*u := by omega
    rw [this]; ring
  have second : Odd (1+(q+1)*v) := by
    refine ⟨(u+1)*v,?_⟩
    rw [odd]; ring
  constructor
  · intro bad
    have fact : 2^a = (q+1)*(1+(q-1)*v) := by rw [←bad,eq]; ring
    have one := odd_factor_two first (fact ▸ dvd_mul_left _ _)
    have := Nat.mul_pos (by have := hq.two_le; omega : 0<q-1) vp
    omega
  · intro bad
    have fact : 2^a=(q-1)*(1+(q+1)*v) := by
      have sum : (q-1)*(1+(q+1)*v)+1=q^(2*t+1) := by rw [eq]; nlinarith only [q1]
      omega
    have one := odd_factor_two second (fact ▸ dvd_mul_left _ _)
    have := Nat.mul_pos (by omega : 0<q+1) vp
    omega

private theorem square_gap {u a : ℕ} (odd : Odd u) (big : 1<u) (ea : 2≤a) :
    u^2+1≠2^a ∧ (u^2=2^a+1 → 2^a=8) := by
  obtain ⟨w,rfl⟩ := odd
  constructor
  · intro bad
    have dv : 4∣2^a := (pow_dvd_pow 2 ea : 2^2∣2^a)
    rw [←bad] at dv
    obtain ⟨v,ev⟩ := dv
    ring_nf at ev
    omega
  · intro eq
    have prod : 2^a = 4*w*(w+1) := by nlinarith only [eq]
    have wdv : w∣2^a := by rw [prod]; exact dvd_mul_of_dvd_left (dvd_mul_left w 4) _
    have sdv : w+1∣2^a := by rw [prod]; exact dvd_mul_left _ _
    by_cases ow : Odd w
    · have one := odd_factor_two ow wdv
      simp [one] at prod
      exact prod
    · have os : Odd (w+1) := Nat.odd_iff.mpr (by rw [Nat.odd_iff] at ow; omega)
      have := odd_factor_two os sdv
      omega

/-- Consecutive prime powers with neither index prime must be 8 and 9. -/
theorem consecutive_powers {m : ℕ} (left : IsPrimePow m) (right : IsPrimePow (m+1))
    (nl : ¬m.Prime) (nr : ¬(m+1).Prime) : m=8 := by
  obtain ⟨q,i,hq,hi,hqi⟩ := (isPrimePow_nat_iff _).mp left
  obtain ⟨r,j,hr,hj,hrj⟩ := (isPrimePow_nat_iff _).mp right
  have ile : 2 ≤ i := by
    by_contra! lt
    have one : i=1 := by omega
    rw [one,pow_one] at hqi
    exact nl (hqi ▸ hq)
  have jle : 2≤j := by
    by_contra! lt
    have one : j=1 := by omega
    rw [one,pow_one] at hrj
    exact nr (hrj ▸ hr)
  by_cases even : 2∣m
  · have b : q=2 := ((Nat.dvd_prime hq).mp (Nat.prime_two.dvd_of_dvd_pow (hqi ▸ even))).resolve_left (by decide) |>.symm
    subst q
    have orr : Odd r := hr.odd_of_ne_two (by
      rintro rfl
      have d := dvd_pow_self 2 hj.ne'
      rw [hrj] at d
      omega)
    by_cases oj : Odd j
    · exact False.elim ((odd_gap hr orr jle oj).2 (hrj.trans (congrArg (·+1) hqi.symm)))
    have ej : Even j := Nat.even_iff.mpr (by rw [Nat.odd_iff] at oj; omega)
    obtain ⟨v,ev⟩ := ej
    have sq : (r^v)^2=2^i+1 := by rw [←pow_mul,show v*2=j by omega,hrj,hqi]
    have u : 1<r^v := one_lt_pow₀ hr.one_lt (by omega)
    exact hqi ▸ (square_gap orr.pow u ile).2 sq
  · have rightEven : 2∣m+1 := by omega
    have b : r=2 := ((Nat.dvd_prime hr).mp (Nat.prime_two.dvd_of_dvd_pow (hrj ▸ rightEven))).resolve_left (by decide) |>.symm
    subst r
    have oq : Odd q := hq.odd_of_ne_two (by
      rintro rfl
      exact even (hqi ▸ dvd_pow_self 2 hi.ne'))
    by_cases oi : Odd i
    · exact False.elim ((odd_gap hq oq ile oi).1 ((congrArg (·+1) hqi).trans hrj.symm))
    have ei : Even i := Nat.even_iff.mpr (by rw [Nat.odd_iff] at oi; omega)
    obtain ⟨v,ev⟩ := ei
    have sq : (q^v)^2+1=2^j := by rw [←pow_mul,show v*2=i by omega,hqi,hrj]
    exact False.elim ((square_gap oq.pow (one_lt_pow₀ hq.one_lt (by omega)) jle).1 sq)

end PrimeEnvelope
