import Transitions
import DivisorRecords

namespace PrimeEnvelope

theorem change_iff_prime_power {b : ℕ} (hb : 0<b) :
    L b ≠ L (b+1) ↔ IsPrimePow (b+1) := by
  constructor
  · contrapose!
    intro no
    apply Nat.eq_of_factorization_eq (Nat.lcmUpto_ne_zero _) (Nat.lcmUpto_ne_zero _)
    intro q
    by_cases hq : q.Prime
    · rw [Nat.factorization_lcmUpto _ hq,Nat.factorization_lcmUpto _ hq,
        Nat.log_eq_log_succ_iff hq.one_lt hb.ne']
      intro he
      have nz : q.log (b+1) ≠ 0 := by intro hz; rw [hz,pow_zero] at he; omega
      exact no ((isPrimePow_nat_iff _).mpr ⟨q,_,hq,Nat.pos_of_ne_zero nz,he⟩)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  · intro yes eq
    obtain ⟨q,e,hq,_,poweq⟩ := (isPrimePow_nat_iff _).mp yes
    have same := congrArg (fun z : ℕ => z.factorization q) eq
    change (L b).factorization q = (L (b+1)).factorization q at same
    rw [Nat.factorization_lcmUpto _ hq,Nat.factorization_lcmUpto _ hq,
      Nat.log_eq_log_succ_iff hq.one_lt hb.ne'] at same
    exact same (by rw [←poweq,Nat.log_pow hq.one_lt])

def Locked (p b : ℕ) := ∀ h, Wins p (p*(b+1)) h ↔ h=L b

theorem lcm_step_le (b : ℕ) : L (b+1) ≤ (b+1)*L b := by
  apply Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.lcmUpto_pos _))
  exact lcm_succ_dvd.mpr ⟨dvd_mul_left _ _,dvd_mul_right _ _⟩

private theorem cost_le (h b : ℕ) : cost h b ≤ b*h := calc
  _ ≤ ∑ _ ∈ Finset.Icc 1 b, h := Finset.sum_le_sum (fun _ _ => Nat.div_le_self _ _)
  _ = _ := by simp [Nat.card_Icc]

theorem locked_of_large {p b : ℕ} (hp : p.Prime) (hb : 0<b) (large : (b+1)*L b<p) :
    Locked p b := endpoint hp hb ((lcm_step_le _).trans_lt large)
      ((cost_le _ _).trans_lt ((Nat.mul_le_mul_right _ (Nat.le_succ b)).trans_lt large))

theorem strict_of_locked {p b h : ℕ} (lock : Locked p b) (hh : 0<h) (ne : h≠L b) :
    T p h (p*(b+1)) < T p (L b) (p*(b+1)) := by
  have best := (lock (L b)).mpr rfl
  by_contra! le
  exact ne ((lock h).mp ⟨hh,fun k hk => (best.2 k hk).trans le⟩)

/-- One prime and one height simultaneously defeat every smaller replacement.
There is also a cofactor smaller by any prescribed factor with strictly more divisors. -/
theorem no_smaller_replacement (K b : ℕ) (bound : 3^(20*(K+2))≤b) (B : ℕ) :
    ∃ r p : ℕ, 0<r ∧ K*r<L b ∧ 50*(L b).divisors.card ≤ 49*r.divisors.card ∧
      p.Prime ∧ B<p ∧ ∀ h, 0<h → h<L b →
      p.Coprime h ∧ p.Coprime (L b) ∧ T p h (p*(b+1)) < T p (L b) (p*(b+1)) := by
  obtain ⟨r,hr,lr,tr⟩ := smaller_with_more_divisors K b bound
  obtain ⟨p,large,hp⟩ := Nat.exists_infinite_primes ((b+1)*L b+B+1)
  have hb : 0<b := lt_of_lt_of_le (by positivity) bound
  have lk := locked_of_large hp hb (by omega)
  have lp : L b < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0<b+1))
    (by omega : (b+1)*L b<p)
  refine ⟨r,p,hr,lr,tr,hp,by omega,?_⟩
  intro h hh small
  have cop {t : ℕ} (ht : 0<t) (lt : t<p) : p.Coprime t :=
    hp.coprime_iff_not_dvd.mpr (fun dv => lt.not_ge (Nat.le_of_dvd ht dv))
  exact ⟨cop hh (small.trans lp),cop (Nat.lcmUpto_pos _) lp,strict_of_locked lk hh small.ne⟩

end PrimeEnvelope
