import Deletion

namespace PrimeEnvelope
open Finset

private theorem supported {p h n d : ℕ} (pos : 0<term p h n d) : d∣h := by
  by_contra no
  simp [term,no] at pos

/-- A later prime Q can be exchanged for the missing prime power e.
Such an omission cannot win when both Q and e lie in the top half of the band. -/
theorem later_prime_beats {p B n h e q Q : ℕ} (hp : p.Prime) (short : B<p) (cap : n≤p*(B+1))
    (hh : 0<h) (prod : L B=h*q) (absent : ¬e∣h) (qpos : 0<q) (qe : q≤e)
    (eQ : e<Q) (half : B<2*Q) (hQ : Q.Prime) (top : Q≤B)
    (rest : ∀ d ∈ Icc 1 B, d≠e → 0<term p h n d) :
    T p h n < T p (L B/Q) n := by
  let g := L B/Q
  have memQ : Q∈Icc 1 B := mem_Icc.mpr ⟨hQ.pos,top⟩
  have memE : e∈Icc 1 B := mem_Icc.mpr ⟨by omega,by omega⟩
  have Qh : Q∣h := supported (rest Q memQ eQ.ne')
  obtain ⟨u,hu⟩ := Qh
  have Qh : Q∣h := ⟨u,hu⟩
  have up : 0<u := by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at hu; omega
  have geq : g=u*q := by
    dsimp [g]
    rw [prod,hu,Nat.mul_assoc,Nat.mul_div_cancel_left _ hQ.pos]
  have small : g<h := by rw [geq,hu,Nat.mul_comm Q]; exact Nat.mul_lt_mul_of_pos_left (by omega) up
  have divg : g∣L B := Nat.div_dvd_of_dvd (member_dvd memQ)
  have divh : h∣L B := ⟨q,prod⟩
  have preserve (d : ℕ) (hd : d∈Icc 1 B) (ne : d≠Q) : d∣g := by
    have cop : d.Coprime Q := (hQ.coprime_iff_not_dvd.mpr (by
      rintro ⟨j,eq⟩
      have two : 2≤j := by
        by_contra! bad
        interval_cases j <;> simp_all [Finset.mem_Icc]
      have twice := Nat.mul_le_mul_left Q two
      have := (mem_Icc.mp hd).2
      omega)).symm
    apply cop.dvd_of_dvd_mul_right
    change d ∣ (L B/Q)*Q
    rw [Nat.div_mul_cancel (member_dvd memQ)]
    exact member_dvd hd
  rw [exact_at hp hh (cop_of_div hp short divh) cap,
      exact_at hp (show 0<g by rw [geq]; exact Nat.mul_pos up qpos) (cop_of_div hp short divg) cap]
  unfold window
  let swap := Equiv.swap e Q
  have perm : (∑ d ∈ Icc 1 B, term p g n (swap d)) = ∑ d ∈ Icc 1 B, term p g n d := by
    apply sum_equiv swap _ (by intros; rfl)
    intro d
    by_cases de : d=e
    · subst d; simp [swap,memE,memQ]
    by_cases dq : d=Q
    · subst d; simp [swap,memE,memQ]
    · simp [swap,Equiv.swap_apply_of_ne_of_ne de dq]
  rw [←perm]
  have strictQ : term p h n Q < term p g n (swap Q) := by
    have active := rest Q memQ eQ.ne'
    have oldDiv : h/Q=u := by rw [hu,Nat.mul_div_cancel_left _ hQ.pos]
    have newDiv : g/e≤u := Nat.div_le_of_le_mul (by rw [geq,Nat.mul_comm e]; exact Nat.mul_le_mul_left _ qe)
    simp only [swap,Equiv.swap_apply_right,term,if_pos (preserve e memE eQ.ne),if_pos Qh,oldDiv] at active ⊢
    have gap := Nat.mul_lt_mul_of_pos_left eQ hp.pos
    omega
  apply sum_lt_sum _ ⟨Q,memQ,strictQ⟩
  intro d hd
  by_cases de : d=e
  · subst d; simp [term,absent]
  by_cases dq : d=Q
  · subst d; exact strictQ.le
  · have dv := supported (rest d hd de)
    simp only [swap,Equiv.swap_apply_of_ne_of_ne de dq,term,if_pos dv,if_pos (preserve d hd dq)]
    exact Nat.sub_le_sub_left (Nat.add_le_add_left (Nat.div_le_div_right small.le) _) _

private theorem gain_with_cost {p b n D h K e : ℕ} (eMem : e∈Icc 1 b) (absent : ¬e∣h)
    (fitsOne : 0<term p h (n+D) 1) (twice : 2*K≤h)
    (keep : ∀ d∈Icc 1 b, d∣h → d∣K) :
    window p h (n+D) b + K + D ≤ window p K n b + b*D := by
  have one : 1∈Icc 1 b := mem_Icc.mpr ⟨le_rfl,by have := mem_Icc.mp eMem; omega⟩
  have ne : e≠1 := fun eq => absent (eq ▸ one_dvd _)
  have charge : (∑ d ∈ Icc 1 b, ((if d=1 then K else 0)+(if d=e then D else 0))) = K+D := by
    rw [sum_add_distrib]; simp [one,eMem]
  have count : (∑ _ ∈ Icc 1 b,D)=b*D := by simp [Nat.card_Icc]
  rw [Nat.add_assoc,←charge,←count,window,window,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro d hd
  by_cases eq : d=e
  · subst d; simp [ne,term,absent]
  by_cases d1 : d=1
  · subst d
    simp only [term,one_dvd,if_true,Nat.mul_one,Nat.div_one,if_neg eq,add_zero] at fitsOne ⊢
    omega
  · simp only [if_neg eq,if_neg d1,add_zero,term]
    by_cases div : d∣h
    · simp only [if_pos div,if_pos (keep d hd div)]
      have less : K/d≤h/d := Nat.div_le_div_right (by omega)
      omega
    · simp [div]

/-- When the new index already divides the incumbent, a cofactor missing an older
divisor cannot gain enough over two bands to pass that incumbent. -/
theorem covered_index_beats {p b s h e : ℕ} (hp : p.Prime) (short : b+2<p) (hb : 0<b)
    (hs : s≤p) (lock : Locked p b) (bound : L b≤p*b) (covered : b+2∣L b)
    (miss : ¬b+1∣L b) (hh : 0<h) (div : h∣L (b+2)) (eMem : e∈Icc 1 b) (absent : ¬e∣h)
    (rest : ∀ d ∈ Icc 1 (b+2), d≠e → 0<term p h (p*(b+2)+s) d) :
    T p h (p*(b+2)+s)<T p (L b) (p*(b+2)+s) := by
  let K := h.gcd (L b)
  let n := p*(b+1)
  let D := p+s
  have N : p*(b+2)+s=n+D := by dsimp [n,D]; ring
  have em := mem_Icc.mp eMem
  have ka : K∣L b := Nat.gcd_dvd_right _ _
  have kh : K∣h := Nat.gcd_dvd_left _ _
  have kp : 0<K := Nat.gcd_pos_of_pos_left _ hh
  have ne : K≠L b := fun eq => absent ((member_dvd eMem).trans (eq ▸ kh))
  have keep (d : ℕ) (hd : d∈Icc 1 b) (dv : d∣h) : d∣K := Nat.dvd_gcd dv (member_dvd hd)
  have reach : L b≤e*K := Nat.le_of_dvd (Nat.mul_pos em.1 kp) (lcm_dvd.mpr fun d hd => by
    by_cases de : d=e
    · subst d; exact dvd_mul_right _ _
    · exact (keep d hd (supported (rest d (by simp at hd ⊢; omega) de))).trans (dvd_mul_left K e))
  have surcharge : L b/(b+2)≤K := Nat.div_le_of_le_mul (reach.trans (Nat.mul_le_mul_right _ (by omega)))
  have different : K≠h := fun eq => miss ((supported
    (rest (b+1) (by simp) (by omega))).trans (eq ▸ ka))
  obtain ⟨a,ha⟩ := kh
  have two : 2≤a := by by_contra! small; interval_cases a <;> simp_all
  have twice : 2*K≤h := by rw [ha,Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ two
  have act := rest 1 (by simp) (fun eq => absent (eq ▸ one_dvd _))
  rw [N] at act
  have upper := gain_with_cost eMem absent act twice keep
  have adiv : L b∣L (b+2) := lcm_dvd.mpr (fun d hd => member_dvd (by simp at hd ⊢; omega))
  have ca := cop_of_div hp short adiv
  have ck := cop_of_div hp short (ka.trans adiv)
  have earlier := strict_of_locked lock kp ne
  rw [exact_at hp kp ck (le_refl _),exact_at hp (Nat.lcmUpto_pos b) ca (le_refl _)] at earlier
  change window p K n b < window p (L b) n b at earlier
  have lower : window p (L b) n b+b*D≤window p (L b) (n+D) b := by
    rw [window,window]
    have count : (∑ _ ∈ Icc 1 b,D)=b*D := by simp [Nat.card_Icc]
    rw [←count,←sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have := fits bound hd
    simp only [term,if_pos (member_dvd hd)]
    change p*d+L b/d≤n at this
    omega
  have cap : p*(b+2)+s≤p*(b+2+1) := by rw [Nat.mul_succ p (b+2)]; omega
  rw [exact_at hp hh (cop_of_div hp short div) cap,exact_at hp (Nat.lcmUpto_pos b) ca cap,
      window_succ p h,window_succ p h,window_succ p (L b),window_succ p (L b)]
  have newB : term p (L b) (p*(b+2)+s) (b+2)=s-L b/(b+2) := by
    simp [term,covered,Nat.add_sub_add_left]
  have upperB : term p h (p*(b+2)+s) (b+2)≤s := by
    simp only [term,Nat.add_sub_add_left]; split_ifs
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _
  have upperM : term p h (p*(b+2)+s) (b+1)≤D := by
    rw [N]; dsimp [n]; simp only [term,Nat.add_sub_add_left]; split_ifs
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _
  change window p h (p*(b+2)+s) b + term p h (p*(b+2)+s) (b+1) + term p h (p*(b+2)+s) (b+2) <
    window p (L b) (p*(b+2)+s) b + term p (L b) (p*(b+2)+s) (b+1) + term p (L b) (p*(b+2)+s) (b+2)
  rw [newB]
  rw [←N] at upper lower
  have recovered : s≤K+(s-L b/(b+2)) :=
    (show ∀ a k u : ℕ, a≤k → u≤k+(u-a) by omega) _ _ _ surcharge
  omega

end PrimeEnvelope
