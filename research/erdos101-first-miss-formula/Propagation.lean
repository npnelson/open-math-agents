import FirstFailure

namespace PrimeEnvelope
open Finset

private theorem cop_of_div {p b h : ℕ} (hp : p.Prime) (short : b<p) (dv : h∣L b) :
    p.Coprime h := hp.coprime_iff_not_dvd.mpr fun divides => by
  have mem := Nat.Prime.mem_primeFactors hp (divides.trans dv) (Nat.lcmUpto_ne_zero b)
  rw [Nat.primeFactors_lcmUpto] at mem
  exact short.not_ge (Nat.mem_primesLE.mp mem).1

private theorem exact_at {p b h n : ℕ} (hp : p.Prime) (hh : 0<h) (cop : p.Coprime h)
    (size : n≤p*(b+1)) : T p h n = window p h n b := by
  rw [prime_coprime_exact hp hh cop]
  have cut : h.divisors.filter (·≤b) = (Icc 1 b).filter (·∣h) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,mem_Icc]
    exact ⟨fun t => ⟨⟨Nat.pos_of_dvd_of_pos t.1.1 hh,t.2⟩,t.1.1⟩,fun t => ⟨⟨t.2,hh.ne'⟩,t.1.2⟩⟩
  unfold window term
  rw [←sum_filter,←cut,sum_filter]
  apply sum_congr rfl
  intro d _
  split_ifs with hd
  · rfl
  · exact Nat.sub_eq_zero_of_le ((size.trans (Nat.mul_le_mul_left p (show b+1≤d by omega))).trans
      (Nat.le_add_right _ _))

private theorem fits {p b h d : ℕ} (bound : h≤p*b) (hd : d∈Icc 1 b) :
    p*d+h/d ≤ p*(b+1) := by
  obtain ⟨pos,le⟩ := mem_Icc.mp hd
  have room : b ≤ d*(b+1-d) := by
    have eq : b+1-d = (b-d)+1 := by omega
    rw [eq,Nat.mul_add,Nat.mul_one]
    have big := Nat.mul_le_mul_right (b-d) pos
    simp only [Nat.one_mul] at big
    omega
  have divle : h/d ≤ p*(b+1-d) := by
    have mul := bound.trans (Nat.mul_le_mul_left p room)
    calc
      h/d ≤ (p*(b+1-d)*d)/d := Nat.div_le_div_right (by simpa only [Nat.mul_assoc,Nat.mul_comm (b+1-d) d] using mul)
      _ = _ := Nat.mul_div_cancel _ pos
  have eq : p*d + p*(b+1-d) = p*(b+1) := by rw [←Nat.mul_add]; congr 1; omega
  omega

private theorem filled_gain {p b : ℕ} (bound : L b≤p*b) :
    window p (L b) (p*(b+1)+p) b = window p (L b) (p*(b+1)) b + b*p := by
  have count : (∑ _ ∈ Icc 1 b,p) = b*p := by simp [Nat.card_Icc]
  rw [window,window,←count,←sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  simp only [term,if_pos (member_dvd hd)]
  have := fits bound hd
  omega

private theorem missing_gain {p b h : ℕ} (miss : ¬L b∣h) :
    window p h (p*(b+1)+p) (b+1) ≤ window p h (p*(b+1)) b + b*p := by
  rw [lcm_dvd] at miss
  push Not at miss
  obtain ⟨e,he,absent⟩ := miss
  have saved : (∑ d ∈ Icc 1 b, if d=e then p else 0) = p := by simp [he]
  have count : (∑ _ ∈ Icc 1 b,p) = b*p := by simp [Nat.card_Icc]
  have gains : window p h (p*(b+1)+p) b + p ≤ window p h (p*(b+1)) b + b*p := by
    conv_lhs => rhs; rw [←saved]
    conv_rhs => rhs; rw [←count]
    rw [window,window,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro d _
    by_cases eq : d=e
    · subst d; simp [term,absent]
    · simp only [term,if_neg eq]
      split_ifs <;> omega
  rw [window_succ]
  have extra : term p h (p*(b+1)+p) (b+1)≤p := by
    unfold term
    split_ifs
    · rw [Nat.add_sub_add_left]; exact Nat.sub_le _ _
    · exact Nat.zero_le _
  omega

private theorem excluded_step {p b h : ℕ} (hp : p.Prime) (short : b+1<p) (hb : 0<b)
    (lock : Locked p b) (bound : L b≤p*b) (hh : 0<h) (dv : h∣L (b+1))
    (ha : h≠L b) (hc : h≠L (b+1)) :
    T p h (p*(b+1+1)) < T p (L b) (p*(b+1+1)) := by
  have oldDiv := (lcm_succ_dvd.mp (dvd_refl (L (b+1)))).1
  have coph := cop_of_div hp short dv
  have copa := cop_of_div hp short oldDiv
  have end_eq : p*(b+1+1)=p*(b+1)+p := by ring
  have H := exact_at hp hh coph (le_refl (p*(b+1+1)))
  have A := exact_at hp (Nat.lcmUpto_pos b) copa (le_refl (p*(b+1+1)))
  rw [H,A,end_eq]
  by_cases full : L b∣h
  · have last : ¬b+1∣h := fun yes => hc (Nat.dvd_antisymm dv (lcm_succ_dvd.mpr ⟨full,yes⟩))
    apply smaller_window (lt_of_le_of_ne (Nat.le_of_dvd hh full) ha.symm) (by omega)
    · have := hp.pos
      rw [Nat.mul_add,Nat.mul_one]
      omega
    · intro d hd dh
      by_cases eq : d=b+1
      · exact False.elim (last (eq ▸ dh))
      · exact member_dvd (by simp at hd ⊢; omega)
  · have strict := strict_of_locked lock hh ha
    rw [exact_at hp hh coph (le_refl _),exact_at hp (Nat.lcmUpto_pos b) copa (le_refl _)] at strict
    have M := missing_gain (p:=p) full
    have gain := filled_gain bound
    rw [window_succ p (L b)]
    simp only [L] at *
    omega

/-- A previously unique, fully active LCM can lose at the next endpoint only to the new LCM. -/
theorem step_candidates {p b : ℕ} (hp : p.Prime) (short : b+1<p) (hb : 0<b)
    (lock : Locked p b) (bound : L b≤p*b) (h : ℕ) :
    Wins p (p*(b+1+1)) h ↔
      (h=L b ∧ T p (L (b+1)) (p*(b+1+1)) ≤ T p (L b) (p*(b+1+1))) ∨
      (h=L (b+1) ∧ T p (L b) (p*(b+1+1)) ≤ T p (L (b+1)) (p*(b+1+1))) := by
  let n := p*(b+1+1)
  have pos : 0<T p (L b) n := by
    have oa := (lcm_succ_dvd.mp (dvd_refl (L (b+1)))).1
    rw [exact_at hp (Nat.lcmUpto_pos _) (cop_of_div hp short oa) (le_refl _), window]
    apply (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mpr
    refine ⟨1,by simp,?_⟩
    simp only [term,one_dvd,if_true,Nat.mul_one,Nat.div_one]
    change Nat.lcmUpto b ≤ p*b at bound
    have := hp.pos
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one]
    omega
  have reduce (k : ℕ) (hk : 0<k) (ne : k≠L b) (nc : k≠L (b+1)) :
      T p k n < T p (L b) n ∨ T p k n < T p (L (b+1)) n := by
    by_cases dv : k∣L (b+1)
    · exact Or.inl (excluded_step hp short hb lock bound hk dv ne nc)
    by_cases zero : T p k n=0
    · exact Or.inl (zero ▸ pos)
    let g := k.gcd (L (b+1))
    have gain := gcd_improves hp short (le_refl n) hk dv (Nat.pos_of_ne_zero zero)
    change T p k n < T p g n at gain
    by_cases old : g=L b
    · exact Or.inl (old ▸ gain)
    by_cases newL : g=L (b+1)
    · exact Or.inr (newL ▸ gain)
    exact Or.inl (gain.trans (excluded_step hp short hb lock bound (Nat.gcd_pos_of_pos_left _ hk)
      (Nat.gcd_dvd_right _ _) old newL))
  constructor
  · rintro ⟨hh,win⟩
    by_cases a : h=L b
    · exact Or.inl ⟨a,a ▸ win _ (Nat.lcmUpto_pos _)⟩
    by_cases c : h=L (b+1)
    · exact Or.inr ⟨c,c ▸ win _ (Nat.lcmUpto_pos _)⟩
    rcases reduce h hh a c with lt|lt <;> exact False.elim (lt.not_ge (win _ (Nat.lcmUpto_pos _)))
  · rintro (⟨rfl,le⟩|⟨rfl,le⟩) <;> refine ⟨Nat.lcmUpto_pos _,?_⟩ <;> intro k hk <;>
      by_cases a : k=L b <;> by_cases c : k=L (b+1) <;> try simp_all only [le_refl]
    all_goals
      rcases reduce k hk a c with lt|lt <;> dsimp only [n] at lt <;> omega

private theorem endpoint_equation {p b h : ℕ} (hp : p.Prime) (hh : 0<h) (cop : p.Coprime h)
    (div : L b∣h) (bound : h≤p*(b+1)) :
    T p h (p*(b+1+1)) + cost h b =
      ideal p (p*(b+1+1)) b + (if b+1∣h then p-h/(b+1) else 0) := by
  have filled : window p h (p*(b+1+1)) b + cost h b = ideal p (p*(b+1+1)) b := by
    rw [window,cost,ideal,←sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    rw [term,if_pos (lcm_dvd.mp div d hd),←Nat.sub_sub]
    exact Nat.sub_add_cancel (by have := fits bound (show d ∈ Icc 1 (b+1) by simp at hd ⊢; omega); omega)
  rw [exact_at hp hh cop (le_refl _),window_succ,add_right_comm,filled]
  congr 1
  simp [term,Nat.mul_succ p (b+1),Nat.add_sub_add_left]

private theorem step_cross {p b : ℕ} (hp : p.Prime) (short : b+1<p) (hb : 0<b)
    (bound : L b≤p*b) (ne : L b≠L (b+1)) :
    (T p (L b) (p*(b+1+1)) ≤ T p (L (b+1)) (p*(b+1+1)) ↔ switch b≤p) ∧
    (T p (L (b+1)) (p*(b+1+1)) ≤ T p (L b) (p*(b+1+1)) ↔ p≤switch b) := by
  obtain ⟨div,last⟩ := lcm_succ_dvd.mp (dvd_refl (L (b+1)))
  have lt := lt_of_le_of_ne (Nat.le_of_dvd (Nat.lcmUpto_pos _) div) ne
  have absent : ¬b+1∣L b := fun h => ne (Nat.dvd_antisymm div (lcm_succ_dvd.mpr ⟨dvd_refl _,h⟩))
  have copa := cop_of_div hp short div
  have copc := cop_of_div hp short (dvd_refl (L (b+1)))
  have diff : cost (L b) b < cost (L (b+1)) b := by
    apply sum_lt_sum
    · intro d _; exact Nat.div_le_div_right lt.le
    · exact ⟨1,mem_Icc.mpr ⟨le_rfl,hb⟩,by simpa using lt⟩
  by_cases fitsC : L (b+1)≤p*(b+1)
  · have old := endpoint_equation hp (Nat.lcmUpto_pos _) copa (dvd_refl (L b)) (lt.le.trans fitsC)
    have newL := endpoint_equation hp (Nat.lcmUpto_pos _) copc div fitsC
    simp only [if_neg absent,add_zero] at old
    simp only [if_pos last] at newL
    unfold switch
    simp only [L] at *
    omega
  · have big : p<L (b+1)/(b+1) := by
      by_contra! bad
      have H := Nat.mul_le_mul_right (b+1) bad
      rw [Nat.div_mul_cancel last] at H
      exact fitsC H
    have higher : p<switch b := big.trans_le (Nat.le_add_right _ _)
    have strict : T p (L (b+1)) (p*(b+1+1)) < T p (L b) (p*(b+1+1)) := by
      rw [exact_at hp (Nat.lcmUpto_pos _) copc (le_refl _),exact_at hp (Nat.lcmUpto_pos _) copa (le_refl _),
        window_succ,window_succ p (L b)]
      have h0 : term p (L (b+1)) (p*(b+1+1)) (b+1)=0 := by
        simp only [term,if_pos last,Nat.mul_succ p (b+1),Nat.add_sub_add_left]
        exact Nat.sub_eq_zero_of_le big.le
      rw [h0,add_zero]
      apply lt_of_lt_of_le _ (Nat.le_add_right _ _)
      apply smaller_window lt hb _ (fun _ hd _ => member_dvd hd)
      have := hp.pos
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one]
      omega
    exact ⟨⟨fun le => False.elim (strict.not_ge le),fun le => False.elim (higher.not_ge le)⟩,
      ⟨fun _ => higher.le,fun _ => strict.le⟩⟩

/-- The switch test holds right up to and including the first failure of a unique endpoint win. -/
theorem propagated_winners {p b : ℕ} (hp : p.Prime) (short : b+1<p) (hb : 0<b)
    (lock : Locked p b) (bound : L b≤p*b) (h : ℕ) :
    Wins p (p*(b+1+1)) h ↔
      (h=L b ∧ (L b=L (b+1) ∨ p≤switch b)) ∨
      (h=L (b+1) ∧ (L b=L (b+1) ∨ switch b≤p)) := by
  rw [step_candidates hp short hb lock bound]
  by_cases eq : L b=L (b+1)
  · simp [eq]
  · simp only [eq,false_or]
    exact or_congr (and_congr_right fun _ => (step_cross hp short hb bound eq).2)
      (and_congr_right fun _ => (step_cross hp short hb bound eq).1)

def weight (h b : ℕ) := ∑ d ∈ Icc 1 b, (if d∣h then b+1-d else 0)
def penalty (h b : ℕ) := ∑ d ∈ Icc 1 b, (if d∣h then h/d else 0)

/-- In the fully active range every candidate divisor has an affine score in the prime. -/
theorem affine_endpoint {p b h : ℕ} (hp : p.Prime) (short : b<p) (dv : h∣L b) (bound : h≤p*b) :
    T p h (p*(b+1)) + penalty h b = p * weight h b := by
  have hh := Nat.pos_of_dvd_of_pos dv (Nat.lcmUpto_pos _)
  rw [exact_at hp hh (cop_of_div hp short dv) (le_refl _),window,penalty,weight,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro d hd
  by_cases yes : d∣h
  · simp only [term,if_pos yes,Nat.mul_sub]
    have room := fits bound hd
    rw [←Nat.sub_sub,Nat.sub_add_cancel (by omega)]
  · simp [term,yes]

/-- Beyond the first miss the very next endpoint can select a cofactor which is no initial LCM. -/
theorem winner_120 {p : ℕ} (hp : p.Prime) (lo : 163≤p) (hi : p≤779) (k : ℕ) :
    Wins p (p*9) k ↔ k=120 := by
  have l8 : L 8=840 := by decide
  have v : T p 120 (p*9)+309=p*34 := by
    have h := affine_endpoint (b:=8) (h:=120) hp (by omega) (by rw [l8]; decide) (by omega)
    rwa [show penalty 120 8=309 by decide,show weight 120 8=34 by decide] at h
  have positive : 0<T p 120 (p*9) := by omega
  have cert : ∀ h ∈ (840:ℕ).divisors, h≠120 →
      (weight h 8≤34 ∧ 163*weight h 8+309 < 163*34+penalty h 8) ∨
      (34≤weight h 8 ∧ 779*weight h 8+309 < 779*34+penalty h 8) := by
    set_option maxRecDepth 4096 in decide
  have better (h : ℕ) (dv : h∣L 8) (ne : h≠120) : T p h (p*9)<T p 120 (p*9) := by
    have bound : h≤L 8 := Nat.le_of_dvd (Nat.lcmUpto_pos _) dv
    rw [l8] at bound
    have score := affine_endpoint hp (by omega : 8<p) dv (by omega)
    change T p h (p*9)+penalty h 8=p*weight h 8 at score
    rw [l8] at dv
    rcases cert h (Nat.mem_divisors.mpr ⟨dv,by decide⟩) ne with ⟨a,c⟩|⟨a,c⟩
    · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le lo
      simp only [Nat.add_mul] at score v ⊢
      have := Nat.mul_le_mul_left e a
      omega
    · obtain ⟨e,eq⟩ := Nat.exists_eq_add_of_le hi
      have := Nat.mul_le_mul_left e a
      rw [eq,Nat.add_mul,Nat.add_mul] at c
      omega
  have strict (h : ℕ) (hh : 0<h) (ne : h≠120) : T p h (p*9)<T p 120 (p*9) := by
    by_cases dv : h∣L 8
    · exact better h dv ne
    by_cases z : T p h (p*9)=0
    · exact z ▸ positive
    have gain := gcd_improves (b:=8) hp (by omega) (le_refl _) hh dv (Nat.pos_of_ne_zero z)
    by_cases eq : h.gcd (L 8)=120
    · exact eq ▸ gain
    · exact gain.trans (better _ (Nat.gcd_dvd_right _ _) eq)
  constructor
  · intro win
    by_contra ne
    exact (strict k win.1 ne).not_ge (win.2 120 (by decide))
  · rintro rfl
    refine ⟨by decide,fun h hh => ?_⟩
    by_cases eq : h=120
    · rw [eq]
    · exact (strict h hh eq).le

end PrimeEnvelope
