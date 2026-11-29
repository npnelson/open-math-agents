import PrimeEnvelope

namespace PrimeEnvelope

open Finset
abbrev size (p b s : ℕ) := p*(b+1)+s
def switch (b : ℕ) := L (b+1)/(b+1) + (cost (L (b+1)) b - cost (L b) b)
def Wins (p n h : ℕ) := 0<h ∧ ∀ k, 0<k → T p k n ≤ T p h n

private theorem fit {p b s : ℕ} (hs : s≤p) : size p b s ≤ p*(b+1+1) := by
  change p*(b+1)+s ≤ p*((b+1)+1)
  simpa only [Nat.mul_add,Nat.mul_one] using Nat.add_le_add_left hs (p*(b+1))

private theorem old_le (b : ℕ) : L b ≤ L (b+1) :=
  Nat.le_of_dvd (Nat.lcmUpto_pos _) ((lcm_succ_dvd.mp (dvd_refl _)).1)

private theorem top_term (p h b s : ℕ) :
    term p h (size p b s) (b+1) = if b+1∣h then s-h/(b+1) else 0 := by
  simp [term,size,Nat.add_sub_add_left]

private theorem equation {p b s h : ℕ} (hp : p.Prime) (small : h<p) (hh : 0<h)
    (hs : s≤p) (div : L b∣h) :
    T p h (size p b s) + cost h b = ideal p (size p b s) b +
      (if b+1∣h then s-h/(b+1) else 0) := by
  rw [window_exact hp hh small (fit hs),window_succ,top_term,add_right_comm,
    old_value div (Nat.le_add_right _ _) small.le]

/-- Every cofactor outside the two LCMs loses strictly to at least one of them. -/
theorem excluded {p b s h : ℕ} (hp : p.Prime) (hb : 0<b) (hs : s≤p)
    (large : L (b+1)<p) (budget : cost (L b) b<p) (hh : 0<h)
    (ha : h≠L b) (hc : h≠L (b+1)) :
    T p h (size p b s) < T p (L b) (size p b s) ∨
    T p h (size p b s) < T p (L (b+1)) (size p b s) := by
  have small := (old_le b).trans_lt large
  have up := window_upper hp hh (fit (b:=b) hs)
  by_cases full : L b∣h
  · have beat (r : ℕ) (pr : 0<r) (sp : r<p) (lt : r<h)
        (support : ∀ d ∈ Icc 1 (b+1), d∣h → d∣r) :
        T p h (size p b s) < T p r (size p b s) := by
      rw [window_exact hp pr sp (fit hs)]
      have big : p≤p*b := Nat.le_mul_of_pos_right _ hb
      exact up.trans_lt (smaller_window lt (by omega) (by unfold size; rw [Nat.mul_add,Nat.mul_one]; omega)
        support)
    by_cases last : b+1 ∣ h
    · right
      apply beat _ (Nat.lcmUpto_pos _) large (lt_of_le_of_ne
        (Nat.le_of_dvd hh (lcm_succ_dvd.mpr ⟨full,last⟩)) hc.symm)
      exact fun _ hd _ => member_dvd hd
    · left
      apply beat _ (Nat.lcmUpto_pos _) small (lt_of_le_of_ne (Nat.le_of_dvd hh full) ha.symm)
      intro d hd dv
      have ne : d≠b+1 := fun eq => last (eq ▸ dv)
      exact member_dvd (by simp at hd ⊢; omega)
  · left
    have missed := missing (p:=p) (s:=s) full
    have eq := equation hp small (Nat.lcmUpto_pos _) hs (dvd_refl (L b))
    rw [window_succ,top_term] at up
    have extra : (if b+1∣h then s-h/(b+1) else 0)≤s := by
      split_ifs
      · exact Nat.sub_le _ _
      · exact Nat.zero_le _
    change window p h (size p b s) b + (p+s) ≤ ideal p (size p b s) b at missed
    omega

private theorem cost_lt {b : ℕ} (hb : 0<b) (ne : L b ≠ L (b+1)) :
    cost (L b) b < cost (L (b+1)) b := by
  apply sum_lt_sum
  · intro d hd
    exact Nat.div_le_div_right (old_le b)
  · exact ⟨1,mem_Icc.mpr ⟨le_rfl,hb⟩,by simpa using lt_of_le_of_ne (old_le b) ne⟩

theorem crossing {p b s : ℕ} (hp : p.Prime) (hb : 0<b) (hs : s≤p)
    (large : L (b+1)<p) (ne : L b≠L (b+1)) :
    (T p (L b) (size p b s) ≤ T p (L (b+1)) (size p b s) ↔ switch b≤s) ∧
    (T p (L (b+1)) (size p b s) ≤ T p (L b) (size p b s) ↔ s≤switch b) := by
  have ⟨full,last⟩ := lcm_succ_dvd.mp (dvd_refl (L (b+1)))
  have absent : ¬b+1∣L b := fun h => ne (Nat.dvd_antisymm full (lcm_succ_dvd.mpr ⟨dvd_refl _,h⟩))
  have ha := equation hp ((old_le b).trans_lt large) (Nat.lcmUpto_pos _) hs (dvd_refl (L b))
  have hc := equation hp large (Nat.lcmUpto_pos _) hs full
  simp only [if_neg absent,add_zero] at ha
  simp only [if_pos last] at hc
  have diff := cost_lt hb ne
  unfold switch
  omega

/-- Exact maximizer, including the tie, among all positive shifts divisible by p. -/
theorem winners_iff {p b s : ℕ} (hp : p.Prime) (hb : 0<b) (hs : s≤p)
    (large : L (b+1)<p) (budget : cost (L b) b<p) (h : ℕ) :
    Wins p (size p b s) h ↔
      (h=L b ∧ (L b=L (b+1) ∨ s≤switch b)) ∨
      (h=L (b+1) ∧ (L b=L (b+1) ∨ switch b≤s)) := by
  let n := size p b s
  have basic : Wins p n h ↔
      (h=L b ∧ T p (L (b+1)) n ≤ T p (L b) n) ∨
      (h=L (b+1) ∧ T p (L b) n ≤ T p (L (b+1)) n) := by
    constructor
    · rintro ⟨pos,all⟩
      by_cases ha : h=L b
      · exact Or.inl ⟨ha,ha ▸ all _ (Nat.lcmUpto_pos _)⟩
      by_cases hc : h=L (b+1)
      · exact Or.inr ⟨hc,hc ▸ all _ (Nat.lcmUpto_pos _)⟩
      rcases excluded hp hb hs large budget pos ha hc with bad|bad <;>
        exact False.elim (bad.not_ge (all _ (Nat.lcmUpto_pos _)))
    · rintro (⟨rfl,le⟩|⟨rfl,le⟩) <;> refine ⟨Nat.lcmUpto_pos _,?_⟩ <;> intro k hk <;>
        by_cases ha : k=L b <;> by_cases hc : k=L (b+1) <;> try simp_all only [le_refl]
      all_goals
        dsimp only [n] at *
        rcases excluded hp hb hs large budget hk ha hc with bad|bad <;> omega
  change Wins p n h ↔ _
  rw [basic]
  by_cases eq : L b=L (b+1)
  · simp [eq]
  · simpa only [eq,false_or,n] using
      (show ((h=L b ∧ T p (L (b+1)) n ≤ T p (L b) n) ∨
        (h=L (b+1) ∧ T p (L b) n ≤ T p (L (b+1)) n)) ↔
        ((h=L b ∧ s≤switch b) ∨ (h=L (b+1) ∧ switch b≤s)) from
        or_congr (and_congr_right fun _ => (crossing hp hb hs large eq).2)
          (and_congr_right fun _ => (crossing hp hb hs large eq).1))

/-- At the left endpoint, L b is the unique cofactor maximizing the four-point count. -/
theorem endpoint {p b : ℕ} (hp : p.Prime) (hb : 0<b)
    (large : L (b+1)<p) (budget : cost (L b) b<p) (h : ℕ) :
    Wins p (p*(b+1)) h ↔ h=L b := by
  have pos : 0<switch b := by
    have d := (lcm_succ_dvd.mp (dvd_refl (L (b+1)))).2
    exact Nat.add_pos_left (Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) d) (by omega)) _
  have eq := winners_iff (s:=0) hp hb (Nat.zero_le _) large budget h
  simp only [size,add_zero,Nat.zero_le,or_true,and_true,Nat.le_zero, pos.ne',or_false] at eq
  rw [eq]
  grind

end PrimeEnvelope
