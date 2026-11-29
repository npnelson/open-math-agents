import ExactMiss

namespace PrimeEnvelope
open Finset

def active (p h n B : ℕ) := (Icc 1 B).filter (fun d => 0<term p h n d)
def inactive (p h n B : ℕ) := (Icc 1 B).filter (fun d => term p h n d=0)

/-- Each supported divisor earns at most one further line per extra sample. -/
theorem gain_cap (p h n s B : ℕ) :
    window p h (n+s) B ≤ window p h n B + (active p h (n+s) B).card*s := by
  have count : (active p h (n+s) B).card*s = ∑ d ∈ Icc 1 B, if 0<term p h (n+s) d then s else 0 := by
    rw [←sum_filter]; simp [active]
  rw [window,window,count,←sum_add_distrib]
  apply sum_le_sum
  intro d _
  by_cases pos : 0<term p h (n+s) d
  · rw [if_pos pos]; simp only [term]; split_ifs <;> omega
  · rw [if_neg pos]; omega

private theorem incumbent_gain {p b n : ℕ} (bound : L b≤p*b) (start : p*(b+1)≤n) (s B : ℕ)
    (wide : b≤B) : window p (L b) n B + b*s ≤ window p (L b) (n+s) B := by
  have count : (∑ d ∈ Icc 1 B, if d≤b then s else 0) = b*s := by
    rw [←sum_filter]
    have eq : (Icc 1 B).filter (·≤b) = Icc 1 b := by ext d; simp; omega
    rw [eq]; simp [Nat.card_Icc]
  rw [window,window,←count,←sum_add_distrib]
  apply sum_le_sum
  intro d hd
  by_cases old : d≤b
  · have mem : d∈Icc 1 b := mem_Icc.mpr ⟨(mem_Icc.mp hd).1,old⟩
    have := (fits bound mem).trans start
    simp only [term,if_pos (member_dvd mem),if_pos old]
    omega
  · simp only [term,if_neg old,add_zero]
    split_ifs <;> omega

private theorem divisor_of_win {p B n h : ℕ} (hp : p.Prime) (short : B<p) (cap : n≤p*(B+1))
    (positive : 0<T p h n) (win : Wins p n h) : h∣L B := by
  by_contra out
  have lt := gcd_improves hp short cap win.1 out positive
  exact lt.not_ge (win.2 _ (Nat.gcd_pos_of_pos_left _ win.1))

private theorem positive_of_win {p n h : ℕ} (hp : p.Prime) (big : p+1<n) (win : Wins p n h) :
    0<T p h n := by
  apply lt_of_lt_of_le _ (win.2 1 (by decide))
  rw [T,FactorSwap.prime_lift (by decide) hp hp.one_lt]
  simpa using big

private theorem partition (p h n B : ℕ) :
    (active p h n B).card+(inactive p h n B).card=B := by
  simpa [active,inactive,Nat.card_Icc] using
    (Finset.card_filter_add_card_filter_not (s:=Icc 1 B) (p:=fun d => 0<term p h n d))

/-- Any challenger that wins during the band after the first miss supports all but at most
one integer through the new band index. The incumbent is allowed at any offset. -/
theorem one_omission {p : ℕ} (hp : p.Prime) (s : ℕ) (hs : s≤p) (h : ℕ)
    (win : Wins p (p*(firstMiss p+1)+s) h) :
    h=L (firstMiss p-1) ∨ (h∣L (firstMiss p+1) ∧
      (inactive p h (p*(firstMiss p+1)+s) (firstMiss p+1)).card≤1) := by
  by_cases big : 5≤p
  · obtain ⟨b,miss,hb,short,bound,_,winner⟩ := post_miss_setup hp big
    simp only [miss,Nat.add_sub_cancel] at *
    let n := p*(b+2)
    change Wins p (n+s) h at win
    by_cases eq : h=L b
    · exact Or.inl eq
    have start : p*(b+1)≤n := Nat.mul_le_mul_left p (by omega)
    have high : p+1<n+s := by
      have := hp.two_le
      have := Nat.le_mul_of_pos_right p hb
      dsimp [n]; rw [Nat.mul_add]; omega
    have cap : n+s ≤ p*(b+2+1) := by dsimp [n]; rw [Nat.mul_succ p (b+2)]; omega
    have dv := divisor_of_win hp short cap (positive_of_win hp high win) win
    have Adiv : L b∣L (b+2) := lcm_dvd.mpr (fun d hd => member_dvd (by simp at hd ⊢; omega))
    have eH {N : ℕ} (u : N≤p*(b+2+1)) := exact_at hp win.1 (cop_of_div hp short dv) u
    have eA {N : ℕ} (u : N≤p*(b+2+1)) := exact_at hp (Nat.lcmUpto_pos b) (cop_of_div hp short Adiv) u
    have before : T p h n < T p (L b) n := by
      by_contra! ge
      have W := (winner (L b)).mpr rfl
      exact eq ((winner h).mp ⟨win.1,fun k hk => (W.2 k hk).trans ge⟩)
    have after := win.2 (L b) (Nat.lcmUpto_pos _)
    have cap0 := (Nat.le_add_right n s).trans cap
    rw [eH cap0,eA cap0] at before
    rw [eH cap,eA cap] at after
    have upper := gain_cap p h n s (b+2)
    have lower := incumbent_gain bound start s (b+2) (by omega)
    have many : b<(active p h (n+s) (b+2)).card := by
      by_contra! few
      have := Nat.mul_le_mul_right s few
      simp only [L] at lower before after
      omega
    have := partition p h (n+s) (b+2)
    refine Or.inr ⟨dv,?_⟩
    change (inactive p h (n+s) (b+2)).card≤1
    omega
  · have two := hp.two_le
    have not4 : p≠4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ hp)
    rcases (show p=2 ∨ p=3 by omega) with rfl|rfl
    · rw [small_first_misses.1.1] at win ⊢
      exact Or.inl (by simpa only [show L (2-1)=1 by decide] using ((small_post_miss s).1 hs h).mp win)
    · rw [small_first_misses.2.1] at win ⊢
      exact Or.inl (by simpa only [show L (3-1)=2 by decide] using ((small_post_miss s).2 hs h).mp win)

end PrimeEnvelope
