import Propagation
import Mathlib.NumberTheory.Harmonic.Int
import Mathlib.NumberTheory.Harmonic.Bounds

namespace PrimeEnvelope
open Finset

private theorem l_one : L 1=1 := by decide

private theorem initial {p : ℕ} (hp : p.Prime) (big : 5≤p) : Locked p 1 :=
  locked_of_large hp (by decide) (by rw [l_one]; omega)

private theorem step_lock {p b : ℕ} (hp : p.Prime) (short : b+1<p) (hb : 0<b)
    (lock : Locked p b) (bound : L b≤p*b) :
    Locked p (b+1) ↔ L b=L (b+1) ∨ switch b<p := by
  have criterion := propagated_winners hp short hb lock bound
  constructor
  · intro newL
    by_contra! fail
    have old := (criterion (L b)).mpr (Or.inl ⟨rfl,Or.inr fail.2⟩)
    exact fail.1 ((newL _).mp old)
  · intro ok h
    rw [criterion]
    rcases ok with eq|lt
    · simp [eq]
    · by_cases eq : L b=L (b+1)
      · simp [eq]
      · simp [eq,lt.not_ge,lt.le]

private theorem switch_bound {b : ℕ} (hb : 0<b) (ne : L b≠L (b+1)) :
    L (b+1) ≤ 2*switch b := by
  have div := (lcm_succ_dvd.mp (dvd_refl (L (b+1)))).1
  obtain ⟨k,hk⟩ := div
  have kn : 2≤k := by
    by_contra! small
    interval_cases k <;> simp_all [Nat.lcmUpto_ne_zero]
  have twice : 2*L b ≤ L (b+1) := by rw [hk,Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ kn
  have mono : L b≤L (b+1) := by omega
  have costdiff : cost (L b) b + (L (b+1)-L b) ≤ cost (L (b+1)) b := by
    have single : (∑ d ∈ Icc 1 b, if d=1 then L (b+1)-L b else 0)=L (b+1)-L b := by
      simp [show 1≤b by omega]
    conv_lhs => rhs; rw [←single]
    rw [cost,cost,←sum_add_distrib]
    apply sum_le_sum
    intro d hd
    by_cases eq : d=1
    · subst d; simp; omega
    · simp only [if_neg eq,add_zero]
      exact Nat.div_le_div_right mono
  have delta : L (b+1)-L b ≤ cost (L (b+1)) b-cost (L b) b := by omega
  have half : L (b+1) ≤ 2*(L (b+1)-L b) := by omega
  exact half.trans (Nat.mul_le_mul_left 2 (delta.trans (Nat.le_add_left _ _)))

private theorem prefix_size {p : ℕ} (hp : p.Prime) (big : 5≤p) :
    ∀ b, 0<b → b<p → b<firstMiss p → L b<2*p ∧ L b≤p*b := by
  intro b
  induction b with
  | zero => omega
  | succ b ih =>
    intro pos short early
    by_cases bz : b=0
    · subst b; simp [l_one]; omega
    have prev := ih (by omega) (by omega) (by omega)
    have locks := (firstMiss_spec hp).2.2
    have ok := (step_lock hp short (by omega) (locks b (by omega) (by omega)) prev.2).mp
      (locks _ pos early)
    have small : L (b+1)<2*p := by
      rcases ok with eq|lt
      · exact eq ▸ prev.1
      · by_cases eq : L b=L (b+1)
        · exact eq ▸ prev.1
        · have := switch_bound (by omega) eq
          omega
    exact ⟨small,small.le.trans (by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega))⟩

private theorem miss_short {p : ℕ} (hp : p.Prime) (big : 5≤p) : firstMiss p<p := by
  by_contra! long
  obtain ⟨b,rfl⟩ : ∃ b,p=b+2 := ⟨p-2,by omega⟩
  have small := (prefix_size hp big (b+1) (by omega) (by omega) (by omega)).1
  have d : b*(b+1)∣L (b+1) := by
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by simp : b.Coprime (b+1))
    · exact member_dvd (by simp; omega)
    · exact member_dvd (by simp)
  have le := Nat.le_of_dvd (Nat.lcmUpto_pos _) d
  have B : 3≤b := by omega
  nlinarith [Nat.mul_le_mul_right (b+1) B]

/-- Exactly one parity survives in the harmonic numerator after multiplication by the LCM. -/
theorem odd_cost {b : ℕ} (hb : 0<b) : Odd (cost (L b) b) := by
  have eq : (cost (L b) b : ℚ) = (L b:ℚ)*harmonic b := by
    rw [cost,Nat.cast_sum,harmonic_eq_sum_Icc,Finset.mul_sum]
    apply sum_congr rfl
    intro d hd
    have hd0 : d≠0 := by have := (mem_Icc.mp hd).1; omega
    rw [Nat.cast_div (member_dvd hd) (by exact_mod_cast hd0 : (d:ℚ)≠0),div_eq_mul_inv]
  have nz : (L b:ℚ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero b
  have harm := (harmonic_pos hb.ne').ne'
  have cn : cost (L b) b ≠ 0 := by
    intro hz; rw [hz,Nat.cast_zero] at eq; exact (mul_ne_zero nz harm) eq.symm
  have valuation := congrArg (padicValRat 2) eq
  rw [padicValRat.mul nz harm,padicValRat.of_nat,padicValRat.of_nat,padicValRat_two_harmonic] at valuation
  have lcmval : padicValNat 2 (L b) = Nat.log 2 b := Nat.factorization_lcmUpto b Nat.prime_two
  rw [lcmval] at valuation
  have zero : padicValNat 2 (cost (L b) b) = 0 := by omega
  have reason := padicValNat.eq_zero_iff.mp zero
  rcases reason with bad|bad|good
  · norm_num at bad
  · contradiction
  · exact Nat.odd_iff.mpr (by omega)

/-- Every positive-index switch is even, so an odd prime multiplier never ties at the first miss. -/
theorem even_switch {b : ℕ} (hb : 0<b) : Even (switch b) := by
  have old := odd_cost hb
  have newL := odd_cost (Nat.succ_pos b)
  have le := Nat.le_of_dvd (Nat.lcmUpto_pos _) (lcm_succ_dvd.mp (dvd_refl (L (b+1)))).1
  have mono : cost (L b) b ≤ cost (L (b+1)) b := sum_le_sum (fun _ _ => Nat.div_le_div_right le)
  have succ : cost (L (b+1)) (b+1) = cost (L (b+1)) b + L (b+1)/(b+1) := by
    simp [cost,Finset.sum_Icc_succ_top]
  obtain ⟨x,hx⟩ := old
  obtain ⟨y,hy⟩ := newL
  have join : switch b + cost (L b) b = cost (L (b+1)) (b+1) := by
    rw [switch,Nat.add_assoc,Nat.sub_add_cancel mono,succ,Nat.add_comm]
  rw [hx,hy] at join
  exact ⟨y-x,by omega⟩

/-- The first miss equals the first prime-power index at which the harmonic threshold reaches p.
At that endpoint the preceding LCM is the sole winning cofactor. -/
theorem exact_first_miss {p : ℕ} (hp : p.Prime) (big : 5≤p) :
    ∃ b, firstMiss p=b+1 ∧ 0<b ∧ b+1<p ∧ IsPrimePow (b+1) ∧ p<switch b ∧
      (∀ a, 0<a → a<b → IsPrimePow (a+1) → switch a<p) ∧
      (∀ h, Wins p (p*(b+1+1)) h ↔ h=L b) := by
  obtain ⟨pos,miss,prior⟩ := firstMiss_spec hp
  obtain ⟨b,eq⟩ : ∃ b, firstMiss p=b+1 := ⟨firstMiss p-1,by omega⟩
  have hb : 0<b := by
    by_contra! zero
    have one : firstMiss p=1 := by omega
    exact miss (one ▸ initial hp big)
  have short := miss_short hp big
  rw [eq] at short miss
  have lock := prior b hb (by omega)
  have bound := (prefix_size hp big b hb (by omega) (by omega)).2
  have fail := (step_lock hp short hb lock bound).not.mp miss
  have ne : L b≠L (b+1) := fun yes => fail (Or.inl yes)
  have lower : p≤switch b := le_of_not_gt (fun lt => fail (Or.inr lt))
  have strict : p<switch b := by
    obtain ⟨k,even⟩ := even_switch hb
    have odd := hp.odd_of_ne_two (by omega)
    obtain ⟨j,odd⟩ := odd
    omega
  refine ⟨b,eq,hb,short,(change_iff_prime_power hb).mp ne,strict,?_,?_⟩
  · intro a ha before power
    have boundA := (prefix_size hp big a ha (by omega) (by omega)).2
    have next := (step_lock hp (by omega : a+1<p) ha (prior a ha (by omega)) boundA).mp
      (prior (a+1) (by omega) (by omega))
    exact next.resolve_left ((change_iff_prime_power ha).mpr power)
  · intro h
    rw [propagated_winners hp short hb lock bound]
    simp [ne,strict.le,strict.not_ge]

private def pairScore (p n h : ℕ) : ℕ :=
  ∑ z ∈ ParabolaLines.factors (p*h), (n-(z.1+z.2))

private theorem tiny_winner {p n h B : ℕ} (hh : 0<h) (positive : 0<pairScore p n h)
    (cap : n*n ≤ p*B) (check : ∀ k : Fin B, k.val≠h → pairScore p n k.val<pairScore p n h) :
    ∀ k, Wins p n k ↔ k=h := by
  have score (x : ℕ) : T p x n = pairScore p n x := ParabolaLines.exact_count _ _
  have strict (k : ℕ) (ne : k≠h) : pairScore p n k < pairScore p n h := by
    by_cases small : k<B
    · exact check ⟨k,small⟩ ne
    have zero : pairScore p n k = 0 := by
      apply sum_eq_zero
      intro z hz
      have prod := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hz).1).1
      apply Nat.sub_eq_zero_of_le
      by_contra! lt
      have ub := Nat.mul_le_mul_left p (le_of_not_gt small)
      have lower := cap.trans ub
      rw [←prod] at lower
      have lo : z.1<n := by omega
      have hi : z.2<n := by omega
      exact ((Nat.mul_le_mul_left z.1 hi.le).trans_lt (Nat.mul_lt_mul_of_pos_right lo (by omega))).not_ge lower
    exact zero ▸ positive
  intro k
  constructor
  · intro win
    by_contra ne
    have le := win.2 h hh
    rw [score,score] at le
    exact (strict k ne).not_ge le
  · rintro rfl
    refine ⟨hh,fun z _ => ?_⟩
    rw [score,score]
    by_cases eq : z=k
    · rw [eq]
    · exact (strict z eq).le

/-- The exceptional primes also lose first to the preceding LCM. -/
theorem small_first_misses :
    (firstMiss 2=2 ∧ ∀ h, Wins 2 6 h ↔ h=1) ∧
    (firstMiss 3=3 ∧ ∀ h, Wins 3 12 h ↔ h=2) := by
  have A := tiny_winner (p:=2) (n:=4) (h:=1) (B:=8) (by decide) (by decide) (by decide) (by decide)
  have B := tiny_winner (p:=2) (n:=6) (h:=1) (B:=18) (by decide) (by decide) (by decide) (by decide)
  have C := tiny_winner (p:=3) (n:=6) (h:=1) (B:=12) (by decide) (by decide) (by decide) (by decide)
  have D := tiny_winner (p:=3) (n:=9) (h:=2) (B:=27) (by decide) (by decide) (by decide) (by decide)
  have E := tiny_winner (p:=3) (n:=12) (h:=2) (B:=48) (by decide) (by decide) (by decide) (by decide)
  have two : L 2=2 := by decide
  have three : L 3=6 := by decide
  have a : Locked 2 1 := by simpa only [Locked,l_one] using A
  have c : Locked 3 1 := by simpa only [Locked,l_one] using C
  have d : Locked 3 2 := by simpa only [Locked,two] using D
  have b : ¬Locked 2 2 := fun lock => by
    have eq := (B _).mp ((lock _).mpr rfl); rw [two] at eq; contradiction
  have e : ¬Locked 3 3 := fun lock => by
    have eq := (E _).mp ((lock _).mpr rfl); rw [three] at eq; contradiction
  obtain ⟨p2,f2,prev2⟩ := firstMiss_spec Nat.prime_two
  obtain ⟨p3,f3,prev3⟩ := firstMiss_spec Nat.prime_three
  refine ⟨⟨?_,B⟩,⟨?_,E⟩⟩
  · have le : firstMiss 2≤2 := le_of_not_gt (fun h => b (prev2 2 (by decide) h))
    by_contra ne
    have eq : firstMiss 2=1 := by omega
    exact f2 (eq ▸ a)
  · have le : firstMiss 3≤3 := le_of_not_gt (fun h => e (prev3 3 (by decide) h))
    by_contra ne
    rcases (show firstMiss 3=1 ∨ firstMiss 3=2 by omega) with eq|eq
    · exact f3 (eq ▸ c)
    · exact f3 (eq ▸ d)

/-- On this entire prime interval the first loss is followed immediately by a non-LCM winner. -/
theorem next_endpoint_leaves_lcms {p : ℕ} (hp : p.Prime) (lo : 163≤p) (hi : p≤779) :
    firstMiss p=7 ∧ (∀ h, Wins p (p*8) h ↔ h=60) ∧
      (∀ h, Wins p (p*9) h ↔ h=120) ∧ ∀ j, L j≠120 := by
  obtain ⟨b,miss,hb,_,_,threshold,prior,win⟩ := exact_first_miss hp (by omega)
  have small : b≤6 := by
    by_contra! after
    have ispower : IsPrimePow 7 := Nat.Prime.isPrimePow (by decide)
    have lt := prior 6 (by decide) after ispower
    rw [show switch 6=942 by decide] at lt
    omega
  have eq : b=6 := by
    by_contra ne
    have early : ∀ k : Fin 6, switch k.val<163 := by decide
    have := early ⟨b,by omega⟩
    change switch b<163 at this
    omega
  subst b
  refine ⟨miss,?_,winner_120 hp lo hi,?_⟩
  · simpa only [show L 6=60 by decide] using win
  · intro j eq
    by_cases big : 7≤j
    · have d := member_dvd (show 7∈Icc 1 j by simp [big])
      rw [eq] at d
      exact (by decide : ¬7∣120) d
    · interval_cases j <;> revert eq <;> decide

/-- A single weak-threshold formula and preceding winner work at every prime, including 2 and 3. -/
theorem first_miss_all_primes {p : ℕ} (hp : p.Prime) :
    ∃ b, firstMiss p=b+1 ∧ 0<b ∧ IsPrimePow (b+1) ∧ p≤switch b ∧
      (∀ a, 0<a → a<b → IsPrimePow (a+1) → switch a<p) ∧
      (∀ h, Wins p (p*(b+1+1)) h ↔ h=L b) := by
  by_cases big : 5≤p
  · obtain ⟨b,eq,pos,_,power,lt,early,win⟩ := exact_first_miss hp big
    exact ⟨b,eq,pos,power,lt.le,early,win⟩
  have alternatives : p=2 ∨ p=3 := by
    have := hp.two_le
    have nofour : p≠4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ hp)
    omega
  rcases alternatives with rfl|rfl
  · obtain ⟨eq,win⟩ := small_first_misses.1
    exact ⟨1,eq,by decide,Nat.prime_two.isPrimePow,by decide,
      fun a pos lt _ => by omega,by simpa only [l_one] using win⟩
  · obtain ⟨eq,win⟩ := small_first_misses.2
    refine ⟨2,eq,by decide,Nat.prime_three.isPrimePow,by decide,?_,?_⟩
    · intro a pos lt _
      have one : a=1 := by omega
      subst a
      decide
    · simpa only [show L 2=2 by decide] using win

/-- The band following a first miss stays below the prime cutoff for p at least five. -/
theorem post_miss_setup {p : ℕ} (hp : p.Prime) (big : 5≤p) :
    ∃ b, firstMiss p=b+1 ∧ 0<b ∧ b+2<p ∧ L b≤p*b ∧ Locked p b ∧
      (∀ h, Wins p (p*(b+2)) h ↔ h=L b) := by
  obtain ⟨b,miss,pos,short,_,_,prior,win⟩ := exact_first_miss hp big
  have size := prefix_size hp big b pos (by omega) (by omega)
  have longer : b+2<p := by
    by_contra! bad
    have eq : p=b+2 := by omega
    by_cases small : b≤3
    · have B : b=3 := by omega
      have lt := prior 2 (by decide) (by omega) (Nat.prime_three.isPrimePow)
      rw [show switch 2=8 by decide] at lt
      omega
    obtain ⟨c,rfl⟩ : ∃ c,b=c+1 := ⟨b-1,by omega⟩
    have div : c*(c+1) ∣ L (c+1) := by
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by simp : c.Coprime (c+1))
      · exact member_dvd (by simp; omega)
      · exact member_dvd (by simp)
    have lb := Nat.le_of_dvd (Nat.lcmUpto_pos _) div
    have siz := size.1
    have four : 4≤c ∨ c=3 := by omega
    rcases four with ge|rfl
    · have M := Nat.mul_le_mul_right (c+1) ge
      change (c+1).lcmUpto < 2*p at siz
      nlinarith only [M,lb,siz,eq,ge]
    · norm_num at eq
      have := hp.ne_one
      exact (by decide : ¬Nat.Prime 6) (eq ▸ hp)
  exact ⟨b,miss,pos,longer,size.2,(firstMiss_spec hp).2.2 b pos (by omega),win⟩

/-- The small primes keep their incumbent over every integral offset in the following band. -/
theorem small_post_miss (s : ℕ) :
    (s≤2 → ∀ h, Wins 2 (6+s) h ↔ h=1) ∧ (s≤3 → ∀ h, Wins 3 (12+s) h ↔ h=2) := by
  constructor
  · intro hs
    interval_cases s
    · exact small_first_misses.1.2
    all_goals exact tiny_winner (B:=32) (by decide) (by decide) (by decide) (by decide)
  · intro hs
    interval_cases s
    · exact small_first_misses.2.2
    all_goals exact tiny_winner (B:=75) (by decide) (by decide) (by decide) (by decide)

end PrimeEnvelope
