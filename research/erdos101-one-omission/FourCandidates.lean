import Exchanges
import Neighbors

namespace PrimeEnvelope
open Finset

private def slots (h B : ℕ) := ((Icc 1 B).filter (·∣h)).card

private theorem affine_window {p h b : ℕ} (bound : h≤p*b) (s : ℕ) :
    window p h (p*(b+1)+s) b + penalty h b = p*weight h b + slots h b*s := by
  have count : slots h b*s = ∑ d ∈ Icc 1 b, if d∣h then s else 0 := by rw [←sum_filter]; simp [slots]
  rw [count,window,penalty,weight,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  by_cases dvd : d∣h
  · simp only [term,if_pos dvd,Nat.mul_sub]
    have room := fits bound hd
    apply (show ∀ a b c s : ℕ, b+c≤a → a+s-(b+c)+c=a-b+s by omega) _ _ _ _ room
  · simp [term,dvd]

private theorem exceptional {p h s : ℕ} (hp : p.Prime) (lo : 942<p) (hs : s≤p)
    (options : h=360 ∨ h=504) : T p h (p*9+s)<T p 840 (p*9+s) := by
  have short : 9<p := by omega
  have cap : p*9+s≤p*(9+1) := by omega
  have old := affine_window (p:=p) (h:=840) (b:=8) (by omega) s
  have A := exact_at hp (by decide : 0<840) (cop_of_div hp short (by decide : 840∣L 9)) cap
  rw [A,window_succ p 840]
  rw [show penalty 840 8=2283 by decide,show weight 840 8=36 by decide,show slots 840 8=8 by decide] at old
  have upper (k : ℕ) : term p k (p*9+s) 9≤s := by
    simp only [term,Nat.add_sub_add_left]; split_ifs
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _
  rcases options with rfl|rfl
  · have H := affine_window (p:=p) (h:=360) (b:=8) (by omega) s
    rw [show penalty 360 8=927 by decide,show weight 360 8=34 by decide,show slots 360 8=7 by decide] at H
    rw [exact_at hp (by decide) (cop_of_div hp short (by decide : 360∣L 9)) cap,window_succ p 360]
    have bound := upper 360
    change window p 360 (p*9+s) 8+927=p*34+7*s at H
    change window p 840 (p*9+s) 8+2283=p*36+8*s at old
    change window p 360 (p*9+s) 8+term p 360 (p*9+s) 9 < window p 840 (p*9+s) 8+term p 840 (p*9+s) 9
    omega
  · have H := affine_window (p:=p) (h:=504) (b:=8) (by omega) s
    rw [show penalty 504 8=1269 by decide,show weight 504 8=32 by decide,show slots 504 8=7 by decide] at H
    rw [exact_at hp (by decide) (cop_of_div hp short (by decide : 504∣L 9)) cap,window_succ p 504]
    have bound := upper 504
    change window p 504 (p*9+s) 8+1269=p*32+7*s at H
    change window p 840 (p*9+s) 8+2283=p*36+8*s at old
    change window p 504 (p*9+s) 8+term p 504 (p*9+s) 9 < window p 840 (p*9+s) 8+term p 840 (p*9+s) 9
    omega

/-- Every winner in the band after the first miss retains ALL divisors present before that miss. -/
theorem retains_prefix {p h s : ℕ} (hp : p.Prime) (hs : s≤p)
    (win : Wins p (p*(firstMiss p+1)+s) h) : L (firstMiss p-1)∣h := by
  by_cases big : 5≤p
  · obtain ⟨b,miss,hb,short,bound,lock,_⟩ := post_miss_setup hp big
    obtain ⟨j,eqj,_,_,power,_,previous,_⟩ := exact_first_miss hp big
    have bj : j=b := by omega
    subst j
    have skip : ¬b+1∣L b := fun yes => ((change_iff_prime_power hb).mpr power)
      (Nat.dvd_antisymm ((lcm_succ_dvd.mp (dvd_refl _)).1) (lcm_succ_dvd.mpr ⟨dvd_refl _,yes⟩))
    have candidates := deletion_candidates hp hs win
    rw [miss] at candidates win ⊢
    simp only [Nat.add_sub_cancel] at candidates ⊢
    change Wins p (p*(b+2)+s) h at win
    rcases candidates with old|full|⟨q,k,hq,hk,top,half,prod,absent,rest⟩
    · rw [old]
    · rw [full]; exact lcm_dvd.mpr (fun d hd => member_dvd (by simp at hd ⊢; omega))
    by_contra loses
    let e := q^k
    have active (d : ℕ) (hd : d∈Icc 1 (b+2)) (ne : d≠e) :
        0<term p h (p*(b+2)+s) d := rest d hd ne
    have covers (d : ℕ) (hd : d∈Icc 1 (b+2)) (ne : d≠e) : d∣h := by
      by_contra no
      simpa [term,no] using active d hd ne
    have epos : 0<e := pow_pos hq.pos k
    have old : e≤b := by
      by_contra! late
      exact loses (lcm_dvd.mpr fun d hd => covers d (by simp at hd ⊢; omega) (by simp at hd; omega))
    have qr : q≤e := by dsimp [e]; simpa using (Nat.pow_le_pow_right hq.pos (show 1≤k by omega))
    have prod' : L (b+2)=h*q := prod
    have cap : p*(b+2)+s≤p*(b+2+1) := by rw [Nat.mul_succ p (b+2)]; omega
    have swap (Q : ℕ) (prime : Q.Prime) (above : b+1≤Q) (endQ : Q≤b+2) : False := by
      have better := later_prime_beats hp short cap win.1 prod' absent hq.pos qr
        (by omega : e<Q) (by omega : b+2<2*Q) prime endQ active
      have Qdiv : Q∣L (b+2) := member_dvd (mem_Icc.mpr ⟨prime.pos,endQ⟩)
      have pos := Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) Qdiv) prime.pos
      exact better.not_ge (win.2 _ pos)
    by_cases pr : (b+1).Prime
    · exact swap _ pr (by omega) (by omega)
    by_cases nextPr : (b+2).Prime
    · exact swap _ nextPr (by omega) (by omega)
    by_cases nextPow : IsPrimePow (b+2)
    · have ex := consecutive_powers power nextPow pr nextPr
      have seven : b=7 := by omega
      subst b
      have pmin := previous 6 (by decide) (by decide) (show IsPrimePow (6+1) from Nat.Prime.isPrimePow (by decide))
      rw [show switch 6=942 by decide] at pmin
      have ep : IsPrimePow e := (isPrimePow_nat_iff _).mpr ⟨q,k,hq,hk,rfl⟩
      have n6 : e≠6 := fun yes => (by decide : ¬IsPrimePow 6) (yes ▸ ep)
      change 9<2*e at half
      have dq : q∣e := dvd_pow_self _ hk.ne'
      have hval : h=360 ∨ h=504 := by
        rw [show L (7+2)=2520 by decide] at prod'
        rcases (show e=5 ∨ e=7 by omega) with eq|eq
        · rw [eq] at dq
          have five := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp dq).resolve_left hq.ne_one
          rw [five] at prod'; omega
        · rw [eq] at dq
          have seven := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp dq).resolve_left hq.ne_one
          rw [seven] at prod'; omega
      exact (exceptional hp pmin hs hval).not_ge (win.2 _ (by decide))
    · have stable : L (b+1)=L (b+2) := by
        by_contra ne
        exact nextPow ((change_iff_prime_power (by omega : 0<b+1)).mp ne)
      have covered : b+2∣L b := by
        have last : b+2∣L (b+1) := by
          rw [stable]
          exact member_dvd (mem_Icc.mpr ⟨by omega,le_rfl⟩)
        have mul : L (b+1)∣(b+1)*L b := lcm_succ_dvd.mpr ⟨dvd_mul_left _ _,dvd_mul_right _ _⟩
        exact (show ((b+1)+1).Coprime (b+1) by simp).dvd_of_dvd_mul_left (last.trans mul)
      have better := covered_index_beats hp short hb hs lock bound covered skip win.1
        (show h∣L (b+2) from ⟨q,prod'⟩) (mem_Icc.mpr ⟨epos,old⟩) absent active
      exact better.not_ge (win.2 _ (Nat.lcmUpto_pos _))
  · have two := hp.two_le
    have nofour : p≠4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ hp)
    rcases (show p=2 ∨ p=3 by omega) with rfl|rfl
    · rw [small_first_misses.1.1]; exact one_dvd _
    · rw [small_first_misses.2.1] at win ⊢
      have eq := ((small_post_miss s).2 hs h).mp win
      rw [eq]; decide

def choices (m : ℕ) : Finset ℕ := {L (m-1),L m,(L (m-1)).lcm (m+1),L (m+1)}

private theorem generated {B h r : ℕ} (hb : 0<B) (hh : 0<h) (hr : 0<r) (div : h∣L B)
    (keep : ∀ d∈Icc 1 B, d∣h → d∣r) : h∣r := by
  apply (Nat.factorization_le_iff_dvd hh.ne' hr.ne').mp
  intro q
  by_cases prime : q.Prime
  · have power := (Nat.factorization_le_iff_dvd hh.ne' (Nat.lcmUpto_ne_zero _)).mpr div q
    rw [Nat.factorization_lcmUpto B prime] at power
    have bound := (Nat.pow_le_pow_right prime.pos power).trans (Nat.pow_log_le_self q hb.ne')
    apply (prime.pow_dvd_iff_le_factorization hr.ne').mp
    exact keep _ (mem_Icc.mpr ⟨pow_pos prime.pos _,bound⟩)
      ((prime.pow_dvd_iff_le_factorization hh.ne').mpr le_rfl)
  · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

/-- Throughout the next band there are at most four candidates, obtained by adjoining
any subset of the two newest indices to the previously winning LCM. -/
theorem four_candidates {p h s : ℕ} (hp : p.Prime) (hs : s≤p)
    (win : Wins p (p*(firstMiss p+1)+s) h) : h∈choices (firstMiss p) := by
  have base := retains_prefix hp hs win
  have om := one_omission hp s hs h win
  obtain ⟨b,eq,_,_,_,_,_⟩ := first_miss_all_primes hp
  rw [eq] at base om ⊢
  simp only [Nat.add_sub_cancel] at base om
  rcases om with old|⟨div,_⟩
  · simp [choices,old]
  have make {r : ℕ} (rh : r∣h) (ar : L b∣r)
      (first : b+1∣h → b+1∣r) (second : b+2∣h → b+2∣r) : h=r := by
    apply Nat.dvd_antisymm _ rh
    apply generated (B:=b+2) (by omega) win.1 (Nat.pos_of_dvd_of_pos rh win.1) div
    intro d hd dv
    obtain ⟨pos,le⟩ := mem_Icc.mp hd
    by_cases left : d=b+1
    · exact left ▸ first (left ▸ dv)
    by_cases right : d=b+2
    · exact right ▸ second (right ▸ dv)
    exact (member_dvd (mem_Icc.mpr ⟨pos,by omega⟩) : d∣L b).trans ar
  simp only [choices,Nat.add_sub_cancel,mem_insert,mem_singleton]
  have ma := (lcm_succ_dvd.mp (dvd_refl (L (b+1)))).1
  by_cases first : b+1∣h
  · by_cases second : b+2∣h
    · exact Or.inr (Or.inr (Or.inr (Nat.dvd_antisymm div
        (lcm_succ_dvd.mpr ⟨lcm_succ_dvd.mpr ⟨base,first⟩,second⟩))))
    · exact Or.inr (Or.inl (make (lcm_succ_dvd.mpr ⟨base,first⟩) ma
        (fun _ => member_dvd (by simp)) (fun no => False.elim (second no))))
  · by_cases second : b+2∣h
    · exact Or.inr (Or.inr (Or.inl (make (Nat.lcm_dvd base second) (Nat.dvd_lcm_left _ _)
        (fun no => False.elim (first no)) (fun _ => Nat.dvd_lcm_right _ _))))
    · exact Or.inl (make base (dvd_refl _) (fun no => False.elim (first no))
        (fun no => False.elim (second no)))

theorem some_winner {p : ℕ} (hp : p.Prime) (n : ℕ) : ∃ h, Wins p n h := by
  let S := Icc 1 (n*n+1)
  have mem : 1∈S := by simp [S]
  obtain ⟨h,hh,best⟩ := S.exists_max_image (fun t => T p t n) ⟨1,mem⟩
  refine ⟨h,(mem_Icc.mp hh).1,fun k hk => ?_⟩
  by_cases inside : k≤n*n+1
  · exact best k (mem_Icc.mpr ⟨hk,inside⟩)
  have zero : T p k n=0 := by
    rw [T,ParabolaLines.exact_count]
    apply sum_eq_zero
    intro z hz
    have prod := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hz).1).1
    apply Nat.sub_eq_zero_of_le
    by_contra! lt
    have ub := Nat.le_mul_of_pos_left k hp.pos
    rw [←prod] at ub
    have x : z.1<n := by omega
    have y : z.2<n := by omega
    have small := (Nat.mul_le_mul_left z.1 y.le).trans_lt (Nat.mul_lt_mul_of_pos_right x (by omega : 0<n))
    omega
  rw [zero]; exact Nat.zero_le _

/-- Comparing the four scores gives exactly the global winner set, including all ties. -/
theorem four_scores_iff {p h s : ℕ} (hp : p.Prime) (hs : s≤p) :
    Wins p (p*(firstMiss p+1)+s) h ↔ h∈choices (firstMiss p) ∧
      ∀ k∈choices (firstMiss p), T p k (p*(firstMiss p+1)+s) ≤ T p h (p*(firstMiss p+1)+s) := by
  have pos {r m : ℕ} (hr : r∈choices m) : 0<r := by
    simp only [choices,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> first | exact Nat.lcmUpto_pos _ | exact Nat.lcm_pos (Nat.lcmUpto_pos _) (by omega)
  constructor
  · exact fun w => ⟨four_candidates hp hs w,fun _ hk => w.2 _ (pos hk)⟩
  · rintro ⟨hc,best⟩
    obtain ⟨w,hw⟩ := some_winner hp (p*(firstMiss p+1)+s)
    exact ⟨pos hc,fun k hk => (hw.2 k hk).trans (best w (four_candidates hp hs hw))⟩

end PrimeEnvelope
