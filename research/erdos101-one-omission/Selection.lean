import FourCandidates

namespace PrimeEnvelope
open Finset

def finalists (m : ℕ) : Finset ℕ := {L (m-1),L m,(L (m-1)).lcm (m+1)}

private theorem switch_le_cost (b : ℕ) : switch b≤cost (L (b+1)) (b+1) := by
  have eq : cost (L (b+1)) (b+1) = cost (L (b+1)) b + L (b+1)/(b+1) := by
    simp [cost,Finset.sum_Icc_succ_top]
  rw [eq,switch,Nat.add_comm (L (b+1)/(b+1))]
  exact Nat.add_le_add_right (Nat.sub_le _ _) _

private theorem no_double_jump {p m s : ℕ} (hp : p.Prime) (short : m+1<p) (hm : 0<m)
    (hs : s≤p) (budget : p≤cost (L m) m) (jump : L m≠L (m+1)) :
    ¬Wins p (p*(m+1)+s) (L (m+1)) := by
  let X := L m
  let C := L (m+1)
  let N := p*(m+1)+s
  obtain ⟨dv,last⟩ := lcm_succ_dvd.mp (dvd_refl (L (m+1)))
  have step : X<C := lt_of_le_of_ne (Nat.le_of_dvd (Nat.lcmUpto_pos _) dv) jump
  have cpos : 0<C := Nat.lcmUpto_pos _
  have xpos : 0<X := Nat.lcmUpto_pos _
  have twice : 2*X≤C := by
    obtain ⟨q,eq⟩ := dv
    change C=X*q at eq
    have qbig : 2≤q := by by_contra! low; interval_cases q <;> simp_all
    rw [eq,Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ qbig
  have doubleCost : 2*cost X m≤cost C m := by
    rw [cost,cost,Finset.mul_sum]
    apply sum_le_sum
    intro d hd
    have dvd : d∣X := member_dvd hd
    have eq : 2*(X/d)*d=2*X := by rw [Nat.mul_assoc,Nat.div_mul_cancel dvd]
    exact (Nat.le_div_iff_mul_le (mem_Icc.mp hd).1).mpr (eq.le.trans twice)
  have cap : N≤p*(m+1+1) := by dsimp [N]; rw [Nat.mul_succ p (m+1)]; omega
  have cx := cop_of_div hp short dv
  have cc := cop_of_div hp short (dvd_refl (L (m+1)))
  intro win
  have best := win.2 X xpos
  change T p X N≤T p C N at best
  rw [exact_at hp xpos cx cap,exact_at hp cpos cc cap,window_succ p X,window_succ p C] at best
  have topterm : term p C N (m+1)=s-C/(m+1) := by simp [C,N,term,last,Nat.add_sub_add_left]
  have nz : 0<C/(m+1) := Nat.div_pos (Nat.le_of_dvd cpos last) (by omega)
  by_cases active : 0<term p C N (m+1)
  · have low : C/(m+1)<s := by rw [topterm] at active; omega
    have small : C≤s*(m+1) := by
      have mul := Nat.mul_le_mul_right (m+1) low.le
      rwa [Nat.div_mul_cancel last] at mul
    have fitC (d : ℕ) (hd : d∈Icc 1 m) : p*d+C/d≤N := by
      have hd' : d∈Icc 1 (m+1) := mem_Icc.mpr ⟨(mem_Icc.mp hd).1,by have := (mem_Icc.mp hd).2; omega⟩
      have fitsS := fits small hd'
      obtain ⟨u,eq⟩ := Nat.exists_eq_add_of_le hs
      have extra := Nat.mul_le_mul_left u (mem_Icc.mp hd').2
      dsimp [N]
      rw [eq,Nat.add_mul,Nat.add_mul]
      rw [Nat.mul_succ s (m+1)] at fitsS
      omega
    have saved : window p C N m+cost C m=window p X N m+cost X m := by
      rw [window,cost,window,cost,←sum_add_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro d hd
      have dc : d∣C := (member_dvd hd).trans dv
      have good := fitC d hd
      have less : X/d≤C/d := Nat.div_le_div_right step.le
      simp only [term,if_pos dc,if_pos (show d∣X from member_dvd hd)]
      omega
    change p≤cost X m at budget
    have loss : s-C/(m+1)<s := Nat.sub_lt (by omega) nz
    rw [topterm] at best
    omega
  · have zero := Nat.eq_zero_of_not_pos active
    rw [zero,add_zero] at best
    have scorepos : 0<T p C N := by
      apply lt_of_lt_of_le _ (win.2 1 (by decide))
      rw [T,FactorSwap.prime_lift (by decide) hp hp.one_lt]
      simp only [Nat.divisors_one,Finset.sum_singleton,Nat.mul_one,Nat.div_one]
      change 0<p*(m+1)+s-(p+1)
      rw [Nat.mul_succ]
      have := Nat.le_mul_of_pos_right p hm
      have := hp.two_le
      omega
    rw [exact_at hp cpos cc cap,window_succ,zero,add_zero] at scorepos
    obtain ⟨d,hd,positive⟩ := (sum_pos_iff_of_nonneg (s:=Icc 1 m) (f:=term p C N)
      (fun _ _ => Nat.zero_le _)).mp scorepos
    have strict : window p C N m<window p X N m := by
      apply sum_lt_sum
      · intro t ht
        simp only [term,if_pos (show t∣C from (member_dvd ht).trans dv),if_pos (show t∣X from member_dvd ht)]
        exact Nat.sub_le_sub_left (Nat.add_le_add_left (Nat.div_le_div_right step.le) _) _
      · refine ⟨d,hd,?_⟩
        have dx : d∣X := member_dvd hd
        have dc : d∣C := dx.trans dv
        have less : X/d<C/d := by
          by_contra! bad
          have same := Nat.mul_le_mul_right d bad
          rw [Nat.div_mul_cancel dc,Nat.div_mul_cancel dx] at same
          omega
        simp only [term,if_pos dx,if_pos dc] at positive ⊢
        omega
    omega

/-- The simultaneous adoption of two new prime powers always loses. Three
cofactors suffice; if the second index is not a prime power there are only two. -/
theorem three_candidates {p h s : ℕ} (hp : p.Prime) (hs : s≤p)
    (win : Wins p (p*(firstMiss p+1)+s) h) : h∈finalists (firstMiss p) := by
  have four := four_candidates hp hs win
  simp only [choices,mem_insert,mem_singleton] at four
  simp only [finalists,mem_insert,mem_singleton]
  rcases four with old|one|two|both
  · exact Or.inl old
  · exact Or.inr (Or.inl one)
  · exact Or.inr (Or.inr two)
  by_cases same : L (firstMiss p)=L (firstMiss p+1)
  · exact Or.inr (Or.inl (both.trans same.symm))
  by_cases big : 5≤p
  · obtain ⟨b,eq,pos,short,_,_,_⟩ := post_miss_setup hp big
    obtain ⟨a,eqa,_,_,limit,_,_⟩ := first_miss_all_primes hp
    have ab : a=b := by omega
    subst a
    rw [eq] at win both same
    rw [both] at win
    exact False.elim (no_double_jump hp short (by omega) hs
      (limit.trans (switch_le_cost b)) same win)
  · have two := hp.two_le
    have nofour : p≠4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ hp)
    rcases (show p=2 ∨ p=3 by omega) with rfl|rfl
    · rw [small_first_misses.1.1] at win ⊢
      exact Or.inl (((small_post_miss s).1 hs h).mp win)
    · rw [small_first_misses.2.1] at win ⊢
      exact Or.inl (((small_post_miss s).2 hs h).mp win)

/-- Exact reduction including ties for every prime and every sample size in the band. -/
theorem three_scores_iff {p h s : ℕ} (hp : p.Prime) (hs : s≤p) :
    Wins p (p*(firstMiss p+1)+s) h ↔ h∈finalists (firstMiss p) ∧
      ∀ k∈finalists (firstMiss p), T p k (p*(firstMiss p+1)+s) ≤ T p h (p*(firstMiss p+1)+s) := by
  have pos {r m : ℕ} (hr : r∈finalists m) : 0<r := by
    simp only [finalists,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl <;> first | exact Nat.lcmUpto_pos _ | exact Nat.lcm_pos (Nat.lcmUpto_pos _) (by omega)
  constructor
  · exact fun w => ⟨three_candidates hp hs w,fun _ hk => w.2 _ (pos hk)⟩
  · rintro ⟨hc,best⟩
    obtain ⟨w,hw⟩ := some_winner hp (p*(firstMiss p+1)+s)
    exact ⟨pos hc,fun k hk => (hw.2 k hk).trans (best w (three_candidates hp hs hw))⟩

private def raw (p h n B : ℕ) : ℤ := ∑ d ∈ Icc 1 B,
  (if d∣h then (n:ℤ)-(p*d+h/d:ℕ) else 0)

private theorem raw_le (p h n B : ℕ) : raw p h n B ≤ (window p h n B:ℤ) := by
  rw [window,Nat.cast_sum]
  apply sum_le_sum
  intro d _
  by_cases div : d∣h
  · simp only [term,if_pos div]; omega
  · simp [term,div]

private theorem raw_eq {p h n B : ℕ} (fit : ∀ d∈Icc 1 B, d∣h → p*d+h/d≤n) :
    raw p h n B = (window p h n B:ℤ) := by
  rw [window,Nat.cast_sum]
  apply sum_congr rfl
  intro d hd
  by_cases div : d∣h
  · simp [term,div,Nat.cast_sub (fit d hd div)]
  · simp [term,div]

private theorem raw_succ (p h n b : ℕ) : raw p h n (b+1) = raw p h n b +
    (if b+1∣h then (n:ℤ)-(p*(b+1)+h/(b+1):ℕ) else 0) := by
  simp [raw,Finset.sum_Icc_succ_top]

private def idealZ (p n b : ℕ) := ∑ d ∈ Icc 1 b, ((n:ℤ)-(p*d:ℕ))

private theorem raw_full {p h n b : ℕ} (dvd : L b∣h) :
    raw p h n b = idealZ p n b - (cost h b:ℤ) := by
  rw [raw,idealZ,cost,Nat.cast_sum,←Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  simp [lcm_dvd.mp dvd d hd]
  ring

def bypass (b : ℕ) := (L b).lcm (b+2)
def bypassDelay (b : ℕ) := bypass b/(b+2)+(cost (bypass b) b-cost (L b) b)

/-- When the next index is also a prime power, two explicit integer delays specify
every winner throughout the band. The cheaper delay chooses which new index to adopt. -/
theorem double_switch {p b s h : ℕ} (hp : p.Prime) (big : 5≤p) (miss : firstMiss p=b+1)
    (jump : IsPrimePow (b+2)) (hs : s≤p) :
    Wins p (p*(b+2)+s) h ↔
      (h=L b ∧ s≤switch b-p ∧ s≤bypassDelay b) ∨
      (h=L (b+1) ∧ switch b-p≤s ∧ switch b-p≤bypassDelay b) ∨
      (h=bypass b ∧ bypassDelay b≤s ∧ bypassDelay b≤switch b-p) := by
  obtain ⟨a,eq,_,_,power,delay,_,_⟩ := exact_first_miss hp big
  have ab : a=b := by omega
  subst a
  obtain ⟨a,eq',hb,short,bound,_,_⟩ := post_miss_setup hp big
  have ab : a=b := by omega
  subst a
  let A := L b
  let X := L (b+1)
  let Y := bypass b
  let N := p*(b+2)+s
  let B := b+2
  have ax : A∣X := (lcm_succ_dvd.mp (dvd_refl _)).1
  have ay : A∣Y := Nat.dvd_lcm_left _ _
  have mx : b+1∣X := member_dvd (by simp)
  have byy : b+2∣Y := Nat.dvd_lcm_right _ _
  have ma : ¬b+1∣A := fun yes => ((change_iff_prime_power hb).mpr power)
    (Nat.dvd_antisymm ax (lcm_succ_dvd.mpr ⟨dvd_refl _,yes⟩))
  have bx : ¬b+2∣X := fun yes => ((change_iff_prime_power (by omega : 0<b+1)).mpr jump)
    (Nat.dvd_antisymm ((lcm_succ_dvd.mp (dvd_refl _)).1) (lcm_succ_dvd.mpr ⟨dvd_refl _,yes⟩))
  have ba : ¬b+2∣A := fun yes => bx (yes.trans ax)
  have my : ¬b+1∣Y := fun yes => ma ((show (b+1).Coprime ((b+1)+1) by simp).dvd_of_dvd_mul_right
    (yes.trans (show Y∣A*(b+2) from Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))))
  let F : Finset ℕ := {A,X,Y}
  have memF (w : ℕ) (W : Wins p N w) : w∈F := by
    have C := three_candidates (h:=w) hp hs (by rw [miss]; exact W)
    simpa only [miss,finalists,Nat.add_sub_cancel,F,A,X,Y,bypass] using C
  have divs {r : ℕ} (hr : r∈F) : 0<r ∧ r∣L B := by
    have xc : X∣L B := (lcm_succ_dvd.mp (dvd_refl _)).1
    have ac := ax.trans xc
    simp only [F,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact ⟨Nat.lcmUpto_pos _,ac⟩
    · exact ⟨Nat.lcmUpto_pos _,xc⟩
    · exact ⟨Nat.lcm_pos (Nat.lcmUpto_pos _) (by omega),Nat.lcm_dvd ac (member_dvd (by simp [B]))⟩
  have cap : N≤p*(B+1) := by dsimp [N,B]; rw [Nat.mul_succ p (b+2)]; omega
  have actual {r : ℕ} (hr : r∈F) := exact_at hp (divs hr).1 (cop_of_div hp short (divs hr).2) cap
  have low {r : ℕ} (hr : r∈F) : raw p r N B ≤ (T p r N:ℤ) := by rw [actual hr]; exact raw_le ..
  have tight {r : ℕ} (win : Wins p N r) : raw p r N B = (T p r N:ℤ) := by
    have hr := memF r win
    rw [actual hr]
    apply raw_eq
    intro d hd vd
    by_cases old : r=A
    · subst r
      have less : d≤b := by
        have := (mem_Icc.mp hd).2
        dsimp [B] at this
        by_contra! no
        rcases (show d=b+1 ∨ d=b+2 by omega) with eq|eq
        · exact ma (eq ▸ vd)
        · exact ba (eq ▸ vd)
      have good := fits bound (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,less⟩)
      have st : p*(b+1)≤N := (Nat.mul_le_mul_left p (by omega : b+1≤b+2)).trans (Nat.le_add_right _ _)
      exact good.trans st
    · have om := one_omission hp s hs r (by rw [miss]; exact win)
      rw [miss,Nat.add_sub_cancel] at om
      have few := (om.resolve_left old).2
      have absent : ∃ t∈Icc 1 B, ¬t∣r := by
        simp only [F,mem_insert,mem_singleton] at hr
        rcases hr.resolve_left old with rfl|rfl
        · exact ⟨b+2,by simp [B],bx⟩
        · exact ⟨b+1,by simp [B],my⟩
      obtain ⟨t,ht,no⟩ := absent
      have zero : t∈inactive p r N B := mem_filter.mpr ⟨ht,by simp [term,no]⟩
      by_contra! large
      have dz : d∈inactive p r N B := mem_filter.mpr ⟨hd,by simp [term,vd, Nat.sub_eq_zero_of_le large.le]⟩
      exact no ((Finset.card_le_one.mp few d dz t zero) ▸ vd)
  have test : Wins p N h ↔ h∈F ∧ ∀ r∈F, raw p r N B ≤ raw p h N B := by
    constructor
    · intro wh
      refine ⟨memF h wh,fun r hr => ?_⟩
      rw [tight wh]
      exact (low hr).trans (by exact_mod_cast wh.2 r (divs hr).1)
    · rintro ⟨hh,comp⟩
      obtain ⟨w,ww⟩ := some_winner hp N
      refine ⟨(divs hh).1,fun k hk => (ww.2 k hk).trans ?_⟩
      have selected := (comp w (memF w ww)).trans (low hh)
      rw [tight ww] at selected
      exact_mod_cast selected
  let J := idealZ p N b
  have aScore : raw p A N B=J-cost A b := by
    rw [show B=(b+1)+1 by rfl,raw_succ,raw_succ,if_neg ma,if_neg ba,raw_full (dvd_refl _)]
    simp [J,A]
  have xScore : raw p X N B=J-cost X b+(p:ℤ)+s-(X/(b+1):ℕ) := by
    rw [show B=(b+1)+1 by rfl,raw_succ,raw_succ,if_pos mx,if_neg bx,raw_full ax]
    simp [N,J, Nat.cast_add,Nat.cast_mul]; ring
  have yScore : raw p Y N B=J-cost Y b+s-(Y/(b+2):ℕ) := by
    rw [show B=(b+1)+1 by rfl,raw_succ,raw_succ,if_neg my,if_pos byy,raw_full ay]
    simp [N,J, Nat.cast_add,Nat.cast_mul]; ring
  have monotone {r : ℕ} (dv : A∣r) (pr : 0<r) : cost A b≤cost r b := by
    apply sum_le_sum; intro _ _; exact Nat.div_le_div_right (Nat.le_of_dvd pr dv)
  have tx : switch b + cost A b = X/(b+1) + cost X b := by
    exact Nat.add_assoc .. |>.trans (congrArg (X/(b+1)+·) (Nat.sub_add_cancel (monotone ax (Nat.lcmUpto_pos _))))
  have ty : bypassDelay b + cost A b = Y/(b+2) + cost Y b := by
    exact Nat.add_assoc .. |>.trans (congrArg (Y/(b+2)+·) (Nat.sub_add_cancel
      (monotone ay (Nat.lcm_pos (Nat.lcmUpto_pos _) (by omega)))))
  have exactTest : Wins p N h ↔ (h=A ∨ h=X ∨ h=Y) ∧
      raw p A N B≤raw p h N B ∧ raw p X N B≤raw p h N B ∧ raw p Y N B≤raw p h N B := by
    rw [test]
    refine and_congr (by simp [F]) ⟨fun all => ⟨all _ (by simp [F]),all _ (by simp [F]),all _ (by simp [F])⟩,?_⟩
    rintro ⟨a,x,y⟩ r hr
    simp only [F,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl <;> assumption
  change Wins p N h ↔ (h=A ∧ _) ∨ (h=X ∧ _) ∨ (h=Y ∧ _)
  rw [exactTest]
  have AX : A≠X := fun eq => ma (eq ▸ mx)
  have AY : A≠Y := fun eq => ba (eq ▸ byy)
  have XY : X≠Y := fun eq => bx (eq ▸ byy)
  have dx : (switch b-p:ℕ)+p=switch b := Nat.sub_add_cancel delay.le
  have lineX : raw p X N B + ((switch b-p:ℕ):ℤ) = raw p A N B + (s:ℤ) := by
    rw [xScore,aScore]; omega
  have lineY : raw p Y N B + (bypassDelay b:ℤ) = raw p A N B + (s:ℤ) := by
    rw [yScore,aScore]; omega
  by_cases a : h=A
  · rw [a]; simp only [AX,AY,true_and,false_and,or_false,le_refl]; omega
  by_cases x : h=X
  · rw [x]; simp only [AX.symm,XY,true_and,false_and,false_or,or_false,le_refl]; omega
  by_cases y : h=Y
  · rw [y]
    simp only [AY.symm,XY.symm,true_and,false_and,false_or,or_true,le_refl]
    have yA : raw p A N B ≤ raw p Y N B ↔ bypassDelay b≤s :=
      (show ∀ (a y : ℤ) (j t : ℕ), y+j=a+t → (a≤y ↔ j≤t) by omega) _ _ _ _ lineY
    have yX : raw p X N B ≤ raw p Y N B ↔ bypassDelay b≤switch b-p :=
      (show ∀ (a x y : ℤ) (i j t : ℕ), x+i=a+t → y+j=a+t → (x≤y ↔ j ≤ i) by omega)
        _ _ _ _ _ _ lineX lineY
    rw [yA,yX,and_true]
  · simp [a,x,y]

/-- Sharp three-cofactor example. The challenger changes at p=780 within the
same first-miss class, and the earlier of the delays determines the tie sample. -/
theorem seven_band {p h s : ℕ} (hp : p.Prime) (lo : 112<p) (hi : p<942) (hs : s≤p) :
    firstMiss p=7 ∧ (Wins p (p*8+s) h ↔
      (h=60 ∧ s≤942-p ∧ s≤162) ∨ (h=420 ∧ 942-p≤s ∧ 942-p≤162) ∨
      (h=120 ∧ 162≤s ∧ 162≤942-p)) := by
  obtain ⟨b,eq,_,_,_,threshold,prior,_⟩ := exact_first_miss hp (by omega)
  have upper : b≤6 := by
    by_contra! later
    have lt := prior 6 (by decide) later (Nat.Prime.isPrimePow (by decide))
    rw [show switch 6=942 by decide] at lt
    omega
  have b6 : b=6 := by
    by_contra ne
    have small : ∀ a : Fin 6, switch a.val≤112 := by decide
    have := small ⟨b,by omega⟩
    change switch b≤112 at this
    omega
  subst b
  refine ⟨eq,?_⟩
  have result := double_switch (b:=6) (h:=h) hp (by omega) eq (by decide) hs
  simpa only [show L 6=60 by decide,show L (6+1)=420 by decide,show bypass 6=120 by decide,
    show switch 6=942 by decide,show bypassDelay 6=162 by decide] using result

end PrimeEnvelope
