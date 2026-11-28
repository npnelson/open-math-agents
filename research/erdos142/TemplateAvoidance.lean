import ExtremalProgressions

/-! Resilience of interval progression-free extremal numbers under deletion. -/

namespace Erdos142.FlatScales

open Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- Translate an extremizer of the shorter interval and delete its intersection
with an arbitrary forbidden set. Each point in it spoils at most |T| shifts. -/
theorem translate_avoiding {k M H : ℕ} (hk : 1<k) (hh : 0<H) (fit : H≤M)
    (T : Finset ℕ) : ∃ B : Finset ℕ, B ⊆ Icc 1 M ∧ (B : Set ℕ).IsAPOfLengthFree k ∧
      Disjoint B T ∧ H*r k (M-H) ≤ H*B.card+T.card*r k (M-H) := by
  obtain ⟨F,inside,free,card⟩ := exists_maximizer hk (M-H)
  let bad (i : ℕ) := F.filter (fun x => x+i ∈ T)
  have per (x : ℕ) : ((range H).filter (fun i => x+i ∈ T)).card ≤ T.card :=
    card_le_card_of_injOn (fun i => x+i) (fun i hi => (mem_filter.mp hi).2)
      (fun _ _ _ _ eq => Nat.add_left_cancel eq)
  have total : (∑ i ∈ range H, (bad i).card) ≤ T.card*F.card := by
    simp only [bad,card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ F, T.card := sum_le_sum (fun x _ => by simpa only [card_filter] using per x)
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨i,hi,least⟩ := (range H).exists_min_image (fun i => (bad i).card) ⟨0,mem_range.mpr hh⟩
  have cost : H*(bad i).card ≤ T.card*F.card := by
    apply le_trans _ total
    simpa using sum_le_sum (s:=range H) (fun j hj => least j hj)
  let G := F \ bad i
  let B := G.image (fun x => x+i)
  have mem {z : ℕ} (hz : z ∈ B) : ∃ x ∈ F, z=x+i ∧ z ∉ T := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨xf,good⟩ := mem_sdiff.mp hx
    exact ⟨x,xf,rfl,fun ht => good (mem_filter.mpr ⟨xf,ht⟩)⟩
  refine ⟨B,?_,?_,disjoint_left.mpr (fun _ hz => (mem hz).choose_spec.2.2),?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl,_⟩ := mem hz
    have bd := mem_Icc.mp (inside hx)
    have ih := mem_range.mp hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,ap⟩
    obtain ⟨x,_,eq,_⟩ := mem (by simpa using ap 0 (by omega) : a ∈ B)
    apply (apFree_iff hk).mp free ⟨x,d,hd,?_⟩
    intro j hj
    obtain ⟨y,hy,e,_⟩ := mem (ap j hj)
    have : y=x+j*d := by omega
    exact this ▸ hy
  · have bc : B.card=G.card := card_image_of_injective _ (fun _ _ => Nat.add_right_cancel)
    have gc : G.card+(bad i).card=F.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    rw [card,bc]
    nlinarith only [congrArg (H*·) gc,cost]

/-- Finite deletion estimate. A three-free digit palette of size p makes the
lost end interval at most one p-th of the original extremal number. -/
theorem resilient_interval {k M H s p : ℕ} (hk : 3≤k) (hs : 0<s) (hh : 0<H)
    (space : 2*s*H≤M) (palette : p≤r 3 s) (T : Finset ℕ) (small : p*T.card≤H) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 M ∧ (B : Set ℕ).IsAPOfLengthFree k ∧ Disjoint B T ∧
      p*r k M ≤ p*B.card+2*r k M := by
  have fit : H≤M := (Nat.le_mul_of_pos_left H (by positivity : 0<2*s)).trans space
  have hk' : 1<k := by omega
  obtain ⟨B,inside,free,disj,sz⟩ := translate_avoiding hk' hh fit T
  refine ⟨B,inside,free,disj,?_⟩
  have tail := (Nat.mul_le_mul_right (r k H) palette).trans
    (PhaseExtraction.mixed_palette_product hk hs space)
  have subadd := r_add_le hk' (M-H) H
  rw [Nat.sub_add_cancel fit] at subadd
  have mono := r_mono hk' (Nat.sub_le M H)
  have good : p*r k (M-H) ≤ p*B.card+r k (M-H) := by
    have h : H*(p*r k (M-H)) ≤ H*(p*B.card+r k (M-H)) := by
      nlinarith only [Nat.mul_le_mul_left p sz,Nat.mul_le_mul_right (r k (M-H)) small]
    exact Nat.le_of_mul_le_mul_left h hh
  nlinarith only [Nat.mul_le_mul_left p subadd,tail,good,mono]

private lemma digit_count (j : ℕ) : 2^j ≤ r 3 (4^j) := by
  have base (n : ℕ) (hn : 1≤n) (small : n≤2) : n≤r 3 n := by
    have free : ((Icc 1 n : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
      apply (apFree_iff (by decide)).mpr
      rintro ⟨x,d,hd,terms⟩
      have lo := (mem_Icc.mp (terms 0 (by decide))).1
      have hi := (mem_Icc.mp (terms 2 (by decide))).2
      omega
    simpa using card_le_r (Subset.rfl : Icc 1 n ⊆ Icc 1 n) free
  induction j with
  | zero => simpa using base 1 (by decide) (by decide)
  | succ j ih =>
    have prod := PhaseExtraction.mixed_palette_product (ℓ:=3) (k:=2) (t:=4^j) (m:=4^(j+1))
      (by decide) (by decide) (by rw [pow_succ]; omega)
    rw [pow_succ']
    exact (Nat.mul_le_mul (base 2 (by decide) (by decide)) ih).trans prod

/-- At every sufficiently large length, deleting at most a fraction 1/(2*8^j)
costs at most a fraction 2/2^j of the extremal number, uniformly for k≥3. -/
theorem deletion_modulus {k M : ℕ} (hk : 3≤k) (j : ℕ) (T : Finset ℕ)
    (large : 2*8^j ≤ M) (sparse : 2*8^j*T.card ≤ M) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 M ∧ (B : Set ℕ).IsAPOfLengthFree k ∧ Disjoint B T ∧
      2^j*r k M ≤ 2^j*B.card+2*r k M := by
  let s := 4^j
  let H := M/(2*s)
  have pos : 0<2*s := by dsimp [s]; positivity
  have eq : 2*s*2^j=2*8^j := by dsimp [s]; rw [Nat.mul_assoc,← Nat.mul_pow]
  rw [← eq] at large sparse
  have hh : 0<H := Nat.div_pos
    ((Nat.le_mul_of_pos_right (2*s) (show 0<2^j by positivity)).trans large) pos
  have fit : 2*s*H≤M := by simpa [H,Nat.mul_comm] using Nat.div_mul_le_self M (2*s)
  apply resilient_interval hk (by dsimp [s]; positivity) hh fit (digit_count j)
  apply (Nat.le_div_iff_mul_le pos).mpr
  nlinarith only [sparse]

/-- Translates of a single extremizer give a finite multicover of the shorter
interval. Every point lies in exactly the same number of free sets. -/
theorem interval_multicover {k : ℕ} (hk : 1<k) (M N : ℕ) :
    ∃ S : ℕ → Finset ℕ, (∀ t, S t ⊆ Icc 1 M ∧ ((S t : Finset ℕ) : Set ℕ).IsAPOfLengthFree k) ∧
      ∀ x ∈ Icc 1 M, ((range (N+M)).filter (fun t => x ∈ S t)).card = r k N := by
  classical
  obtain ⟨A,inside,free,card⟩ := exists_maximizer hk N
  let S (t : ℕ) := (Icc 1 M).filter (fun x => ∃ a ∈ A, x+t=a+M)
  refine ⟨S,?_,?_⟩
  · intro t
    refine ⟨filter_subset _ _,(apFree_iff hk).mpr ?_⟩
    rintro ⟨x,d,hd,ap⟩
    obtain ⟨a,_,eq⟩ := (mem_filter.mp (ap 0 (by omega))).2
    simp only [zero_mul,add_zero] at eq
    apply (apFree_iff hk).mp free ⟨a,d,hd,?_⟩
    intro i hi
    obtain ⟨z,hz,e⟩ := (mem_filter.mp (ap i hi)).2
    have : z=a+i*d := by omega
    exact this ▸ hz
  · intro x hx
    have bounds := mem_Icc.mp hx
    have eq : (range (N+M)).filter (fun t => x ∈ S t) = A.image (fun a => M-x+a) := by
      ext t
      constructor
      · intro ht
        obtain ⟨a,ha,e⟩ := (mem_filter.mp (mem_filter.mp ht).2).2
        exact mem_image.mpr ⟨a,ha,by omega⟩
      · intro ht
        obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
        have bd := mem_Icc.mp (inside ha)
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),mem_filter.mpr ⟨hx,a,ha,by omega⟩⟩
    rw [eq,card_image_of_injective _ (fun _ _ => Nat.add_left_cancel),card]

/-- One member of the multicover captures at least this share of any host.
The host may be given after the cover has been chosen. -/
theorem host_extraction {k M N : ℕ} (hk : 1<k) (hm : 0<M) {T : Finset ℕ} (sub : T ⊆ Icc 1 M) :
    ∃ B ⊆ T, (B : Set ℕ).IsAPOfLengthFree k ∧ T.card*r k N ≤ (N+M)*B.card := by
  classical
  obtain ⟨S,free,cover⟩ := interval_multicover hk M N
  let F (t : ℕ) := T.filter (fun x => x ∈ S t)
  have count : (∑ t ∈ range (N+M), (F t).card) = T.card*r k N := by
    simp only [F,card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _x ∈ T, r k N := sum_congr rfl (fun x hx => by simpa only [card_filter] using cover x (sub hx))
      _ = _ := by simp
  obtain ⟨t,_,best⟩ := (range (N+M)).exists_max_image (fun t => (F t).card)
    ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨F t,filter_subset _ _,?_,?_⟩
  · apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,ap⟩
    apply (apFree_iff hk).mp (free t).2 ⟨a,d,hd,?_⟩
    intro j hj; exact (mem_filter.mp (ap j hj)).2
  · rw [← count]
    simpa using sum_le_sum (s:=range (N+M)) (fun i hi => best i hi)

/-- Every host, of any density, retains its proportional share of the local
extremal number up to the flatness and boundary factors. -/
theorem flat_host_extraction {k q M : ℕ} {ε : ℝ} (hk : 1<k) (hq : 0<q) (hm : 0<M)
    (flat : loss k (q*M) ≤ loss k M+ε) {T : Finset ℕ} (sub : T ⊆ Icc 1 M) :
    ∃ B ⊆ T, (B : Set ℕ).IsAPOfLengthFree k ∧
      (1-ε)*q*r k M*T.card ≤ ((q:ℝ)+1)*M*B.card := by
  obtain ⟨B,inside,free,size⟩ := host_extraction (N:=q*M) hk hm sub
  refine ⟨B,inside,free,?_⟩
  have s : (T.card:ℝ)*r k (q*M) ≤ ((q:ℝ)*M+M)*B.card := by exact_mod_cast size
  have mass := flat_mass hk hq hm flat
  nlinarith only [mul_le_mul_of_nonneg_left mass (show (0:ℝ)≤T.card by positivity),s]

end Erdos142.FlatScales
