import CyclicPairs
import CyclicReturn

/-!
A lower bound for Fonollosa's unique multiset-sum conjecture.
The anchored rigidity, separated-face and cyclic-return lemmas are due to
Javi Soto. The argument below charges returns of combined length four or five.
The README pins the imported development. Research contribution by npnelson.
-/

namespace FonollosaResearch
open Finset
open OMA.CyclicSurplus
open private OMA.CyclicSurplus.bit OMA.CyclicSurplus.bit_size OMA.CyclicSurplus.bit_sum
  OMA.CyclicSurplus.squarefree OMA.CyclicSurplus.masks_injective
  OMA.CyclicSurplus.density OMA.CyclicSurplus.reduced_sum from CyclicSurplus

variable {α G : Type*} [Fintype α] [DecidableEq α] [AddCommGroup G]

private abbrev value (g : α → G) (X : Finset α) := ∑ j ∈ X, g j

/-- The two equalities may differ by one in length. The unused copy of
the pivot is precisely what permits the extra unit. -/
private lemma crossing (g : α → G) (valid : OMA.WeightedModulus.Valid 1 (fun _ => 1) g)
    (U V W Z : Finset α) (uv : Disjoint U V) (wz : Disjoint W Z)
    (budget : W.card + V.card ≤ U.card + Z.card + 1)
    (mass : value g W + value g V = value g U + value g Z)
    (ne : (U,V) ≠ (W,Z)) : (U ∩ Z).Nonempty := by
  classical
  by_contra empty
  have apart := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp empty)
  let c (j : α) := OMA.CyclicSurplus.bit W j + OMA.CyclicSurplus.bit V j
  have len : (∑ j, c j) ≤ (U ∪ Z).card + 1 := by
    simpa [c, sum_add_distrib, OMA.CyclicSurplus.bit_size, card_union_of_disjoint apart] using budget
  have hit : (∑ j, c j • g j) = value g (U ∪ Z) := by
    simpa only [c, add_nsmul, sum_add_distrib, OMA.CyclicSurplus.bit_sum, value, sum_union apart] using mass
  have counts := OMA.CyclicSurplus.squarefree g valid (U ∪ Z) c len hit
  have same (j : α) : (j ∈ U ↔ j ∈ W) ∧ (j ∈ V ↔ j ∈ Z) := by
    have eq := congrFun counts j
    have du : j ∈ U → j ∉ V := fun hj => disjoint_left.mp uv hj
    have dw : j ∈ W → j ∉ Z := fun hj => disjoint_left.mp wz hj
    have da : j ∈ U → j ∉ Z := fun hj => disjoint_left.mp apart hj
    simp only [c, OMA.CyclicSurplus.bit, mem_union] at eq
    by_cases a : j ∈ U <;> by_cases b : j ∈ V <;>
      by_cases d : j ∈ W <;> by_cases e : j ∈ Z <;> simp_all
  exact ne (Prod.ext (Finset.ext fun j => (same j).1) (Finset.ext fun j => (same j).2))

omit [Fintype α] in
private lemma face_count {I : Type*} [DecidableEq I] (S : Finset α) (K : Finset I)
    (pos neg : I → Finset α) (boxes : Finset (Finset α))
    (inside : ∀ p ∈ K, pos p ⊆ S ∧ neg p ⊆ S)
    (dis : ∀ p ∈ K, Disjoint (pos p) (neg p))
    (cover : ∀ B ∈ boxes, ∃ p ∈ K, pos p ⊆ B ∧ B ⊆ S \ neg p) :
    (boxes.card : ℝ) ≤ 2^S.card * ∑ p ∈ K, OMA.CyclicSurplus.density (pos p) (neg p) := by
  classical
  let face (p : I) := Icc (pos p) (S \ neg p)
  have covered : boxes ⊆ K.biUnion face := by
    intro B hb
    obtain ⟨p, hp, lo, hi⟩ := cover B hb
    exact mem_biUnion.mpr ⟨p, hp, mem_Icc.mpr ⟨lo, hi⟩⟩
  have size (p : I) (hp : p ∈ K) :
      ((face p).card : ℝ) = 2^S.card * OMA.CyclicSurplus.density (pos p) (neg p) := by
    obtain ⟨hs, ht⟩ := inside p hp
    have sub : pos p ⊆ S \ neg p :=
      fun j hj => mem_sdiff.mpr ⟨hs hj, disjoint_left.mp (dis p hp) hj⟩
    have dim := card_le_card (union_subset hs ht)
    rw [card_union_of_disjoint (dis p hp)] at dim
    change ((Icc (pos p) (S \ neg p)).card : ℝ) = _
    rw [card_Icc_finset sub, card_sdiff_of_subset ht]
    have exp : S.card - (neg p).card - (pos p).card + ((pos p).card + (neg p).card) = S.card := by omega
    simp only [Nat.cast_pow, Nat.cast_ofNat, OMA.CyclicSurplus.density, one_div, inv_pow]
    apply (eq_div_iff (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0))).mpr
    rw [← pow_add, exp]
  have estimate := (card_le_card covered).trans card_biUnion_le
  have realEstimate : (boxes.card : ℝ) ≤ ∑ p ∈ K, ((face p).card : ℝ) := by exact_mod_cast estimate
  rw [sum_congr rfl size, ← mul_sum] at realEstimate
  exact realEstimate

/-- Count each (2,2) return twice and each (2,3) or (3,2) return once.
The extra copy of i on a (3,2) return is erased before measuring its face. -/
private lemma short_count (g : α → G) (valid : OMA.WeightedModulus.Valid 1 (fun _ => 1) g)
    (i : α) (four : (4 : ℕ) • g i ≠ 0) (S : Finset α) (omitI : i ∉ S)
    (boxes heavy : Finset (Finset α)) (subHeavy : heavy ⊆ boxes)
    (witness : ∀ B ∈ boxes, B ⊆ S ∧ ∃ M T : Finset α,
      (M = B ∨ M = insert i B) ∧ T ⊆ S ∧ T.card ≤ M.card ∧ M.card ≤ T.card+1 ∧
      (i ∈ M → M.card = T.card) ∧ (B ∈ heavy → i ∉ M ∧ M.card = T.card) ∧
      value g T = 2 • g i + value g M) :
    4 * (boxes.card + heavy.card) ≤ 3 * 2 ^ S.card := by
  classical
  let ok (p : Finset α × Finset α) :=
    p.1 ⊆ insert i S ∧ p.2 ⊆ S ∧ Disjoint p.1 p.2 ∧
    p.2.card ≤ p.1.card ∧ p.1.card ≤ p.2.card+1 ∧ (i ∈ p.1 → p.1.card = p.2.card) ∧
    value g p.2 = 2 • g i + value g p.1
  let K := univ.filter ok
  have info (p) : p ∈ K ↔ ok p := by simp [K]
  let pos (p : Finset α × Finset α) := p.1.erase i
  let neg (p : Finset α × Finset α) := p.2
  have inside : ∀ p ∈ K, pos p ⊆ S ∧ neg p ⊆ S := by
    intro p hp
    obtain ⟨a,b,_⟩ := (info p).mp hp
    exact ⟨fun j hj => (mem_insert.mp (a (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1, b⟩
  have dis : ∀ p ∈ K, Disjoint (pos p) (neg p) := by
    intro p hp
    exact ((info p).mp hp).2.2.1.mono_left (erase_subset ..)
  have proper : ∀ p ∈ K, (pos p ∪ neg p).Nonempty := by
    intro p hp
    obtain ⟨a,b,d,lo,hi,tag,mass⟩ := (info p).mp hp
    by_contra no
    simp only [pos,neg,not_nonempty_iff_eq_empty, union_eq_empty] at no
    have sub : p.1 ⊆ {i} := by
      intro j hj
      by_contra h
      have bad : j ∈ p.1.erase i := mem_erase.mpr ⟨by simpa using h,hj⟩
      simp [no.1] at bad
    rcases subset_singleton_iff.mp sub with e | e
    · have z : (2:ℕ) • g i = 0 := by simpa [value, e, no.2] using mass.symm
      exact four (by rw [show (4:ℕ)=2*2 by decide, mul_smul, z, smul_zero])
    · have impossible := tag (e ▸ mem_singleton_self i)
      simp [e,no.2] at impossible
  have cross : ∀ p ∈ K, ∀ q ∈ K, p ≠ q → (pos p ∩ neg q).Nonempty := by
    intro p hp q hq ne
    obtain ⟨_,_,dp,lp,hp',_,ep⟩ := (info p).mp hp
    obtain ⟨_,sq,dq,lq,hq',_,eq⟩ := (info q).mp hq
    obtain ⟨j,hj⟩ := crossing g valid p.1 p.2 q.1 q.2 dp dq (by omega)
      (by rw [ep,eq]; abel) ne
    obtain ⟨jp,jq⟩ := mem_inter.mp hj
    exact ⟨j,mem_inter.mpr ⟨mem_erase.mpr ⟨fun e => omitI (e ▸ sq jq), jp⟩, jq⟩⟩
  have cover (B) (hb : B ∈ boxes) : ∃ p ∈ K, pos p ⊆ B ∧ B ⊆ S \ neg p ∧
      (B ∈ heavy → i ∉ p.1 ∧ p.1.card = p.2.card) := by
    obtain ⟨bs,M,T,choice,ts,lo,hi,tag,heavyTag,mass⟩ := witness B hb
    let p : Finset α × Finset α := (M \ T, T \ M)
    have ms : M ⊆ insert i S := by rcases choice with rfl|rfl; exact bs.trans (subset_insert ..); exact insert_subset_insert i bs
    have cm := card_sdiff_add_card_inter M T
    have ct := card_sdiff_add_card_inter T M
    rw [inter_comm T M] at ct
    refine ⟨p,(info p).mpr ⟨sdiff_subset.trans ms, sdiff_subset.trans ts,
      disjoint_sdiff_self_left.mono_right sdiff_subset, by dsimp [p]; omega, by dsimp [p]; omega,
      fun mem => card_sdiff_comm (tag (mem_sdiff.mp mem).1), ?_⟩,?_,?_,?_⟩
    · apply add_right_cancel (b:=value g (M ∩ T))
      change value g (T \ M) + _ = (2 • g i + value g (M \ T)) + _
      rw [add_assoc, OMA.CyclicSurplus.reduced_sum g M T, inter_comm M T, OMA.CyclicSurplus.reduced_sum g T M]
      exact mass
    · intro j hj
      obtain ⟨ne,mem⟩ := mem_erase.mp hj
      have jm : j ∈ M := (mem_sdiff.mp mem).1
      rcases choice with rfl|rfl
      · exact jm
      · exact (mem_insert.mp jm).resolve_left ne
    · intro j hj
      have jm : j ∈ M := by rcases choice with rfl|rfl; exact hj; exact mem_insert_of_mem hj
      exact mem_sdiff.mpr ⟨bs hj, fun hit => (mem_sdiff.mp hit).2 jm⟩
    · intro hB
      obtain ⟨absent,eq⟩ := heavyTag hB
      exact ⟨fun hit => absent (mem_sdiff.mp hit).1, card_sdiff_comm eq⟩
  have estimate := face_count S K pos neg boxes inside dis (by
    intro B hb
    obtain ⟨p,hp,a,b,_⟩ := cover B hb
    exact ⟨p,hp,a,b⟩)
  rcases heavy.eq_empty_or_nonempty with empty | existsB
  · have half := separated_half S K pos neg inside dis proper cross
    have bound := mul_le_mul_of_nonneg_left half (by positivity : (0:ℝ) ≤ 2^S.card)
    have small : 2*boxes.card ≤ 2^S.card := by
      exact_mod_cast (show (2:ℝ)*boxes.card ≤ 2^S.card by linarith)
    rw [empty,card_empty,add_zero]
    omega
  obtain ⟨B,hB⟩ := existsB
  obtain ⟨r,hr,_,_,special⟩ := cover B (subHeavy hB)
  obtain ⟨absent,eqCard⟩ := special hB
  have equalSize : (pos r).card = (neg r).card := by
    simpa [pos,neg,erase_eq_of_notMem absent] using eqCard
  have bothR : (pos r).Nonempty ∧ (neg r).Nonempty := by
    have h := proper r hr
    rw [union_nonempty] at h
    simp only [←card_pos] at h ⊢
    omega
  have both : ∀ p ∈ K, (pos p).Nonempty ∧ (neg p).Nonempty := by
    intro p hp
    by_cases same : p = r
    · exact same ▸ bothR
    exact ⟨(cross p hp r hr same).mono inter_subset_left,
      (cross r hr p hp (Ne.symm same)).mono inter_subset_right⟩
  have singleton (p) (hp : p ∈ K) (a b : α) (u : pos p = {a}) (v : neg p = {b}) :
      g b = 2 • g i + g a := by
    obtain ⟨_,_,_,_,_,tag,mass⟩ := (info p).mp hp
    change p.1.erase i = {a} at u
    change p.2 = {b} at v
    have absent : i ∉ p.1 := by
      intro present
      have cut := card_erase_add_one present
      have eq := tag present
      rw [u,card_singleton] at cut
      rw [v,card_singleton] at eq
      omega
    rw [erase_eq_of_notMem absent] at u
    simpa [value,u,v] using mass
  have joint := OMA.CyclicPairs.joint S K pos neg inside dis cross both (by
    intro p hp q hq a b pu pv qu qv
    have forward := singleton p hp a b pu pv
    have backward := singleton q hq b a qu qv
    apply four
    have cancel : (2:ℕ) • g i + 2 • g i + g a = 0 + g a := by
      rw [add_assoc,←forward,←backward,zero_add]
    simpa only [←add_nsmul] using add_right_cancel cancel)
  change (∑ p ∈ K, OMA.CyclicSurplus.density (pos p) (neg p)) ≤ 3/8 at joint
  have scale := mul_le_mul_of_nonneg_left joint (by positivity : (0:ℝ) ≤ 2^S.card)
  have small : 8*boxes.card ≤ 3*2^S.card := by
    exact_mod_cast (show (8:ℝ)*boxes.card ≤ 3*2^S.card by linarith)
  have := card_le_card subHeavy
  omega

/-- A single difference with nonzero quadruple suffices, even in a
noncyclic finite abelian group. The index type contains the nonpivot labels. -/
theorem return_bound_of_four_nsmul_ne_zero [Fintype G] [DecidableEq G] (g : α → G)
    (valid : OMA.WeightedModulus.Valid 1 (fun _ => 1) g)
    (i : α) (four : (4 : ℕ) • g i ≠ 0) :
    21 * 2 ^ ((univ : Finset α).erase i).card ≤ 8 * Fintype.card G := by
  classical
  let S := (univ : Finset α).erase i
  let Q := S.powerset
  let D := Q.image (value g)
  have inj := OMA.CyclicSurplus.masks_injective g valid
  let ptr (B : Q) : D := ⟨value g B.val, mem_image_of_mem _ B.property⟩
  have bij : Function.Bijective ptr := by
    refine ⟨fun _ _ eq => Subtype.ext (inj (congrArg Subtype.val eq)), ?_⟩
    intro z
    obtain ⟨B,hB,eq⟩ := mem_image.mp z.property
    exact ⟨⟨B,hB⟩, Subtype.ext eq⟩
  let e := Equiv.ofBijective ptr bij
  have non : Q.Nonempty := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨step,perm,pos,move,_,packed⟩ := OMA.CyclicReturn.packing D (g i) (non.image _)
  let next := (e.trans perm).trans e.symm
  let gap (B : Q) := step (e B)
  have valNext (B : Q) : value g (next B).val = value g B.val + gap B • g i := by
    have h : e (next B) = perm (e B) := by simp [next]
    exact (congrArg Subtype.val h).trans (move _)
  have total : (∑ B, gap B) ≤ Fintype.card G := by
    simpa only [gap,e.sum_comp] using packed
  have missing (B : Q) : i ∉ B.val := fun hi =>
    (notMem_erase i univ) ((mem_powerset.mp B.property) hi)
  have bounds (B : Q) : 2 ≤ gap B ∧ (next B).val.card + 2 ≤ gap B + B.val.card := by
    have positive := pos (e B)
    change 0 < gap B at positive
    have eq := valNext B
    constructor
    · by_contra! small
      have one : gap B = 1 := by omega
      have same : value g (insert i B.val) = value g (next B).val := by
        rw [eq, one, one_smul, add_comm]
        exact sum_insert (missing B)
      have contra := inj same
      exact missing (next B) (contra ▸ mem_insert_self i B.val)
    · by_contra! small
      let c (j : α) := OMA.CyclicSurplus.bit B.val j + gap B * OMA.CyclicSurplus.bit {i} j
      have len : (∑ j,c j) ≤ (next B).val.card+1 := by
        simp only [c,sum_add_distrib,←mul_sum,OMA.CyclicSurplus.bit_size,card_singleton,mul_one]
        omega
      have hit : (∑ j,c j • g j) = value g (next B).val := by
        simp only [c,add_nsmul,sum_add_distrib,←smul_smul,OMA.CyclicSurplus.bit_sum,←smul_sum]
        simpa only [OMA.CyclicSurplus.bit_sum,sum_singleton,value] using eq.symm
      have contra := congrFun (OMA.CyclicSurplus.squarefree g valid (next B).val c len hit) i
      simp [c,OMA.CyclicSurplus.bit,missing] at contra
      omega
  let good := (univ : Finset Q).filter (fun B =>
    2 * gap B + B.val.card ≤ (next B).val.card + 5)
  let heavy := (univ : Finset Q).filter (fun B =>
    2 * gap B + B.val.card ≤ (next B).val.card + 4)
  let boxes := good.image Subtype.val
  let heavyBoxes := heavy.image Subtype.val
  have subset : heavy ⊆ good := by
    intro B hb
    have h := (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have marked (X : Q) (hx : X.val ∈ heavyBoxes) :
      2 * gap X + X.val.card ≤ (next X).val.card + 4 := by
    obtain ⟨Y,hY,e⟩ := mem_image.mp hx
    obtain rfl : Y = X := Subtype.ext e
    exact (mem_filter.mp hY).2
  have countBoxes := short_count g valid i four S (notMem_erase i univ) boxes heavyBoxes
      (image_subset_image subset) (by
    intro B hb
    obtain ⟨X, hx, rfl⟩ := mem_image.mp hb
    have upper := (mem_filter.mp hx).2
    obtain ⟨lower, lowShift⟩ := bounds X
    have eq := valNext X
    refine ⟨mem_powerset.mp X.property,?_⟩
    rcases (show gap X = 2 ∨ gap X = 3 by omega) with two | three
    · refine ⟨X.val,(next X).val,.inl rfl,mem_powerset.mp (next X).property,by omega,by omega,
        fun hi => (missing X hi).elim,fun hx => ⟨missing X,by have := marked X hx; omega⟩,?_⟩
      rw [eq,two,add_comm]
    · refine ⟨insert i X.val,(next X).val,.inr rfl,mem_powerset.mp (next X).property,?_,?_,?_,?_,?_⟩
      · rw [card_insert_of_notMem (missing X)]; omega
      · rw [card_insert_of_notMem (missing X)]; omega
      · intro _; rw [card_insert_of_notMem (missing X)]; omega
      · intro hh; have := marked X hh; omega
      · rw [eq,three,show (3:ℕ) • g i = 2 • g i + g i by rw [succ_nsmul]]
        change _ = 2 • g i + ∑ j ∈ insert i X.val, g j
        rw [sum_insert (missing X)]
        abel)
  have count' : 4*(good.card+heavy.card) ≤ 3*2^S.card := by
    simpa only [boxes,heavyBoxes,card_image_of_injective _ Subtype.val_injective] using countBoxes
  have charge (B : Q) : 6 + (next B).val.card ≤
      2 * gap B + B.val.card + (if B ∈ good then 1 else 0) + (if B ∈ heavy then 1 else 0) := by
    obtain ⟨lo, hi⟩ := bounds B
    simp only [good,heavy,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have cost := sum_le_sum (s:=univ) (fun B _ => charge B)
  have equivSum : (∑ B : Q, (next B).val.card) = ∑ B : Q, B.val.card :=
    next.sum_comp (fun B : Q => B.val.card)
  simp only [sum_add_distrib, ← mul_sum, equivSum, sum_const, card_univ, smul_eq_mul,
    sum_ite_mem, univ_inter,mul_one] at cost
  have count : Fintype.card Q = 2 ^ S.card := (Fintype.card_coe _).trans (card_powerset _)
  change 21 * 2 ^ S.card ≤ 8 * Fintype.card G
  omega

/-- If a pair differs by an element of order three, each coset of its
subgroup contains at most one subset sum of the remaining labels. -/
theorem packing_of_order_three [Fintype G] (g : α → G)
    (valid : OMA.WeightedModulus.Valid 1 (fun _ => 1) g) (i : α)
    (three : (3:ℕ) • g i = 0) :
    3 * 2^((univ : Finset α).erase i).card ≤ Fintype.card G := by
  classical
  let S := (univ : Finset α).erase i
  let Q := S.powerset
  have inj := OMA.CyclicSurplus.masks_injective g valid
  have missing (B : Q) : i ∉ B.val := fun hi => notMem_erase i univ (mem_powerset.mp B.property hi)
  have one (B T : Q) : value g B.val + g i ≠ value g T.val := by
    intro eq
    have e : value g (insert i B.val) = value g T.val := by
      simpa only [value,sum_insert (missing B),add_comm] using eq
    exact missing T (inj e ▸ mem_insert_self i B.val)
  have two (B T : Q) : value g B.val + (2:ℕ) • g i ≠ value g T.val := by
    intro eq
    apply one T B
    rw [←eq,add_assoc,←succ_nsmul,three,add_zero]
  let code (p : Fin 3 × Q) := value g p.2.val + p.1.val • g i
  have ordered (a b : Fin 3) (B T : Q) (lt : a.val < b.val)
      (eq : code (a,B) = code (b,T)) : False := by
    have e : value g B.val = value g T.val + (b.val-a.val) • g i := by
      apply add_right_cancel (b:=a.val • g i)
      rw [add_assoc,←add_nsmul,Nat.sub_add_cancel lt.le]
      exact eq
    rcases (show b.val-a.val=1 ∨ b.val-a.val=2 by have := b.isLt; omega) with d|d
    · rw [d,one_smul] at e
      exact one T B e.symm
    · rw [d] at e
      exact two T B e.symm
  have injective : Function.Injective code := by
    rintro ⟨a,B⟩ ⟨b,T⟩ eq
    rcases lt_trichotomy a.val b.val with lt|same|gt
    · exact (ordered a b B T lt eq).elim
    · obtain rfl : a=b := Fin.ext same
      have h : value g B.val = value g T.val := add_right_cancel (show
        value g B.val + a.val • g i = value g T.val + a.val • g i from eq)
      exact Prod.ext rfl (Subtype.ext (inj h))
    · exact (ordered b a T B gt eq.symm).elim
  have count := Fintype.card_le_of_injective code injective
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Q,card_powerset,S] using count

private lemma four_torsion_five : ∀ z : ZMod 5, (4:ℕ) • z = 0 → z = 0 := by decide

/-- For n ≥ 3, every valid cyclic set occupies a modulus at least 21/16
times the elementary abelian-group lower bound. -/
theorem modulus_twenty_one_sixteen {n N : ℕ} (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : A.card = n) (valid : Arxiv.«2607.08366».IsValidMod A) :
    21 * 2^(n-1) ≤ 16*N := by
  classical
  by_contra! failure
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨p,hp⟩ := A.card_pos.mp (by omega)
  let B := A.erase p
  let g (j : B) := j.val-p
  have anchored : OMA.WeightedModulus.Valid 1 (fun _ : B => 1) g := normalize_residues A p hp valid
  have bc : Fintype.card B = n-1 := by
    rw [Fintype.card_coe]
    exact (card_erase_of_mem hp).trans (by rw [hcard])
  have generator : ∃ i, (4:ℕ) • g i ≠ 0 := by
    by_contra! killed
    let T := (univ : Finset (ZMod N)).filter fun z => (4:ℕ) • z = 0
    let f (X : Finset B) : T := ⟨value g X, mem_filter.mpr
      ⟨mem_univ _, by simp only [value,smul_sum,killed,sum_const_zero]⟩⟩
    have inj : Function.Injective f := fun _ _ eq => OMA.CyclicSurplus.masks_injective g anchored (congrArg Subtype.val eq)
    have lo := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_finset,Fintype.card_coe] at lo
    have up : T.card ≤ 4 := IsAddCyclic.card_nsmul_eq_zero_le (by decide : 0 < 4)
    by_cases large : 4 ≤ n
    · have big : (2:ℕ)^3 ≤ 2^B.card := Nat.pow_le_pow_right (by decide) (by
        rw [← Fintype.card_coe, bc]; omega)
      omega
    have three : n = 3 := by omega
    have old := modulus_lower hn hN A hcard valid
    rw [three] at old failure bc
    norm_num at old failure bc
    have five : N = 5 := by omega
    subst N
    have subset : T ⊆ {0} := fun z hz => mem_singleton.mpr (four_torsion_five z (mem_filter.mp hz).2)
    have cardT := card_le_card subset
    rw [card_singleton] at cardT
    rw [bc] at lo
    omega
  obtain ⟨i,hi⟩ := generator
  have bound := return_bound_of_four_nsmul_ne_zero g anchored i hi
  rw [card_erase_of_mem (mem_univ i),card_univ,bc,ZMod.card] at bound
  have power : 2^(n-1) = 2^(n-1-1)*2 := by rw [← Nat.pow_succ]; congr 1; omega
  rw [power] at failure
  omega

end FonollosaResearch
