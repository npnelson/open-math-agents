import BinaryPrefix
import AffineDoubling

/-! Packing along an affine binary path. Coin splitting and the squarefree
replacement rule are from Javi Soto's BinaryPrefix and AffineDoubling. -/
namespace FonollosaResearch.PathPacking
open Finset
open private OMA.BinaryPrefix.weight OMA.BinaryPrefix.bounded OMA.BinaryPrefix.digits
  OMA.BinaryPrefix.fill OMA.BinaryPrefix.low OMA.BinaryPrefix.sum_bits from BinaryPrefix
open private OMA.AffineDoubling.replace from AffineDoubling

private abbrev weight := OMA.BinaryPrefix.weight
private abbrev bounded := OMA.BinaryPrefix.bounded

private lemma upper_bits (p L v : ℕ) (h : p+1 ≤ L) (gap : v+1 < 2^p) :
    ∃ w, bounded L w ∧ weight w + 2^(p+1) = 2^L+v ∧ w.length+2 ≤ L := by
  induction L,h using Nat.le_induction with
  | base =>
    obtain ⟨w,bd,val,_,small⟩ := OMA.BinaryPrefix.digits p v (by omega)
    exact ⟨w,fun j hj => (bd j hj).trans_le (by omega),by change weight w=v at val; omega,
      by have := small gap; omega⟩
  | succ l _ ih =>
    obtain ⟨w,bd,val,sz⟩ := ih
    refine ⟨l::w,?_,?_,?_⟩
    · intro j mem
      rcases List.mem_cons.mp mem with rfl|hj
      · omega
      · exact (bd j hj).trans_le (by omega)
    · change 2^l + weight w + _ = 2^(l+1) + _
      rw [pow_succ]; omega
    · simpa using (show w.length+1+2 ≤ l+1 by omega)

/-- A short positive displacement is paid for in either direction when the
exterior masks have equal sizes. -/
private lemma equal_coins (L p k : ℕ) (pLt : p<L) (hL : 2≤L)
    (high : L<2^p*2) (hk : 0<k) (bound : k<2^L-2^p) :
    ∃ w, bounded L w ∧ w.length=L ∧
      (weight w+k=2^L-1 ∨ weight w=2^L-1+k) := by
  let r := 2^L-1-k
  have rEq : r+k=2^L-1 := by dsimp [r]; omega
  have rLow : 2^p≤r := by dsimp [r]; omega
  have rLt : r<2^L := by omega
  by_cases fit : L≤r
  · obtain ⟨w,bd,val,len,_⟩ := OMA.BinaryPrefix.digits L r rLt
    obtain ⟨u,bu,vu,lu⟩ := OMA.BinaryPrefix.fill L L w bd len (val ▸ fit)
    exact ⟨u,bu,lu,.inl (by change weight u=weight w at vu; change weight w=r at val; omega)⟩
  · let v := 2*2^p-2-r
    have gap : v+1<2^p := by dsimp [v]; have := Nat.one_le_two_pow (n:=p); omega
    have ev : v+r+2=2*2^p := by dsimp [v]; omega
    obtain ⟨w,bd,val,sz⟩ := upper_bits p L v (by omega) gap
    let u := (L-1)::(L-1)::w
    have bu : bounded L u := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · omega
      rcases List.mem_cons.mp hj with rfl|hj
      · omega
      exact bd j hj
    have big : 2^L = 2^(L-1)*2 := by rw [←pow_succ]; congr 1; omega
    have vu : weight u = 2^L-1+k := by
      change 2^(L-1)+(2^(L-1)+weight w)=_
      rw [pow_succ] at val
      omega
    have length : u.length≤L := by change w.length+1+1≤L; omega
    have sufficient : L≤weight u := by have := Nat.lt_two_pow_self (n:=L); omega
    obtain ⟨t,bt,vt,lt⟩ := OMA.BinaryPrefix.fill L L u bu length sufficient
    exact ⟨t,bt,lt,.inr (vt.trans vu)⟩

private lemma centered_replacement {N : ℕ} {A : Finset (ZMod N)}
    (valid : Arxiv.«2607.08366».IsValidMod A) {p : ZMod N} (hp : p ∈ A)
    (F : Finset (ZMod N)) (sub : F ⊆ A) (m : Multiset (ZMod N))
    (inside : ∀ x ∈ m, x ∈ A) (size : m.card ≤ F.card)
    (equal : (m.map (fun x => x-p)).sum = ∑ x ∈ F, (x-p)) :
    m + Multiset.replicate (F.card-m.card) p = F.val := by
  classical
  have shift (t : Multiset (ZMod N)) :
      (t.map (fun x => x-p)).sum + t.card • p = t.sum := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons x t ih =>
      simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,succ_nsmul]
      rw [← ih]; abel
  apply OMA.AffineDoubling.replace valid F sub
  · intro x hx
    rcases Multiset.mem_add.mp hx with hm|hr
    · exact inside x hm
    · exact (Multiset.eq_of_mem_replicate hr) ▸ hp
  · rw [Multiset.card_add,Multiset.card_replicate]; omega
  · rw [Multiset.sum_add, Multiset.sum_replicate, ← shift m, equal, add_assoc, ← add_nsmul,
      Nat.add_sub_of_le size]
    change (Multiset.map (fun x => x-p) F.val).sum + F.val.card • p =
      (Multiset.map id F.val).sum
    simpa only [Multiset.map_id] using shift F.val

private lemma start_injective {N : ℕ} {A : Finset (ZMod N)}
    (valid : Arxiv.«2607.08366».IsValidMod A) {p : ZMod N} (hp : p ∈ A)
    (B T : Finset (ZMod N)) (bA : B ⊆ A) (tA : T ⊆ A) (bp : p ∉ B) (tp : p ∉ T)
    (eq : ∑ x ∈ B, (x-p) = ∑ x ∈ T, (x-p)) : B=T := by
  classical
  wlog size : B.card ≤ T.card generalizing B T
  · exact (this T B tA bA tp bp eq.symm (by omega)).symm
  have same := centered_replacement valid hp T tA B.val (fun x hx => bA hx) size eq
  ext z
  by_cases e : z=p
  · subst z; simp [bp,tp]
  · have off : z ∉ Multiset.replicate (T.card-B.val.card) p :=
      fun hz => e (Multiset.eq_of_mem_replicate hz)
    have mem := (congrArg (fun m : Multiset (ZMod N) => z∈m) same).to_iff
    simpa only [Multiset.mem_add, off, or_false, Finset.mem_val] using mem

private def cost (H : ℕ) (w : List ℕ) : ℤ := (weight w : ℤ) - (w.length : ℤ)*H
private def base (L H : ℕ) : ℤ := ((2^L-1 : ℕ) : ℤ) - (L : ℤ)*H

private lemma word_eval {K : Type*} [AddCommGroup K] (y : K) (v : ℕ → K)
    (L H : ℕ) (hv : ∀ j<L, v j = (((2^j : ℕ) : ℤ) - H) • y)
    (w : List ℕ) (bd : bounded L w) : (w.map v).sum = cost H w • y := by
  induction w with
  | nil => simp [cost,weight,OMA.BinaryPrefix.weight]
  | cons j w ih =>
    rw [List.map_cons,List.sum_cons,hv j (bd j (by simp)),ih (fun i hi => bd i (by simp [hi])),
      ← add_zsmul]
    congr 1
    change _ = ((2^j + weight w : ℕ) : ℤ) - ((w.length+1 : ℕ) : ℤ)*H
    unfold cost; push_cast; ring

private lemma row_eval {N : ℕ} {K : Type*} [AddCommGroup K] (y : K) (pin : ℕ → ZMod N)
    (mark : ZMod N → K) (L H : ℕ) (inj : Set.InjOn pin (range L : Finset ℕ))
    (hm : ∀ j<L, mark (pin j) = (((2^j : ℕ) : ℤ) - H) • y) :
    ∑ x ∈ (range L).image pin, mark x = base L H • y := by
  classical
  rw [sum_image inj, sum_congr rfl (fun j hj => hm j (mem_range.mp hj)), ← sum_smul]
  congr 1
  rw [sum_sub_distrib, ← Nat.cast_sum, OMA.BinaryPrefix.sum_bits]
  simp [base]

/-- Every valid set containing a translated binary path packs the standalone
minimum modulus of that path once per exterior subset. -/
theorem modulus {N L : ℕ} (hN : 0<N) (hL : 3≤L) (A : Finset (ZMod N))
    (valid : Arxiv.«2607.08366».IsValidMod A) (u d : ZMod N)
    (distinct : Set.InjOn (fun j : ℕ => u + 2^j • d) (range L : Finset ℕ))
    (inside : ∀ j<L, u + 2^j • d ∈ A) :
    (2^L - 2^(Nat.log 2 L)) * 2^(A.card-L) ≤ N := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  let p := Nat.log 2 L
  let H := 2^p
  have pLt : p<L := Nat.log_lt_self 2 (by omega)
  have hLe : H≤L := Nat.pow_log_le_self 2 (by omega)
  have hHi : L<H*2 := by simpa [H,p,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1<2) L
  let pin (j : ℕ) := u + 2^j • d
  let pivot := pin p
  let C := (range L).image pin
  let E := A \ C
  have cp : pivot ∈ C := mem_image_of_mem pin (mem_range.mpr pLt)
  have ca : C⊆A := by intro x hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hx; exact inside _ (mem_range.mp hj)
  have cardC : C.card=L := (card_image_of_injOn distinct).trans (card_range _)
  let ctr (x : ZMod N) := x-pivot
  have cent (j : ℕ) (_ : j<L) : ctr (pin j) = (((2^j : ℕ):ℤ)-H) • d := by
    dsimp [ctr,pivot,pin,H]; rw [sub_zsmul]; simp; abel
  let mark (x : ZMod N) : ℤ := if h : ∃ j<L, pin j=x then ((2^h.choose : ℕ):ℤ)-H else 0
  have marked (j : ℕ) (hj : j<L) : mark (pin j) = (((2^j : ℕ):ℤ)-H) • (1:ℤ) := by
    have yes : ∃ i<L, pin i=pin j := ⟨j,hj,rfl⟩
    have e := distinct (mem_range.mpr yes.choose_spec.1) (mem_range.mpr hj) yes.choose_spec.2
    simp [mark,yes,e]
  have zeroPivot : mark pivot=0 := by simpa [pivot,H] using marked p pLt
  have exterior (z) (hz : z∈E) : mark z=0 := by
    have no : ¬ ∃ j<L, pin j=z := by
      rintro ⟨j,hj,rfl⟩; exact (mem_sdiff.mp hz).2 (mem_image_of_mem pin (mem_range.mpr hj))
    simp [mark,no]
  let start (S : Finset (ZMod N)) := ∑ x ∈ S, ctr x
  have reject (S T : Finset (ZMod N)) (hs : S⊆E) (ht : T⊆E) (z : ℤ) (nz : z≠0)
      (hit : start S + z • d = start T) (w : List ℕ) (bd : bounded L w)
      (budget : w.length+S.card ≤ L+T.card) (weightEq : cost H w=base L H+z) : False := by
    let word : Multiset (ZMod N) := (w.map pin : List (ZMod N))
    have inC (x) (hx : x∈word) : x∈C := by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact mem_image_of_mem pin (mem_range.mpr (bd j hj))
    have dis : Disjoint C T := disjoint_left.mpr (fun x hx tx => (mem_sdiff.mp (ht tx)).2 hx)
    have eval {K : Type} [AddCommGroup K] (y : K) (f : ZMod N → K)
        (hf : ∀ j<L, f (pin j)=(((2^j : ℕ):ℤ)-H) • y) :
        (word.map f).sum = cost H w • y := by
      change ((w.map pin).map f).sum=_
      rw [List.map_map]; exact word_eval y (f ∘ pin) L H hf w bd
    have wc : word.card = w.length := List.length_map ..
    have same := centered_replacement valid (ca cp) (C∪T) (union_subset ca (ht.trans sdiff_subset))
      (word+S.val) (fun x hx => (Multiset.mem_add.mp hx).elim
        (fun h => ca (inC x h)) (fun h => (mem_sdiff.mp (hs h)).1))
      (by rwa [Multiset.card_add,wc,card_union_of_disjoint dis,cardC]) (by
        change (Multiset.map ctr (word+S.val)).sum = ∑ x ∈ C∪T, ctr x
        rw [Multiset.map_add,Multiset.sum_add,eval d ctr cent,sum_union dis,row_eval d pin ctr L H distinct cent]
        change cost H w • d + start S = base L H • d + start T
        rw [weightEq,add_zsmul,←hit]; abel)
    have shadow := congrArg (fun m : Multiset (ZMod N) => (m.map mark).sum) same
    simp only [Multiset.map_add,Multiset.sum_add,Multiset.map_replicate,Multiset.sum_replicate,
      zeroPivot,smul_zero,add_zero] at shadow
    change (word.map mark).sum + ∑ x ∈ S, mark x = ∑ x ∈ C∪T, mark x at shadow
    rw [eval (1:ℤ) mark marked,sum_union dis,row_eval (1:ℤ) pin mark L H distinct marked,
      sum_eq_zero (fun x hx => exterior x (hs hx)),sum_eq_zero (fun x hx => exterior x (ht hx))] at shadow
    simp at shadow
    omega
  let M := 2^L-H
  let Q := E.powerset
  let code (v : Fin M × Q) := start v.2.val + v.1.val • d
  have apart (a b : Fin M) (S T : Q) (lt : a.val<b.val) (hit : code (a,T)=code (b,S)) : False := by
    let k := b.val-a.val
    have kp : 0<k := by dsimp [k]; omega
    have km : k<2^L-H := by have := b.isLt; change b.val<2^L-H at this; dsimp [k]; omega
    have plus : start S + (k:ℤ) • d = start T := by
      rw [natCast_zsmul]; apply add_right_cancel (b:=a.val • d)
      rw [add_assoc, ← add_nsmul, Nat.sub_add_cancel lt.le]; exact hit.symm
    have minus : start T + (-(k:ℤ)) • d = start S := by rw [neg_zsmul, ←plus]; abel
    have hs := mem_powerset.mp S.property
    have ht := mem_powerset.mp T.property
    have pos : 0<2^L := by positivity
    rcases lt_trichotomy S.val.card T.val.card with small|eq|large
    · obtain ⟨w,bd,wt,len⟩ := OMA.BinaryPrefix.low L (2^L-1+k+H) (by omega)
        (by have := Nat.lt_two_pow_self (n:=L); omega) (by rw [pow_succ]; omega)
      apply reject _ _ hs ht k (by omega) plus w bd (by omega)
      unfold cost base; change weight w=_ at wt; rw [wt,len]; push_cast; ring
    · obtain ⟨w,bd,len,h|h⟩ := equal_coins L p k pLt (by omega) hHi kp km
      · apply reject _ _ ht hs (-k) (by omega) minus w bd (by omega)
        unfold cost base; rw [len,←h]; push_cast; ring
      · apply reject _ _ hs ht k (by omega) plus w bd (by omega)
        unfold cost base; rw [len,h]; push_cast; ring
    · obtain ⟨w,bd,wt,len⟩ := OMA.BinaryPrefix.low L (2^L-1-k+H) (by omega) (by omega)
        (by rw [pow_succ]; omega)
      apply reject _ _ ht hs (-k) (by omega) minus w bd (by omega)
      have ar : 2^L-1-k+H+k=2^L-1+H := by omega
      have casted := congrArg (fun t : ℕ => (t:ℤ)) ar
      change weight w=_ at wt
      unfold cost base; rw [wt,len]; push_cast at casted ⊢; linarith
  have one : Function.Injective code := by
    rintro ⟨a,S⟩ ⟨b,T⟩ hit
    rcases lt_trichotomy a.val b.val with lt|eq|gt
    · exact (apart a b T S lt (by exact hit)).elim
    · obtain rfl : a=b := Fin.ext eq
      have e : start S.val=start T.val := add_right_cancel (b:=a.val • d) hit
      have hs := mem_powerset.mp S.property
      have ht := mem_powerset.mp T.property
      have same := start_injective valid (ca cp) S.val T.val (hs.trans sdiff_subset) (ht.trans sdiff_subset)
        (fun h => (mem_sdiff.mp (hs h)).2 cp) (fun h => (mem_sdiff.mp (ht h)).2 cp) e
      exact Prod.ext rfl (Subtype.ext same)
    · exact (apart b a S T gt hit.symm).elim
  have bound := Fintype.card_le_of_injective code one
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Q,card_powerset,E,
    card_sdiff_of_subset ca,cardC,M,H,p,ZMod.card] using bound

end FonollosaResearch.PathPacking
