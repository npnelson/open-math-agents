import PuncturedPacking

/-! Most enlarged words in a slightly punctured parallel ternary grid still
have unique images. The two progression witnesses admit binary translations
at every small displacement coordinate except a distinguished nonzero one. -/

namespace Erdos142.TernaryRigidity
open Finset
variable {n : ℕ}

private def row (c u : ℤ) : Fin 4 → ℤ := ![0,u,u+u-c,u+u+u-c]

private def Wide (c u width : ℤ) : Prop :=
  ∃ z : ℤ, ∀ j, -1 ≤ z+row c u j ∧ z+row c u j+width ≤ 1

private lemma narrow_digit {c : ℤ} (bd : -4≤c ∧ c≤4) :
    ∃ u : ℤ, (-2≤u ∧ u≤2) ∧ (c≠0 → u≠0) ∧ Wide c u 0 := by
  obtain ⟨lo,hi⟩ := bd
  interval_cases c <;> first
    | exact ⟨-2,by decide,by decide,1,by decide⟩
    | exact ⟨-1,by decide,by decide,0,by decide⟩
    | exact ⟨-1,by decide,by decide,1,by decide⟩
    | exact ⟨0,by decide,by decide,0,by decide⟩
    | exact ⟨1,by decide,by decide,0,by decide⟩
    | exact ⟨1,by decide,by decide,-1,by decide⟩
    | exact ⟨2,by decide,by decide,-1,by decide⟩

private lemma wide_digit {c : ℤ} (lo : -2≤c) (hi : c≤2) :
    ∃ u : ℤ, (-1≤u ∧ u≤1) ∧ Wide c u 1 := by
  interval_cases c <;> first
    | exact ⟨-1,by decide,0,by decide⟩
    | exact ⟨0,by decide,-1,by decide⟩
    | exact ⟨0,by decide,0,by decide⟩
    | exact ⟨1,by decide,-1,by decide⟩

private lemma flat_digit {c : ℤ} (lo : -2≤c) (hi : c≤2) :
    Wide c 0 (if -1≤c ∧ c≤1 then 1 else 0) := by
  interval_cases c <;> first | exact ⟨-1,by decide⟩ | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩

private lemma trim_width {c u a b : ℤ} (fit : Wide c u a) (le : b≤a) : Wide c u b := by
  obtain ⟨z,h⟩ := fit
  exact ⟨z,fun j => ⟨(h j).1,by have := (h j).2; omega⟩⟩

private def encode (x : Fin n → ℤ) (i : Fin n) : Fin 3 := ⟨(x i+1).toNat % 3,Nat.mod_lt _ (by decide)⟩

private lemma decode {x : Fin n → ℤ} (hx : Box 1 x) : ternary (encode x)=x := by
  funext i; have := hx i; simp only [ternary,encode]; omega

private lemma row_value (h v u : Fin n → ℤ) (j : Fin 4) :
    value h (fun i => row (v i) (u i) j)=row (value h v) (value h u) j := by
  fin_cases j
  · exact map_zero _
  · rfl
  · exact (map_sub _ (u+u) v).trans (by rw [map_add]; rfl)
  · exact (map_sub _ (u+u+u) v).trans (by simp only [map_add]; rfl)

private lemma translated_step {A : Set ℤ} {h v u : Fin n → ℤ} {b c : ℤ}
    (hf : FourFree A) (off : c=b+value h v) (H : ℕ)
    (hb : holes A h b≤H) (hc : holes A h c≤H) (T : Finset (Fin n))
    (budget : 4*H<2^T.card) (fit : ∀ i, Wide (v i) (u i) (if i∈T then 1 else 0)) :
    value h u=0 := by
  classical
  choose z hz using fit
  let bump (s : ↥T → Fin 2) (i : Fin n) : ℤ := if hi : i∈T then (s ⟨i,hi⟩).val else 0
  let word (j : Fin 4) (s : ↥T → Fin 2) := z+bump s+(fun i => row (v i) (u i) j)
  have boxed (j s) : Box 1 (word j s) := by
    intro i; have := hz i j
    by_cases hi : i∈T
    · have bd := (s ⟨i,hi⟩).isLt
      simp [word,bump,hi] at this ⊢; omega
    · simpa [word,bump,hi] using this
  have inject (j) : Function.Injective (fun s => encode (word j s)) := by
    intro s t eq
    have same := congrArg ternary eq
    rw [decode (boxed j s),decode (boxed j t)] at same
    funext i; apply Fin.ext
    have e := congrFun same i.val
    simp [word,bump,i.property] at e
    exact e
  let centre (j : Fin 4) := if j.val<2 then b else c
  let bad (j : Fin 4) := univ.filter (fun s => centre j + value h (word j s) ∉ A)
  have cost (j : Fin 4) : (bad j).card≤H := by
    apply le_trans (b:=holes A h (centre j))
    · apply card_le_card_of_injOn (fun s => encode (word j s)) _ (inject j).injOn
      intro s hs
      exact mem_filter.mpr ⟨mem_univ _,by rw [decode (boxed j s)]; exact (mem_filter.mp hs).2⟩
    · dsimp [centre]; split <;> assumption
  have unioncost : (univ.biUnion bad).card≤4*H :=
    card_biUnion_le.trans ((sum_le_sum (fun j _ => cost j)).trans_eq (by simp))
  obtain ⟨s,hs⟩ : ∃ s : ↥T → Fin 2, s∉univ.biUnion bad := by
    by_contra! all
    have cov : univ.biUnion bad=univ := eq_univ_of_forall all
    rw [cov] at unioncost; simp at unioncost; omega
  have hit (j : Fin 4) : centre j+value h (word j s) ∈ A := by
    by_contra no; exact hs (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,no⟩⟩)
  have hits := fun j => hit j
  simp only [word,map_add,row_value] at hits
  apply hf (b+(value h z+value h (bump s))) (value h u)
  · convert hits 0 using 1; simp [centre,row,off]
  · convert hits 1 using 1; simp [centre,row,off]; ring
  · convert hits 2 using 1; simp [centre,row,off]; ring
  · convert hits 3 using 1; simp [centre,row,off]; ring

/-- With H missing words per chart, an enlarged word with k zero digits has
unique image across the whole family whenever 4H < 2^(k-1). -/
theorem protected_injective {A : Set ℤ} {h x y : Fin n → ℤ} {b c : ℤ}
    (hf : FourFree A) (nz : ∀ i, h i≠0) (H : ℕ)
    (hb : holes A h b≤H) (hc : holes A h c≤H) (hx : Box 2 x) (hy : Box 2 y)
    (budget : 4*H<2^((univ.filter (fun i => x i=0)).card-1))
    (eq : b+value h x=c+value h y) : b=c ∧ x=y := by
  classical
  by_cases same : x=y
  · subst y; exact ⟨by omega,rfl⟩
  let v := x-y
  have off : c=b+value h v := by dsimp [v]; rw [map_sub]; omega
  obtain ⟨p,hp⟩ : ∃ p, v p≠0 := by
    by_contra! all
    apply same; funext i; have := all i; change x i-y i=0 at this; omega
  let Z := univ.filter (fun i => x i=0)
  let T := Z.erase p
  have outside : p∉T := notMem_erase _ _
  have enough : 4*H<2^T.card := by
    have sz : Z.card-1≤T.card := by dsimp [T]; rw [card_erase_eq_ite]; split <;> omega
    exact budget.trans_le (Nat.pow_le_pow_right (by decide) sz)
  have bd (i) : -4≤v i ∧ v i≤4 := by
    have := hx i; have := hy i; change -4≤x i-y i ∧ x i-y i≤4; omega
  have small (i) (hi : i∈T) : -2≤v i ∧ v i≤2 := by
    have e : x i=0 := (mem_filter.mp (mem_of_mem_erase hi)).2
    have := hy i; change -2≤x i-y i ∧ x i-y i≤2; omega
  have digit (i) : ∃ u : ℤ, (-2≤u ∧ u≤2) ∧ (i∈T → -1≤u ∧ u≤1) ∧
      (i=p → u≠0) ∧ Wide (v i) u (if i∈T then 1 else 0) := by
    by_cases hi : i∈T
    · obtain ⟨u,bnd,fit⟩ := wide_digit (small i hi).1 (small i hi).2
      exact ⟨u,by omega,fun _ => bnd,by rintro rfl; contradiction,by simpa [hi] using fit⟩
    · obtain ⟨u,bnd,act,fit⟩ := narrow_digit (bd i)
      exact ⟨u,bnd,fun hmem => (hi hmem).elim,by rintro rfl; exact act hp,by simpa [hi] using fit⟩
  choose u bound low active fit using digit
  have zu := translated_step hf off H hb hc T enough fit
  obtain ⟨a,ab,act,first⟩ := narrow_digit (c:=u p) (by have := bound p; omega)
  have an := act (active p rfl)
  -- On this pivot the magnitude is at most two, so a one-coordinate step exists.
  have second (i) : Wide (u i) ((Pi.single p a : Fin n → ℤ) i) (if i∈T then 1 else 0) := by
    by_cases e : i=p
    · subst i; simpa [outside] using first
    · rw [Pi.single_eq_of_ne e]
      apply trim_width (flat_digit (bound i).1 (bound i).2)
      by_cases hi : i∈T
      · simp [hi,low i hi]
      · simp [hi]; split <;> decide
  have off2 : b=b+value h u := by omega
  have bad := translated_step hf off2 H hb hb T enough second
  have one : value h (Pi.single p a)=a*h p := by simp [value,Pi.single_apply,ite_mul]
  exact False.elim ((mul_ne_zero an (nz p)) (one.symm.trans bad))

def zeroCount (w : Fin n → Fin 5) : ℕ := (univ.filter (fun i => w i=2)).card

def protectedWords (n k : ℕ) := univ.filter (fun w : Fin n → Fin 5 => k≤zeroCount w)

/-- A weighted count gives an exponential bound for the discarded enlarged words. -/
theorem protected_count (n k : ℕ) :
    (5^n-(protectedWords n k).card)*2^(n-k)≤9^n := by
  classical
  let D := (univ : Finset (Fin n → Fin 5)) \ protectedWords n k
  let digitWeight (a : Fin 5) : ℕ := if a≠2 then 2 else 1
  have singleWeight : ∑ a, digitWeight a=9 := by decide
  have total : (∑ w : Fin n → Fin 5, ∏ i, digitWeight (w i))=9^n := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Fin 5) => digitWeight a)]
    simp [singleWeight]
  have wt (w : Fin n → Fin 5) : (∏ i, digitWeight (w i))=2^(n-zeroCount w) := by
    have part := card_filter_add_card_filter_not (s:=(univ : Finset (Fin n))) (fun i => w i=2)
    simp only [card_univ,Fintype.card_fin] at part
    change (∏ i, if w i≠2 then 2 else 1)=_
    rw [← prod_filter]; simp only [prod_const]
    dsimp [zeroCount]; congr 1; omega
  have sizeD : D.card=5^n-(protectedWords n k).card := by simp [D,card_sdiff_of_subset (subset_univ _)]
  rw [← sizeD,← total]
  calc
    _ = ∑ _w ∈ D, 2^(n-k) := by simp
    _ ≤ ∑ w ∈ D, ∏ i, digitWeight (w i) := sum_le_sum fun w hw => by
      have mem := (mem_sdiff.mp hw).2
      have miss : ¬ k≤zeroCount w := fun e => mem (mem_filter.mpr ⟨mem_univ _,e⟩)
      rw [wt]; exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)

/-- The surviving enlarged words across all candidate centres pack into one
interval. No properness of the original charts is assumed. -/
theorem protected_packing {A : Set ℤ} {h : Fin n → ℤ} (hf : FourFree A)
    (hp : ∀ i, 0<h i) (B : Finset ℤ) (H k : ℕ)
    (deficit : ∀ b∈B,holes A h b≤H) (budget : 4*H<2^(k-1))
    {l r : ℤ} (bounds : ∀ b∈B,l≤b ∧ b≤r) :
    B.card*(protectedWords n k).card≤(Icc (l-2*∑ i,h i) (r+2*∑ i,h i)).card := by
  classical
  let W := B ×ˢ protectedWords n k
  let f (p : ℤ × (Fin n → Fin 5)) := p.1+value h (digits p.2)
  apply le_trans (b:=(W.image f).card)
  · have inj : Set.InjOn f (W : Set _) := by
      intro p pp q qq eq
      have zeros : (univ.filter (fun i => digits p.2 i=0)).card=zeroCount p.2 := by
        apply congrArg Finset.card
        apply Finset.ext; intro i
        simp only [mem_filter,mem_univ,true_and]
        rw [Fin.ext_iff]
        change ((p.2 i).val : ℤ)-2=0 ↔ (p.2 i).val=2
        omega
      have low : k≤zeroCount p.2 := (mem_filter.mp (mem_product.mp pp).2).2
      have ok : 4*H<2^((univ.filter (fun i => digits p.2 i=0)).card-1) := by
        rw [zeros]; exact budget.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have e := protected_injective hf (fun i => (hp i).ne') H
        (deficit _ (mem_product.mp pp).1) (deficit _ (mem_product.mp qq).1)
        (digits_box p.2) (digits_box q.2) ok eq
      exact Prod.ext e.1 (digits_inj e.2)
    simp [card_image_of_injOn inj,W]
  · apply card_le_card
    intro x hx
    obtain ⟨p,pp,rfl⟩ := mem_image.mp hx
    have := bounds p.1 (mem_product.mp pp).1
    have := value_le (fun i => (hp i).le) (digits_box p.2)
    apply mem_Icc.mpr; dsimp [f]; omega

private lemma occupied_corner {A : Set ℤ} {h : Fin n → ℤ} {b : ℤ} (J : Finset (Fin n))
    (few : holes A h b<3^J.card) (a : Fin 3) :
    ∃ w : Fin n → Fin 3, b+value h (ternary w)∈A ∧ ∀ i∉J, w i=a := by
  classical
  let fill (s : ↥J → Fin 3) (i : Fin n) := if hi : i∈J then s ⟨i,hi⟩ else a
  by_contra! no
  have all (s : ↥J → Fin 3) : b+value h (ternary (fill s))∉A :=
    fun live => by obtain ⟨i,hi,fail⟩ := no _ live; exact fail (by simp [fill,hi])
  have count : (univ : Finset (↥J → Fin 3)).card≤holes A h b := by
    apply card_le_card_of_injOn fill
    · exact fun s _ => mem_filter.mpr ⟨mem_univ _,all s⟩
    · intro s _ t _ e; funext i; simpa [fill,i.property] using congrFun e i.val
  simp at count; omega

/-- Varying the digits on J ensures occupied words near each opposite corner.
Taking the smallest directions bounds the boundary loss solely from the hole count. -/
theorem punctured_centre_bounds {A : Set ℤ} {h : Fin n → ℤ} {b : ℤ} {N : ℕ}
    (hp : ∀ i, 0<h i) (inside : ∀ a∈A, 1≤a ∧ a≤N)
    (J : Finset (Fin n)) (few : holes A h b<3^J.card) :
    1+(∑ i,h i)-2*∑ i∈J,h i ≤ b ∧ b ≤ N-(∑ i,h i)+2*∑ i∈J,h i := by
  obtain ⟨w,hw,low⟩ := occupied_corner J few 0
  obtain ⟨v,hv,high⟩ := occupied_corner J few 2
  have diffLow : value h (ternary w)+(∑ i,h i) ≤ 2*∑ i∈J,h i := by
    change (∑ i,ternary w i*h i)+(∑ i,h i)≤_
    rw [←sum_add_distrib,mul_sum,← Fintype.sum_ite_mem J (fun i => 2*h i)]
    apply sum_le_sum; intro i _
    by_cases hi : i∈J
    · simp only [hi,if_true]; have e := (ternary_box w i).2
      nlinarith [mul_le_mul_of_nonneg_right e (hp i).le]
    · simp [ternary,low i hi,hi]
  have diffHigh : (∑ i,h i)-value h (ternary v) ≤ 2*∑ i∈J,h i := by
    change (∑ i,h i)-(∑ i,ternary v i*h i)≤_
    rw [←sum_sub_distrib,mul_sum,← Fintype.sum_ite_mem J (fun i => 2*h i)]
    apply sum_le_sum; intro i _
    by_cases hi : i∈J
    · simp only [hi,if_true]; have e := (ternary_box v i).1
      nlinarith [mul_le_mul_of_nonneg_right e (hp i).le]
    · simp [ternary,high i hi,hi]
  have lo := (inside _ hw).1
  have hi := (inside _ hv).2
  omega

private lemma low_axes (h : Fin n → ℤ) (F : Finset (Fin n)) (t : ℕ) (ht : t≤F.card) :
    ∃ J⊆F, J.card=t ∧ (F.card:ℤ)*(∑ i∈J,h i)≤(t:ℤ)*∑ i∈F,h i := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases eq : t=F.card
    · exact ⟨F,Subset.rfl,eq.symm,by rw [eq]⟩
    obtain ⟨p,hp,largest⟩ := F.exists_max_image h (card_pos.mp (by omega))
    have size : (F.erase p).card+1=F.card := card_erase_add_one hp
    obtain ⟨J,sub,sz,avg⟩ := ih (F.erase p) (erase_ssubset hp) (by omega)
    have subF : J⊆F := sub.trans (erase_subset _ _)
    have last : (∑ i∈J,h i)≤(t:ℤ)*h p := by
      calc
        _ ≤ ∑ _i∈J,h p := sum_le_sum fun i hi => largest i (subF hi)
        _ = _ := by simp [sz]
    refine ⟨J,subF,sz,?_⟩
    have cs : (F.card:ℤ)=(F.erase p).card+1 := by exact_mod_cast size.symm
    rw [cs,← sum_erase_add _ _ hp]; nlinarith only [avg,last]

/-- Finite stability with no axis sizes or locations in the conclusion.
If 3^t exceeds the hole count and 4H < 2^(k-1), all protected words pack
at a relative boundary cost of at most n/(n-2t). -/
theorem stable_interval {A : Set ℤ} {h : Fin n → ℤ} {N : ℕ} (hf : FourFree A)
    (hp : ∀ i, 0<h i) (inside : ∀ a∈A,1≤a ∧ a≤N)
    (B : Finset ℤ) (H k t : ℕ) (deficit : ∀ b∈B,holes A h b≤H)
    (budget : 4*H<2^(k-1)) (corner : H<3^t) (rank : 2*t<n) :
    (n-2*t)*B.card*(protectedWords n k).card≤2*n*N := by
  classical
  rcases B.eq_empty_or_nonempty with rfl|⟨b,hb⟩
  · simp
  obtain ⟨J,_,sz,avg⟩ := low_axes h univ t (by simpa using (show t≤n by omega))
  simp only [card_univ,Fintype.card_fin] at avg
  let S := ∑ i,h i
  let L := ∑ i∈J,h i
  have corners (c) (hc : c∈B) : 1+S-2*L≤c ∧ c≤N-S+2*L :=
    punctured_centre_bounds hp inside J (sz.symm ▸ (deficit c hc).trans_lt corner)
  have packed := protected_packing hf hp B H k deficit budget corners
  rw [Int.card_Icc] at packed
  have fromCentre := corners b hb
  have hs : 0≤S := sum_nonneg fun i _ => (hp i).le
  have hl : 0≤L := sum_nonneg fun i _ => (hp i).le
  let W := B.card*(protectedWords n k).card
  have size : (W:ℤ)≤N+2*S+4*L := by
    change W≤(_ : ℤ).toNat at packed
    apply (Int.ofNat_le.mpr packed).trans
    change ((_ : ℤ).toNat:ℤ)≤_
    rw [Int.toNat_of_nonneg (by change 0≤(N-S+2*L+2*S)+1-(1+S-2*L-2*S); omega)]
    change (N-S+2*L+2*S)+1-(1+S-2*L-2*S)≤_; omega
  have span : 2*S≤(N:ℤ)+4*L := by omega
  change (n:ℤ)*L≤(t:ℤ)*S at avg
  have dt : 0≤(n:ℤ)-2*t := by omega
  have full : ((n:ℤ)-2*t)*(W:ℤ)≤2*n*N := by
    have mass : (W:ℤ)≤2*N+8*L := by omega
    have edge := mul_le_mul_of_nonneg_left span (by positivity : (0:ℤ)≤t)
    have combine := mul_le_mul_of_nonneg_left mass dt
    nlinarith only [combine,edge,avg]
  have result : (n-2*t)*W≤2*n*N := by exact_mod_cast (show (((n-2*t:ℕ):ℤ))*(W:ℤ)≤2*n*N by
    rw [Nat.cast_sub (by omega : 2*t≤n)]; push_cast; exact full)
  simpa [W,Nat.mul_assoc] using result

/-- Eliminating the protected-word count yields a bound solely in terms
of the dimension, number of centres, hole budget parameters, and host length. -/
theorem stable_card_bound {A : Set ℤ} {h : Fin n → ℤ} {N : ℕ} (hf : FourFree A)
    (hp : ∀ i, 0<h i) (inside : ∀ a∈A,1≤a ∧ a≤N)
    (B : Finset ℤ) (H k t : ℕ) (deficit : ∀ b∈B,holes A h b≤H)
    (budget : 4*H<2^(k-1)) (corner : H<3^t) (rank : 2*t<n) :
    (n-2*t)*B.card*(5^n*2^(n-k)-9^n)≤(2*n*N)*2^(n-k) := by
  have pack := stable_interval hf hp inside B H k t deficit budget corner rank
  have size : (protectedWords n k).card≤5^n := by simpa using
    (card_le_card (filter_subset _ _) : (protectedWords n k).card≤univ.card)
  have loss := protected_count n k
  have split : 5^n*2^(n-k) =
      (5^n-(protectedWords n k).card)*2^(n-k)+(protectedWords n k).card*2^(n-k) := by
    rw [←add_mul,Nat.sub_add_cancel size]
  have bound : 5^n*2^(n-k)-9^n≤(protectedWords n k).card*2^(n-k) := by omega
  calc
    _ ≤ ((n-2*t)*B.card)*((protectedWords n k).card*2^(n-k)) := Nat.mul_le_mul_left _ bound
    _ = ((n-2*t)*B.card*(protectedWords n k).card)*2^(n-k) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ pack

end Erdos142.TernaryRigidity
