import HilbertRelations

/-! Numbers of binary and ternary word values on the minimal-support factors. -/

namespace Erdos142.HilbertCube

open Finset Erdos142.TernaryRigidity
variable {n : ℕ}

abbrev Words (J : Finset (Fin n)) (k : ℕ) := J → Fin (k+1)

def extWord {J : Finset (Fin n)} {k : ℕ} (w : Words J k) (i : Fin n) : ℤ :=
  if hi : i∈J then (w ⟨i,hi⟩).val else 0

def Allowed (J : Finset (Fin n)) (k : ℕ) (x : Fin n → ℤ) : Prop :=
  (∀ i, 0≤x i ∧ x i≤k) ∧ ∀ i∉J, x i=0

lemma ext_allowed {J : Finset (Fin n)} {k : ℕ} (w : Words J k) : Allowed J k (extWord w) := by
  constructor
  · intro i; unfold extWord; split
    · rename_i hi; have := (w ⟨i,hi⟩).isLt; omega
    · omega
  · intro i hi; simp [extWord,hi]

noncomputable def values (h : Fin n → ℤ) (J : Finset (Fin n)) (k : ℕ) : Finset ℤ :=
  univ.image (fun w : Words J k => value h (extWord w))

theorem mem_values {h : Fin n → ℤ} {J : Finset (Fin n)} {k : ℕ} {a : ℤ} :
    a∈values h J k ↔ ∃ x, Allowed J k x ∧ value h x=a := by
  classical
  constructor
  · intro e
    obtain ⟨w,_,ew⟩ := mem_image.mp e
    exact ⟨extWord w,ext_allowed w,ew⟩
  · rintro ⟨x,hx,rfl⟩
    let w : Words J k := fun i => ⟨(x i).toNat,by have := hx.1 i; omega⟩
    refine mem_image.mpr ⟨w,mem_univ _,congrArg (value h) (funext fun i => ?_)⟩
    by_cases hi : i∈J
    · simp [extWord,w,hi,(hx.1 i).1]
    · simp [extWord,hi,hx.2 i hi]

lemma ext_inj {J : Finset (Fin n)} {k : ℕ} : Function.Injective (@extWord n J k) := by
  intro v w e; ext i
  have := congrFun e i.val
  simpa [extWord,i.property] using this

theorem independent_count {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b))
    {J : Finset (Fin n)} (indep : ∀ v, Signed h J v → v=0) {k : ℕ} (hk : k≤2) :
    (values h J k).card=(k+1)^J.card := by
  classical
  have inj : Function.Injective (fun w : Words J k => value h (extWord w)) := by
    intro v w eq
    change value h (extWord v)=value h (extWord w) at eq
    let z := extWord v-extWord w
    have B : Box 2 z := fun i => by
      have := (ext_allowed v).1 i; have := (ext_allowed w).1 i
      change -2≤extWord v i-extWord w i ∧ extWord v i-extWord w i≤2
      omega
    have zero : value h z=0 := by dsimp [z]; rw [map_sub,eq,sub_self]
    let p i := high (z i)
    have out (i) (hi : i∉J) : z i=0 := by simp [z,extWord,hi]
    have ep := indep p ⟨fun i => by dsimp [p,high]; split_ifs <;> decide,
      split_relation free z B zero,fun i hi => by
        by_contra no; simpa [p,high,out i no] using mem_supp.mp hi⟩
    have ez : z=0 := indep z ⟨fun i => by
      have e := congrFun ep i; have := B i
      change high (z i)=0 at e; unfold high at e; split_ifs at e <;> omega,
      zero,fun i hi => by by_contra no; exact mem_supp.mp hi (out i no)⟩
    exact ext_inj (sub_eq_zero.mp ez)
  rw [values,card_image_of_injective _ inj]
  simp [Words]

private def mask (S : Finset (Fin n)) (x : Fin n → ℤ) (i : Fin n) := if i∈S then x i else 0

theorem factor_count {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b))
    {r : Fin n → ℤ} (pr : Primitive h r) {J : Finset (Fin n)} (incl : supp r ⊆ J)
    {k : ℕ} (hk : k≤2) : (values h J k).card =
      (values h (supp r) k).card*(values h (J \ supp r) k).card := by
  classical
  let S := supp r
  let T := J \ S
  let W := values h S k ×ˢ values h T k
  let f (p : ℤ × ℤ) := p.1+p.2
  have part (i : Fin n) : i∈J ↔ i∈S ∨ i∈T := by dsimp [T]; simp only [mem_sdiff]; tauto_set
  have dis (i : Fin n) : i∈S → i∉T := fun hi mem => (mem_sdiff.mp mem).2 hi
  have add {x y : Fin n → ℤ} (hx : Allowed S k x) (hy : Allowed T k y) : Allowed J k (x+y) := by
    constructor
    · intro i; change 0≤x i+y i ∧ x i+y i≤k
      by_cases hi : i∈S
      · simpa [hy.2 i (dis i hi)] using hx.1 i
      · simpa [hx.2 i hi] using hy.1 i
    · intro i no
      have no' := mt (part i).mpr no
      change x i+y i=0
      rw [hx.2 i (fun e => no' (Or.inl e)), hy.2 i (fun e => no' (Or.inr e)),add_zero]
  have sur : W.image f=values h J k := by
    ext a; constructor
    · intro ha
      obtain ⟨⟨v,w⟩,inW,rfl⟩ := mem_image.mp ha
      obtain ⟨x,hx,ex⟩ := mem_values.mp (mem_product.mp inW).1
      obtain ⟨y,hy,ey⟩ := mem_values.mp (mem_product.mp inW).2
      exact mem_values.mpr ⟨x+y,add hx hy,by dsimp [f]; rw [map_add,ex,ey]⟩
    · intro ha
      obtain ⟨x,hx,rfl⟩ := mem_values.mp ha
      have allowed (U : Finset (Fin n)) : Allowed U k (mask U x) := by
        refine ⟨fun i => ?_,fun i hi => by simp [mask,hi]⟩
        dsimp [mask]; split <;> first | exact hx.1 i | omega
      have split : mask S x+mask T x=x := by
        funext i
        change mask S x i+mask T x i=x i
        by_cases hs : i∈S
        · simp [mask,hs,dis i hs]
        · by_cases ht : i∈T
          · simp [mask,hs,ht]
          · simp [mask,hs,ht,hx.2 i (fun e => (part i).mp e |>.elim hs ht)]
      exact mem_image.mpr ⟨(value h (mask S x),value h (mask T x)),mem_product.mpr
        ⟨mem_values.mpr ⟨_,allowed S,rfl⟩,mem_values.mpr ⟨_,allowed T,rfl⟩⟩,
        (map_add (value h) _ _).symm.trans (congrArg (value h) split)⟩
  have inj : Set.InjOn f (W:Set _) := by
    rintro ⟨a,b'⟩ ab ⟨c,d⟩ cd eq
    obtain ⟨x,hx,ex⟩ := mem_values.mp (mem_product.mp ab).1
    obtain ⟨y,hy,ey⟩ := mem_values.mp (mem_product.mp ab).2
    obtain ⟨z,hz,ez⟩ := mem_values.mp (mem_product.mp cd).1
    obtain ⟨w,hw,ew⟩ := mem_values.mp (mem_product.mp cd).2
    change a+b'=c+d at eq
    let v := (x+y)-(z+w)
    have bd : Box 2 v := fun i => by
      have e := (add hx hy).1 i; have e' := (add hz hw).1 i
      change -2≤(x+y) i-(z+w) i ∧ (x+y) i-(z+w) i≤2
      omega
    obtain ⟨m,em⟩ := primitive_double free pr bd (by
      dsimp [v]; rw [map_sub,map_add,map_add,ex,ey,ez,ew]; omega)
    have ident : x-z=m • r := by
      funext i
      change x i-z i=m*r i
      by_cases hs : i∈S
      · have e := em i hs
        change x i+y i-(z i+w i)=m*r i at e
        simpa [hy.2 i (dis i hs),hw.2 i (dis i hs)] using e
      · have ri : r i=0 := by simpa [S] using hs
        simp [hx.2 i hs,hz.2 i hs,ri]
    have e := congrArg (value h) ident
    simp only [map_sub,map_zsmul,pr.2.1,smul_zero,ex,ez] at e
    exact Prod.ext (by omega) (by omega)
  rw [←sur,card_image_of_injOn inj,card_product]

end Erdos142.HilbertCube
