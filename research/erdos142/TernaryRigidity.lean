import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-! Parallel complete ternary grids in a four-term-progression-free integer set. -/

namespace Erdos142.TernaryRigidity

open Finset

/-- Integer coordinates allow descending progressions as well as ascending ones. -/
def FourFree (A : Set ℤ) : Prop :=
  ∀ a d : ℤ, a ∈ A → a+d ∈ A → a+2*d ∈ A → a+3*d ∈ A → d=0

theorem fourFree_of_nat {A : Set ℕ} (hf : A.IsAPOfLengthFree 4) :
    FourFree ((fun n : ℕ => (n:ℤ)) '' A) := by
  rintro a d ⟨x,hx,ex⟩ ⟨y,hy,ey⟩ ⟨z,hz,ez⟩ ⟨w,hw,ew⟩
  change (x:ℤ)=a at ex
  change (y:ℤ)=a+d at ey
  change (z:ℤ)=a+2*d at ez
  change (w:ℤ)=a+3*d at ew
  by_contra ne
  apply (OMA.R_Erdos142_erdos_142_variants_lower_R3.apFree_iff (by decide)).mp hf
  rcases lt_or_gt_of_ne ne with neg | pos
  · refine ⟨w,z-w,by omega,?_⟩
    intro i hi
    interval_cases i
    · simpa using hw
    · rwa [show w+1*(z-w)=z by omega]
    · rwa [show w+2*(z-w)=y by omega]
    · rwa [show w+3*(z-w)=x by omega]
  · refine ⟨x,y-x,by omega,?_⟩
    intro i hi
    interval_cases i
    · simpa using hx
    · rwa [show x+1*(y-x)=y by omega]
    · rwa [show x+2*(y-x)=z by omega]
    · rwa [show x+3*(y-x)=w by omega]

variable {n : ℕ}

def value (h : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun v := ∑ i, v i*h i
  map_zero' := by simp
  map_add' x y := by simp [add_mul,sum_add_distrib]

def Box (r : ℤ) (v : Fin n → ℤ) : Prop := ∀ i, -r ≤ v i ∧ v i ≤ r

def Complete (A : Set ℤ) (h : Fin n → ℤ) (b : ℤ) : Prop :=
  ∀ v, Box 1 v → b+value h v ∈ A

private lemma value_single (h : Fin n → ℤ) (i : Fin n) (u : ℤ) :
    value h (Pi.single i u) = u*h i := by
  simp [value,Pi.single_apply,ite_mul]

/-- First two points are in the first ternary interval, last two in its translate by c. -/
private def Fits (c u : ℤ) : Prop :=
  ∃ z : ℤ, (-1 ≤ z ∧ z ≤ 1) ∧ (-1 ≤ z+u ∧ z+u ≤ 1) ∧
    (-1 ≤ z+u+u-c ∧ z+u+u-c ≤ 1) ∧ (-1 ≤ z+u+u+u-c ∧ z+u+u+u-c ≤ 1)

private lemma small_zero {c : ℤ} (lo : -2≤c) (hi : c≤2) : Fits c 0 := by
  unfold Fits
  by_cases h : c<0
  · exact ⟨-1,by omega⟩
  · exact ⟨1,by omega⟩

private lemma small_sign {c : ℤ} (lo : -2≤c) (hi : c≤2) (ne : c≠0) :
    ∃ u : ℤ, u≠0 ∧ Fits c u := by
  by_cases h : c<0
  · exact ⟨-1,by decide,1,by omega⟩
  · exact ⟨1,by decide,-1,by omega⟩

private lemma large_digit {c : ℤ} (lo : -4≤c) (hi : c≤4) :
    ∃ u : ℤ, (-2≤u ∧ u≤2) ∧ (c≠0 → u≠0) ∧ Fits c u := by
  interval_cases c <;> first
    | exact ⟨-2,by decide,by decide,1,by decide⟩
    | exact ⟨-1,by decide,by decide,1,by decide⟩
    | exact ⟨-1,by decide,by decide,0,by decide⟩
    | exact ⟨0,by decide,by decide,0,by decide⟩
    | exact ⟨1,by decide,by decide,-1,by decide⟩
    | exact ⟨1,by decide,by decide,0,by decide⟩
    | exact ⟨2,by decide,by decide,-1,by decide⟩

private lemma step_zero {A : Set ℤ} {h : Fin n → ℤ} {b b' : ℤ} {v u : Fin n → ℤ}
    (hf : FourFree A) (left : Complete A h b) (right : Complete A h b')
    (offset : b'=b+value h v) (fit : ∀ i, Fits (v i) (u i)) : value h u=0 := by
  choose z hz using fit
  have h0 := left z (fun i => (hz i).1)
  have h1 := left (z+u) (fun i => (hz i).2.1)
  have h2 := right (z+u+u-v) (fun i => (hz i).2.2.1)
  have h3 := right (z+u+u+u-v) (fun i => (hz i).2.2.2)
  simp only [offset,map_add,map_sub] at h1 h2 h3
  apply hf _ _ h0
  · convert h1 using 1; ring
  · convert h2 using 1; ring
  · convert h3 using 1; ring

private lemma small_kernel {A : Set ℤ} {h : Fin n → ℤ} {b : ℤ}
    (hf : FourFree A) (nz : ∀ i, h i ≠ 0) (core : Complete A h b)
    {v : Fin n → ℤ} (bd : Box 2 v) (zero : value h v=0) : v=0 := by
  classical
  funext i
  change v i=0
  by_contra ne
  obtain ⟨u,un,fit⟩ := small_sign (bd i).1 (bd i).2 ne
  have fit' (j : Fin n) : Fits (v j) ((Pi.single i u : Fin n → ℤ) j) := by
    by_cases e : j=i
    · subst j; simpa using fit
    · simpa [Pi.single_eq_of_ne e] using small_zero (bd j).1 (bd j).2
  have step := step_zero hf core core (by simp [zero]) fit'
  rw [value_single] at step
  exact (mul_ne_zero un (nz i)) step

/-- The five-digit enlargements of any two compatible ternary grids have
unique representations, including the two representations being in one grid. -/
theorem enlarged_injective {A : Set ℤ} {h : Fin n → ℤ} (hf : FourFree A)
    (nz : ∀ i, h i≠0) {b b' : ℤ} (left : Complete A h b) (right : Complete A h b')
    {x y : Fin n → ℤ} (hx : Box 2 x) (hy : Box 2 y) (eq : b+value h x=b'+value h y) :
    b=b' ∧ x=y := by
  let v := x-y
  have off : b'=b+value h v := by dsimp [v]; rw [map_sub]; omega
  have digits (i : Fin n) := large_digit (c:=v i)
    (by have := hx i; have := hy i; change -4≤x i-y i; omega)
    (by have := hx i; have := hy i; change x i-y i≤4; omega)
  choose u bound active fit using digits
  have zu := small_kernel hf nz left bound (step_zero hf left right off fit)
  have same : x=y := by
    funext i
    have ui : u i=0 := congrFun zu i
    have vi : v i=0 := by by_contra hn; exact active i hn ui
    change x i-y i=0 at vi
    omega
  exact ⟨by rw [same] at eq; omega,same⟩

/-- Two distinct centres cannot have twice their displacement represented by four-digit
differences. The forbidden progression uses the two grids alternately. -/
theorem doubled_centres {A : Set ℤ} {h : Fin n → ℤ} (hf : FourFree A)
    (nz : ∀ i, h i≠0) {b c : ℤ} (left : Complete A h b) (right : Complete A h c)
    {v : Fin n → ℤ} (bd : Box 4 v) (off : 2*(c-b)=value h v) : b=c := by
  have digits (i : Fin n) := large_digit (bd i).1 (bd i).2
  choose u bound active fit using digits
  choose z hz using fit
  let d := b-c+value h u
  have flat : d=0 := by
    apply hf (c+value h z) d (right z (fun i => (hz i).1))
    · have hit := left (z+u) (fun i => (hz i).2.1)
      rw [map_add] at hit
      convert hit using 1; dsimp [d]; ring
    · have hit := right (z+u+u-v) (fun i => (hz i).2.2.1)
      simp only [map_add,map_sub] at hit
      convert hit using 1; dsimp [d]; omega
    · have hit := left (z+u+u+u-v) (fun i => (hz i).2.2.2)
      simp only [map_add,map_sub] at hit
      convert hit using 1; dsimp [d]; omega
  have collision : b+value h u=c+value h 0 := by dsimp [d] at flat; simp; omega
  exact (enlarged_injective hf nz left right bound (by intro i; simp) collision).1

/-- A triple in a union of parallel complete cores either stays inside one core or
visits three distinct centres. -/
theorem triple_centres {A : Set ℤ} {h : Fin n → ℤ} (hf : FourFree A)
    (nz : ∀ i, h i≠0) {a b c : ℤ} (ca : Complete A h a) (cb : Complete A h b)
    (cc : Complete A h c) {x y z : Fin n → ℤ} (hx : Box 1 x) (hy : Box 1 y)
    (hz : Box 1 z) (mid : (a+value h x)+(c+value h z)=2*(b+value h y)) :
    (a=b ∧ b=c) ∨ (a≠b ∧ b≠c ∧ a≠c) := by
  have sumBox {u v : Fin n → ℤ} (hu : Box 1 u) (hv : Box 1 v) : Box 2 (u+v) := by
    intro i; have := hu i; have := hv i
    change -2≤u i+v i ∧ u i+v i≤2; omega
  by_cases ab : a=b
  · subst b
    exact Or.inl ⟨rfl,(enlarged_injective hf nz ca cc (sumBox hy hy) (sumBox hx hz)
      (by rw [map_add,map_add]; omega)).1⟩
  by_cases bc : b=c
  · subst c
    exact Or.inl ⟨(enlarged_injective hf nz ca cb (sumBox hx hz) (sumBox hy hy)
      (by rw [map_add,map_add]; omega)).1,rfl⟩
  refine Or.inr ⟨ab,bc,?_⟩
  rintro rfl
  apply ab
  apply doubled_centres hf nz ca cb (v:=x+z-y-y)
  · intro i
    have := hx i; have := hy i; have := hz i
    change -4≤x i+z i-y i-y i ∧ x i+z i-y i-y i≤4
    omega
  · simp only [map_add,map_sub]; omega

private def outward (c : ℤ) : ℤ := if c=2 then 1 else if c= -2 then -1 else 0

/-- Every point in the expanded box with an outer digit is missing from A. -/
theorem shell_forbidden {A : Set ℤ} {h : Fin n → ℤ} (hf : FourFree A)
    (nz : ∀ i, h i≠0) {b : ℤ} (core : Complete A h b) {v : Fin n → ℤ}
    (bd : Box 2 v) (outside : ¬Box 1 v) : b+value h v ∉ A := by
  intro hit
  let u (i : Fin n) := outward (v i)
  have digit (i : Fin n) :
      (-1≤u i ∧ u i≤1) ∧ (-1≤v i-u i ∧ v i-u i≤1) ∧
      (-1≤v i-u i-u i ∧ v i-u i-u i≤1) ∧ (-1≤v i-u i-u i-u i ∧ v i-u i-u i-u i≤1) := by
    have bounds := bd i
    dsimp [u,outward]; split_ifs <;> omega
  have p0 := core (v-u-u-u) (fun i => (digit i).2.2.2)
  have p1 := core (v-u-u) (fun i => (digit i).2.2.1)
  have p2 := core (v-u) (fun i => (digit i).2.1)
  simp only [map_sub] at p0 p1 p2
  have zero : value h u=0 := by
    apply hf _ _ p0
    · convert p1 using 1; ring
    · convert p2 using 1; ring
    · convert hit using 1; ring
  have zu := small_kernel hf nz core (v:=u) (fun i => by have := (digit i).1; omega) zero
  apply outside
  intro i
  have e : u i=0 := congrFun zu i
  have pair := (digit i).2.1
  omega

def grid (b : ℤ) (h : Fin n → ℤ) : Set ℤ :=
  {a | ∃ v, Box 1 v ∧ a=b+value h v}

theorem grid_free_iff {b : ℤ} {h : Fin n → ℤ} (nz : ∀ i, h i≠0) :
    FourFree (grid b h) ↔ ∀ x y, Box 2 x → Box 2 y → value h x=value h y → x=y := by
  constructor
  · intro hf x y hx hy he
    have core : Complete (grid b h) h b := fun v hv => ⟨v,hv,rfl⟩
    exact (enlarged_injective hf nz core core hx hy (by rw [he])).2
  · rintro inj a d ⟨w,hw,ew⟩ ⟨x,hx,ex⟩ ⟨y,hy,ey⟩ ⟨z,hz,ez⟩
    have sumBox {u v : Fin n → ℤ} (hu : Box 1 u) (hv : Box 1 v) : Box 2 (u+v) := by
      intro i; have := hu i; have := hv i; change -2≤u i+v i ∧ u i+v i≤2; omega
    have m1 := inj (w+y) (x+x) (sumBox hw hy) (sumBox hx hx) (by simp only [map_add]; omega)
    have m2 := inj (x+z) (y+y) (sumBox hx hz) (sumBox hy hy) (by simp only [map_add]; omega)
    have same : w=x := by
      funext i
      have e1 : w i+y i=x i+x i := congrFun m1 i
      have e2 : x i+z i=y i+y i := congrFun m2 i
      have := hw i; have := hz i
      omega
    rw [same] at ew
    omega

private def digits (x : Fin n → Fin 5) (i : Fin n) : ℤ := (x i).val-2

private lemma digits_box (x : Fin n → Fin 5) : Box 2 (digits x) := by
  intro i
  dsimp [digits]
  have := (x i).isLt
  omega

private lemma digits_inj : Function.Injective (digits (n:=n)) := by
  intro x y eq
  funext i
  apply Fin.ext
  have h := congrFun eq i
  dsimp [digits] at h
  omega

private lemma value_le {h v : Fin n → ℤ} (hp : ∀ i, 0≤h i) (hv : Box 2 v) :
    -(2*∑ i, h i) ≤ value h v ∧ value h v ≤ 2*∑ i, h i := by
  change _ ≤ ∑ i, v i*h i ∧ (∑ i, v i*h i) ≤ _
  rw [mul_sum,← Finset.sum_neg_distrib]
  constructor
  · apply sum_le_sum
    intro i _
    have := mul_le_mul_of_nonneg_right (hv i).1 (hp i)
    linarith
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hv i).2 (hp i)

/-- Counting all compatible centres in an interval, with end effects. -/
theorem packing {A : Set ℤ} {B : Finset ℤ} {h : Fin n → ℤ} {l r : ℤ}
    (hf : FourFree A) (hp : ∀ i, 0<h i) (core : ∀ b∈B, Complete A h b)
    (bounds : ∀ b∈B, l≤b ∧ b≤r) :
    B.card*5^n ≤ (Icc (l-2*∑ i, h i) (r+2*∑ i, h i)).card := by
  classical
  let W := B ×ˢ (univ : Finset (Fin n → Fin 5))
  let f (p : ℤ × (Fin n → Fin 5)) := p.1+value h (digits p.2)
  have inj : Set.InjOn f (W : Set _) := by
    intro p hpb q hqb eq
    have e := enlarged_injective hf (fun i => (hp i).ne') (core p.1 (mem_product.mp hpb).1)
      (core q.1 (mem_product.mp hqb).1) (digits_box p.2) (digits_box q.2) eq
    exact Prod.ext e.1 (digits_inj e.2)
  have sub : W.image f ⊆ Icc (l-2*∑ i, h i) (r+2*∑ i, h i) := by
    intro x hx
    obtain ⟨p,pp,rfl⟩ := mem_image.mp hx
    have := bounds p.1 (mem_product.mp pp).1
    have := value_le (fun i => (hp i).le) (digits_box p.2)
    apply mem_Icc.mpr
    dsimp [f]; omega
  simpa [card_image_of_injOn inj,W] using card_le_card sub

theorem interval_packing {A : Set ℤ} {B : Finset ℤ} {h : Fin n → ℤ} {N : ℕ}
    (hf : FourFree A) (hp : ∀ i, 0<h i) (core : ∀ b∈B, Complete A h b)
    (inside : ∀ x∈A, 1≤x ∧ x≤N) :
    (B.card:ℤ)*5^n ≤ N+2*∑ i, h i := by
  let s := ∑ i, h i
  have hs : 0 ≤ s := sum_nonneg (fun i _ => (hp i).le)
  have bounds (b : ℤ) (hb : b∈B) : 1+s≤b ∧ b≤N-s := by
    have upper := (inside _ (core b hb (fun _ => 1) (by intro i; norm_num))).2
    have lower := (inside _ (core b hb (fun _ => -1) (by intro i; norm_num))).1
    simp [value] at upper lower
    dsimp [s]; omega
  have bound := packing hf hp core bounds
  rw [Int.card_Icc] at bound
  have h : ((B.card*5^n:ℕ):ℤ) ≤ _ := Int.ofNat_le.mpr bound
  change ((B.card*5^n:ℕ):ℤ) ≤ ((↑N-s+2*s+1-(1+s-2*s)).toNat:ℤ) at h
  rw [Int.toNat_of_nonneg (by omega)] at h
  push_cast at h
  change _ ≤ (N:ℤ)+2*s
  omega

/-- A rank-n complete ternary grid needs an interval of length at least
(5^n+1)/2. The doubled inequality avoids integer division. -/
theorem diameter_bound {A : Set ℤ} {h : Fin n → ℤ} {b L R : ℤ} (hf : FourFree A)
    (hp : ∀ i, 0<h i) (core : Complete A h b) (inside : ∀ x∈A, L≤x ∧ x≤R) :
    (5:ℤ)^n ≤ 2*(R-L)+1 := by
  have bound := packing (B:={b}) (l:=b) (r:=b) hf hp (by simpa using core) (by simp)
  rw [Int.card_Icc] at bound
  have hs : 0 ≤ ∑ i, h i := sum_nonneg (fun i _ => (hp i).le)
  have hspan := Int.toNat_of_nonneg (show 0 ≤ b+2*∑ i,h i+1-(b-2*∑ i,h i) by omega)
  simp only [card_singleton,one_mul] at bound
  have intBound : ((5:ℕ)^n:ℤ) ≤ _ := Int.ofNat_le.mpr bound
  push_cast at intBound
  have upper := (inside _ (core (fun _ => 1) (by intro i; norm_num))).2
  have lower := (inside _ (core (fun _ => -1) (by intro i; norm_num))).1
  simp [value] at upper lower
  omega

def ternary (v : Fin n → Fin 3) (i : Fin n) : ℤ := (v i).val-1

lemma ternary_box (v : Fin n → Fin 3) : Box 1 (ternary v) := by
  intro i
  have := (v i).isLt
  dsimp [ternary]; omega

/-- Count missing words, with multiplicity if the coordinate map has collisions. -/
noncomputable def holes (A : Set ℤ) (h : Fin n → ℤ) (c : ℤ) : ℕ := by
  classical
  exact (univ.filter (fun w : Fin n → Fin 3 => c+value h (ternary w) ∉ A)).card

private lemma complete_of_zero_holes {A : Set ℤ} {h : Fin n → ℤ} {b : ℤ}
    (empty : holes A h b=0) : Complete A h b := by
  classical
  intro v hv
  let w (i : Fin n) : Fin 3 := ⟨(v i+1).toNat,by have := hv i; omega⟩
  have repr : ternary w=v := by
    funext i; have := hv i; dsimp [ternary,w]; omega
  by_contra bad
  have mem : w ∈ univ.filter (fun t : Fin n → Fin 3 => b+value h (ternary t) ∉ A) :=
    mem_filter.mpr ⟨mem_univ _,by rwa [repr]⟩
  exact (Nat.ne_of_gt (card_pos.mpr ⟨w,mem⟩)) empty

/-- A collision on these axes forces a missing word at every outer layer,
even when the two almost-complete grids have different centres. -/
theorem sparse_collision_cost {ι : Type*} (J : Finset ι) (shift : ι → ℤ)
    {A : Set ℤ} {h : Fin n → ℤ} (hf : FourFree A) (nz : ∀ i, h i≠0) {b c : ℤ}
    {v w : Fin n → ℤ} (hv : Box 2 v) (hw : Box 2 w) (ne : ¬(b=c ∧ v=w))
    (collision : b+value h v=c+value h w) :
    J.card ≤ ∑ j ∈ J, (holes A h (b+shift j)+holes A h (c+shift j)) := by
  have one (j : ι) : 1 ≤ holes A h (b+shift j)+holes A h (c+shift j) := by
    by_contra! small
    have e := enlarged_injective hf nz
      (complete_of_zero_holes (by omega : holes A h (b+shift j)=0))
      (complete_of_zero_holes (by omega : holes A h (c+shift j)=0))
      hv hw (by omega)
    exact ne ⟨by omega,e.2⟩
  simpa using sum_le_sum (s:=J) (fun j _ => one j)

/-- For a relation inside one coordinate map, each layer loses a word. -/
theorem sparse_kernel_cost {ι : Type*} (J : Finset ι) (shift : ι → ℤ)
    {A : Set ℤ} {h : Fin n → ℤ} (hf : FourFree A) (nz : ∀ i, h i≠0)
    {v w : Fin n → ℤ} (hv : Box 2 v) (hw : Box 2 w) (ne : v≠w)
    (collision : value h v=value h w) :
    J.card ≤ ∑ j ∈ J, holes A h (shift j) := by
  have one (j : ι) : 1 ≤ holes A h (shift j) := by
    by_contra! small
    have c := complete_of_zero_holes (by omega : holes A h (shift j)=0)
    exact ne (enlarged_injective hf nz c c hv hw (by rw [collision])).2
  simpa using sum_le_sum (s:=J) (fun j _ => one j)

end Erdos142.TernaryRigidity
