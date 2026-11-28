import HilbertCounting

/-! Counting the distinct values of the words on one minimal relation. -/

namespace Erdos142.HilbertCube
open Finset Erdos142.TernaryRigidity
variable {n : ℕ}

private def normal (J : Finset (Fin n)) (k : ℕ) : Finset (Words J k) := by
  classical
  exact univ.filter (fun w => ∃ i, w i=0)

private lemma normal_card (J : Finset (Fin n)) (k : ℕ) :
    (normal J k).card=(k+1)^J.card-k^J.card := by
  classical
  let up (w : J → Fin k) : Words J k := fun i => (w i).succ
  have inj : Function.Injective up := fun _ _ e => funext fun i => Fin.succ_injective _ (congrFun e i)
  have complement : (univ : Finset (J → Fin k)).image up=(normal J k)ᶜ := by
    ext w
    constructor
    · rintro hw
      obtain ⟨u,_,rfl⟩ := mem_image.mp hw
      simp [normal,up]
    · intro hw
      have all (i : J) : w i≠0 := by
        intro z
        exact (mem_compl.mp hw) (mem_filter.mpr ⟨mem_univ _,i,z⟩)
      let u (i : J) : Fin k := (w i).pred (all i)
      exact mem_image.mpr ⟨u,mem_univ _,funext fun i => Fin.succ_pred _ _⟩
  have e := congrArg Finset.card complement
  rw [card_image_of_injective _ inj,card_univ,card_compl] at e
  simp [Words] at e
  have bound := card_le_univ (normal J k)
  simp [Words] at bound
  omega

private def orient {r : Fin n → ℤ} {k : ℕ} (w : Words (supp r) k) (i : Fin n) : ℤ :=
  if hi : i∈supp r then
    if r i=1 then (w ⟨i,hi⟩).val else (k:ℤ)-(w ⟨i,hi⟩).val
  else 0

private lemma limits {r : Fin n → ℤ} {k : ℕ} (w : Words (supp r) k) :
    Allowed (supp r) k (orient w) := by
  refine ⟨fun i => ?_,fun i hi => by simp [orient,hi]⟩
  by_cases hi : i∈supp r
  · have := (w ⟨i,hi⟩).isLt
    simp only [orient,dif_pos hi]; split <;> omega
  · simp [orient,hi]

private lemma sign {r : Fin n → ℤ} (bd : Box 1 r) (i : supp r) : r i=1 ∨ r i= -1 := by
  have := bd i; have := mem_supp.mp i.property; omega

private lemma orient_diff {r : Fin n → ℤ} {k : ℕ} (bd : Box 1 r)
    (w u : Words (supp r) k) (i : supp r) :
    orient w i-orient u i=r i*((w i).val-(u i).val : ℤ) := by
  rcases sign bd i with e|e <;> simp [orient,i.property,e]

theorem primitive_count {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b))
    {r : Fin n → ℤ} (pr : Primitive h r) {k : ℕ} (hk : k≤2) :
    (values h (supp r) k).card=(k+1)^(supp r).card-k^(supp r).card := by
  classical
  let S := supp r
  let f (w : Words S k) := value h (orient w)
  have inj : Set.InjOn f (normal S k : Set _) := by
    intro v hv w hw eq
    obtain ⟨m,em⟩ := primitive_double free pr (v:=orient v-orient w)
      (fun i => by have := (limits v).1 i; have := (limits w).1 i
                   change -2≤orient v i-orient w i ∧ orient v i-orient w i≤2; omega)
      (by rw [map_sub]; change f v-f w=0; omega)
    have shift (i : S) : (v i).val-(w i).val = (m:ℤ) := by
      have e := em i i.property
      change orient v i-orient w i=m*r i at e
      rw [orient_diff pr.1] at e
      rcases sign pr.1 i with s|s <;> rw [s] at e <;> omega
    obtain ⟨i,vi⟩ := (mem_filter.mp hv).2
    obtain ⟨j,wj⟩ := (mem_filter.mp hw).2
    have a := shift i; have c := shift j
    rw [vi] at a; rw [wj] at c
    have same : m=0 := by simp only [Fin.val_zero,Nat.cast_zero] at a c; omega
    funext l; apply Fin.ext; have := shift l; omega
  have images : (normal S k).image f=values h S k := by
    ext a; constructor
    · intro e
      obtain ⟨w,_,rfl⟩ := mem_image.mp e
      exact mem_values.mpr ⟨orient w,limits w,rfl⟩
    · intro e
      obtain ⟨x,hx,rfl⟩ := mem_values.mp e
      let raw (i : S) : ℤ := if r i=1 then x i else (k:ℤ)-x i
      have range (i : S) : 0≤raw i ∧ raw i≤k := by
        have := hx.1 i; dsimp [raw]; split <;> omega
      obtain ⟨i0,hi0⟩ := supp_nonempty pr.2.2.1
      let : Nonempty S := ⟨⟨i0,hi0⟩⟩
      obtain ⟨j,_,least⟩ := (univ : Finset S).exists_min_image raw univ_nonempty
      let w : Words S k := fun i => ⟨(raw i-raw j).toNat,by
        have := range i; have := range j; omega⟩
      have valW (i : S) : ((w i).val:ℤ)=raw i-raw j :=
        Int.toNat_of_nonneg (by have := least i (mem_univ i); omega)
      have isNormal : w∈normal S k := by
        apply mem_filter.mpr; refine ⟨mem_univ _,j,Fin.ext ?_⟩; simp [w]
      have diff : x-orient w=raw j • r := by
        funext i
        change x i-orient w i=raw j*r i
        by_cases hi : i∈S
        · let l : S := ⟨i,hi⟩
          have d := valW l
          have ri := sign pr.1 l
          change r i=1 ∨ r i= -1 at ri
          change ((w l).val:ℤ)=(if r i=1 then x i else (k:ℤ)-x i)-raw j at d
          dsimp only [l] at d
          rcases ri with ri|ri <;> simp [orient,show i∈supp r from hi,ri] <;> simp [ri] at d <;> omega
        · have ri : r i=0 := by simpa [S] using hi
          simp [orient,show i∉supp r from hi,hx.2 i hi,ri]
      have z := congrArg (value h) diff
      simp only [map_sub,map_zsmul,pr.2.1,smul_zero] at z
      exact mem_image.mpr ⟨w,isNormal,by dsimp [f]; omega⟩
  rw [←images,card_image_of_injOn inj,normal_card]

end Erdos142.HilbertCube
