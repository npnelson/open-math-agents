import TernaryRigidity

/-! A three-progression-free colouring of an arbitrary four-free Hilbert cube,
including cubes with repeated subset sums. -/

namespace Erdos142.HilbertCube

open Finset Erdos142.TernaryRigidity

variable {n : ℕ}

def Bits (x : Fin n → ℤ) : Prop := ∀ i, 0≤x i ∧ x i≤1

def Cube (h : Fin n → ℤ) (b : ℤ) : Set ℤ := {a | ∃ x, Bits x ∧ a=b+value h x}

def high (v : ℤ) : ℤ := if v=2 then 1 else if v= -2 then -1 else 0

private lemma arrange (v : ℤ) (lo : -2≤v) (hi : v≤2) :
    ∃ z : ℤ, (0≤z ∧ z≤1) ∧ (0≤z+high v ∧ z+high v≤1) ∧
      (0≤z+2*high v-v ∧ z+2*high v-v≤1) ∧ (0≤z+3*high v-v ∧ z+3*high v-v≤1) := by
  interval_cases v <;> first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩

/-- A height-two relation splits into separate relations on its unit and double digits. -/
theorem split_relation {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b))
    (v : Fin n → ℤ) (bd : Box 2 v) (zero : value h v=0) :
    value h (fun i => high (v i))=0 := by
  let u := fun i => high (v i)
  choose z hz using fun i => arrange (v i) (bd i).1 (bd i).2
  apply free (b+value h z) (value h u) ⟨z,fun i => (hz i).1,rfl⟩
  · exact ⟨z+u,fun i => (hz i).2.1,by rw [map_add]; ring⟩
  · refine ⟨z+u+u-v,fun i => ?_,by simp only [map_add,map_sub,zero]; ring⟩
    have e := (hz i).2.2.1
    change 0≤z i+high (v i)+high (v i)-v i ∧ z i+high (v i)+high (v i)-v i≤1
    omega
  · refine ⟨z+u+u+u-v,fun i => ?_,by simp only [map_add,map_sub,zero]; ring⟩
    have e := (hz i).2.2.2
    change 0≤z i+high (v i)+high (v i)+high (v i)-v i ∧
      z i+high (v i)+high (v i)+high (v i)-v i≤1
    omega

private def joinBits (x p q : Fin n → ℤ) (i : Fin n) := if p i=x i then q i else p i

/-- The union of two sets of coordinates flippable from the same word is flippable. -/
private lemma merge_words {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b))
    {x p q : Fin n → ℤ} (hx : Bits x) (hp : Bits p) (hq : Bits q)
    (ep : value h p=value h x) (eq : value h q=value h x) :
    Bits (joinBits x p q) ∧ value h (joinBits x p q)=value h x := by
  let v := p+q-x-x
  have digits (i : Fin n) : (-2≤v i ∧ v i≤2) ∧
      p i+q i-x i-high (v i)=joinBits x p q i := by
    have a := hx i; have a' := hp i; have a'' := hq i
    change (-2≤p i+q i-x i-x i ∧ p i+q i-x i-x i≤2) ∧ _
    dsimp [joinBits,v,high]; split_ifs <;> omega
  have zero := split_relation free v (fun i => (digits i).1)
    (by dsimp [v]; simp only [map_add,map_sub,ep,eq]; omega)
  have ident : p+q-x-(fun i => high (v i))=joinBits x p q := funext fun i => (digits i).2
  refine ⟨fun i => by unfold joinBits; split <;> first | exact hp i | exact hq i,?_⟩
  rw [←ident,map_sub,map_sub,map_add,zero,ep,eq]
  omega

noncomputable def variableCoords (h : Fin n → ℤ) (a : ℤ) : Finset (Fin n) := by
  classical
  exact univ.filter (fun i => ∃ x y, Bits x ∧ Bits y ∧ value h x=a ∧ value h y=a ∧ x i≠y i)

private lemma variable_iff {h : Fin n → ℤ} {a : ℤ} {i : Fin n} :
    i ∈ variableCoords h a ↔ ∃ x y, Bits x ∧ Bits y ∧ value h x=a ∧ value h y=a ∧ x i≠y i := by
  classical
  simp [variableCoords]

private lemma fixed_bit {h : Fin n → ℤ} {x y : Fin n → ℤ} (hx : Bits x) (hy : Bits y)
    (e : value h y=value h x) {i} (fixed : i∉variableCoords h (value h x)) : x i=y i := by
  by_contra ne
  exact fixed (variable_iff.mpr ⟨x,y,hx,hy,rfl,e,ne⟩)

private lemma opposite {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b))
    {x : Fin n → ℤ} (hx : Bits x) :
    ∃ p, Bits p ∧ value h p=value h x ∧ ∀ i∈variableCoords h (value h x), p i≠x i := by
  classical
  suffices aux : ∀ s : Finset (Fin n), s ⊆ variableCoords h (value h x) →
      ∃ p, Bits p ∧ value h p=value h x ∧ ∀ i∈s, p i≠x i by
    exact aux _ (Subset.rfl)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨x,hx,rfl,by simp⟩
  | @insert i s hi ih =>
    intro sub
    obtain ⟨p,hp,ep,diff⟩ := ih fun j hj => sub (mem_insert_of_mem hj)
    obtain ⟨a,c,ha,hc,ea,ec,ne⟩ := variable_iff.mp (sub (mem_insert_self i s))
    have existsWord : ∃ q, Bits q ∧ value h q=value h x ∧ q i≠x i := by
      by_cases e : a i=x i
      · exact ⟨c,hc,ec,fun f => ne (e.trans f.symm)⟩
      · exact ⟨a,ha,ea,e⟩
    obtain ⟨q,hq,eq,di⟩ := existsWord
    obtain ⟨bit,ev⟩ := merge_words free hx hp hq ep eq
    refine ⟨_,bit,ev,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|js
    · dsimp [joinBits]; split <;> assumption
    · simp [joinBits,diff j js]

/-- Any endpoint pair can be reassembled into two midpoint words with the same
coordinatewise sum, even when the original word map has collisions. -/
private lemma midpoint_pair {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b))
    {x y z : Fin n → ℤ} (hx : Bits x) (hy : Bits y) (hz : Bits z)
    (mid : value h x+value h z=2*value h y) :
    ∃ p q, Bits p ∧ Bits q ∧ value h p=value h y ∧ value h q=value h y ∧ p+q=x+z := by
  let v := x+z-y-y
  let u := fun i => high (v i)
  let p := y+u
  let q := x+z-p
  have dig (i : Fin n) : (-2≤v i ∧ v i≤2) ∧ (0≤p i ∧ p i≤1) ∧ (0≤q i ∧ q i≤1) := by
    have a := hx i; have a' := hy i; have a'' := hz i
    dsimp [p,q,u,v,high]; split_ifs <;> omega
  have zero := split_relation free v (fun i => (dig i).1)
    (by dsimp [v]; simp only [map_add,map_sub]; omega)
  have pe : value h p=value h y := by dsimp [p]; rw [map_add]; change value h y+value h (fun i => high (v i))=value h y; omega
  exact ⟨p,q,fun i => (dig i).2.1,fun i => (dig i).2.2,pe,
    by dsimp [q]; rw [map_sub,map_add,pe]; omega,by dsimp [q]; abel⟩

private lemma fixed_midpoint {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b))
    {x y z : Fin n → ℤ} (hx : Bits x) (hy : Bits y) (hz : Bits z)
    (mid : value h x+value h z=2*value h y) {i : Fin n}
    (fixed : i∉variableCoords h (value h y)) : x i=y i := by
  obtain ⟨p,q,hp,hq,ep,eq,sum⟩ := midpoint_pair free hx hy hz mid
  have e := congrFun sum i
  change p i+q i=x i+z i at e
  have := fixed_bit hy hp ep fixed
  have := fixed_bit hy hq eq fixed
  have := hx i; have := hy i; have := hz i
  omega

/-- A nonconstant midpoint has strictly more variable coordinates than an endpoint. -/
theorem variables_grow {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b))
    {x y z : Fin n → ℤ} (hx : Bits x) (hy : Bits y) (hz : Bits z)
    (mid : value h x+value h z=2*value h y) (ne : value h x≠value h y) :
    variableCoords h (value h x) ⊂ variableCoords h (value h y) := by
  classical
  have sub : variableCoords h (value h x) ⊆ variableCoords h (value h y) := by
    intro i hi
    by_contra fixed
    obtain ⟨u,v,hu,hv,eu,ev,neq⟩ := variable_iff.mp hi
    have a := fixed_midpoint free hu hy hz (by rw [eu]; exact mid) fixed
    have b' := fixed_midpoint free hv hy hz (by rw [ev]; exact mid) fixed
    exact neq (a.trans b'.symm)
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨sub,fun eq => ne ?_⟩
  obtain ⟨p,hp,ep,px⟩ := opposite free hx
  obtain ⟨q,hq,eq',qy⟩ := opposite free hy
  have ident : x+p=y+q := by
    funext i
    change x i+p i=y i+q i
    by_cases var : i∈variableCoords h (value h x)
    · have := px i var; have := qy i (eq ▸ var)
      have := hx i; have := hy i; have := hp i; have := hq i
      omega
    · have fixed : i∉variableCoords h (value h y) := eq ▸ var
      have := fixed_bit hx hp ep var
      have := fixed_bit hy hq eq' fixed
      have := fixed_midpoint free hx hy hz mid fixed
      omega
  have e := congrArg (value h) ident
  simp only [map_add,ep,eq'] at e
  omega

/-- The number of variable bits gives n+1 colour classes, each three-free. -/
theorem cube_coloring {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b)) :
    ∃ color : ℤ → Fin (n+1), ∀ a d : ℤ, a∈Cube h b → a+d∈Cube h b → a+2*d∈Cube h b →
      color a=color (a+d) → d=0 := by
  classical
  let color (a : ℤ) : Fin (n+1) := ⟨(variableCoords h (a-b)).card,by
    have := card_le_univ (variableCoords h (a-b)); simp at this; omega⟩
  refine ⟨color,?_⟩
  rintro a d ⟨x,hx,ex⟩ ⟨y,hy,ey⟩ ⟨z,hz,ez⟩ same
  by_contra ne
  have inc := card_lt_card (variables_grow free hx hy hz (by omega) (by omega))
  have e := congrArg Fin.val same
  change (variableCoords h (a-b)).card=(variableCoords h (a+d-b)).card at e
  rw [show a-b=value h x by omega,show a+d-b=value h y by omega] at e
  omega

end Erdos142.HilbertCube
