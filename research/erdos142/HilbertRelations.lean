import HilbertCube

/-! Minimal signed relations in a four-free cube and their restrictions on all pair sums. -/

namespace Erdos142.HilbertCube

open Finset Erdos142.TernaryRigidity
variable {n : ℕ}

def supp (v : Fin n → ℤ) : Finset (Fin n) := univ.filter (fun i => v i≠0)

@[simp] theorem mem_supp {v : Fin n → ℤ} {i} : i∈supp v ↔ v i≠0 := by simp [supp]

theorem supp_nonempty {v : Fin n → ℤ} (ne : v≠0) : (supp v).Nonempty := by
  by_contra! e
  apply ne; funext i
  have := show i∉supp v by simp [e]
  simpa using this

def Signed (h : Fin n → ℤ) (J : Finset (Fin n)) (v : Fin n → ℤ) : Prop :=
  Box 1 v ∧ value h v=0 ∧ supp v ⊆ J

def Primitive (h r : Fin n → ℤ) : Prop :=
  Box 1 r ∧ value h r=0 ∧ r≠0 ∧
    ∀ v, Signed h (supp r) v → v≠0 → supp r ⊆ supp v

theorem exists_primitive {h : Fin n → ℤ} {J : Finset (Fin n)}
    (dep : ∃ v, Signed h J v ∧ v≠0) : ∃ r, Primitive h r ∧ supp r ⊆ J := by
  classical
  let P (k : ℕ) := ∃ v, Signed h J v ∧ v≠0 ∧ (supp v).card=k
  have ex : ∃ k, P k := by obtain ⟨v,hv,ne⟩ := dep; exact ⟨_,v,hv,ne,rfl⟩
  obtain ⟨r,hr,ne,size⟩ := Nat.find_spec ex
  refine ⟨r,⟨hr.1,hr.2.1,ne,?_⟩,hr.2.2⟩
  intro v hv vn
  have small := Nat.find_min' ex (show P (supp v).card from
    ⟨v,⟨hv.1,hv.2.1,hv.2.2.trans hr.2.2⟩,vn,rfl⟩)
  have eq := Finset.eq_of_subset_of_card_le hv.2.2 (size ▸ small)
  exact eq ▸ Subset.rfl

private lemma high_agree {r v : ℤ} (hr : -1≤r ∧ r≤1) (hv : -1≤v ∧ v≤1) :
    high (r+v)=(if r=v then r else 0) := by
  dsimp [high]; split_ifs <;> omega

private lemma agree_relation {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b))
    {r v : Fin n → ℤ} (pr : Primitive h r) (bd : Box 1 v) (zero : value h v=0) :
    let p i := if r i=v i then r i else 0
    Signed h (supp r) p := by
  let p i := if r i=v i then r i else 0
  have eq : (fun i => high ((r+v) i))=p := funext fun i => high_agree (pr.1 i) (bd i)
  have z := split_relation free (r+v) (fun i => by
    have := pr.1 i; have := bd i
    change -2≤r i+v i ∧ r i+v i≤2; omega) (by rw [map_add,pr.2.1,zero,add_zero])
  rw [eq] at z
  refine ⟨fun i => by dsimp [p]; split <;> first | exact pr.1 i | decide,z,?_⟩
  intro i hi
  simp only [mem_supp] at hi ⊢
  dsimp [p] at hi
  split at hi <;> simp_all

theorem primitive_signed {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b))
    {r v : Fin n → ℤ} (pr : Primitive h r) (bd : Box 1 v) (zero : value h v=0) :
    ∃ k : ℤ, ∀ i∈supp r, v i=k*r i := by
  classical
  have decideSide (w : Fin n → ℤ) (bw : Box 1 w) (zw : value h w=0) :
      (∀ i∈supp r, w i=r i) ∨ (∀ i∈supp r, w i≠r i) := by
    let p i := if r i=w i then r i else 0
    have rel : Signed h (supp r) p := agree_relation free pr bw zw
    by_cases ez : p=0
    · right; intro i hi e
      have ev := congrFun ez i
      simp [p,e] at ev
      exact mem_supp.mp hi ev
    · left; intro i hi
      have hit := mem_supp.mp (pr.2.2.2 p rel ez hi)
      by_contra neq
      simp [p,Ne.symm neq] at hit
  rcases decideSide v bd zero with same|different
  · exact ⟨1,by simpa using same⟩
  have bn : Box 1 (-v) := fun i => by
    have := bd i; change -1 ≤ -(v i) ∧ -(v i) ≤ 1; omega
  rcases decideSide (-v) bn (by rw [map_neg,zero,neg_zero]) with opp|other
  · exact ⟨-1,fun i hi => by have := opp i hi; change -(v i)=r i at this; omega⟩
  · refine ⟨0,fun i hi => ?_⟩
    have a := different i hi
    have c := other i hi
    have := mem_supp.mp hi; have := pr.1 i; have := bd i
    change -(v i)≠r i at c
    omega

theorem primitive_double {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b))
    {r v : Fin n → ℤ} (pr : Primitive h r) (bd : Box 2 v) (zero : value h v=0) :
    ∃ k : ℤ, ∀ i∈supp r, v i=k*r i := by
  let p i := high (v i)
  let q := v-p-p
  have z : value h p=0 := split_relation free v bd zero
  have B (i : Fin n) : (-1≤p i ∧ p i≤1) ∧ (-1≤q i ∧ q i≤1) := by
    have := bd i
    change (-1≤high (v i) ∧ high (v i)≤1) ∧ (-1≤v i-high (v i)-high (v i) ∧ v i-high (v i)-high (v i)≤1)
    unfold high; split_ifs <;> omega
  obtain ⟨k,hk⟩ := primitive_signed free pr (fun i => (B i).1) z
  obtain ⟨l,hl⟩ := primitive_signed free pr (v:=q) (fun i => (B i).2)
    (by dsimp [q]; rw [map_sub,map_sub,zero,z]; simp)
  refine ⟨l+2*k,fun i hi => ?_⟩
  have e := hl i hi; change v i-p i-p i=l*r i at e
  rw [hk i hi] at e
  linear_combination e

end Erdos142.HilbertCube
