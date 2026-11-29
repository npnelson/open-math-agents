import TernaryRigidity

/-! Sharp midpoint counts between two endpoint grids in a four-free union
of complete parallel ternary grids. Counts include ordered endpoint words. -/

namespace Erdos142.CrossingTriples
open Finset TernaryRigidity
variable {n : ℕ}

abbrev Letter := Fin 3 × Fin 3 × Fin 3

/-- The two endpoints minus twice the midpoint. Subtracting one from each
digit to centre the alphabet does not change this expression. -/
def defect (p : Letter) : ℤ := (p.1.val:ℤ)+p.2.2.val-2*p.2.1.val

private def labelTable : Fin 3 → Fin 3 → Fin 3 → Fin 6 :=
  ![![![0,1,2],![0,0,1],![0,0,1]],
    ![![2,3,4],![1,2,3],![1,2,2]],
    ![![4,5,4],![3,4,5],![3,3,4]]]

private def label (p : Letter) := labelTable p.1 p.2.1 p.2.2
private def offset : Fin 6 → ℤ := ![-2,-1,0,0,2,2]

private lemma width : ∀ p, -2≤defect p-offset (label p) ∧ defect p-offset (label p)≤2 := by decide
private lemma distinguish : ∀ p q, label p=label q → defect p=defect q → p=q := by decide

/-- A record consists of the middle centre and the three words. For endpoint
centres a,c the arithmetic-progression equation has s=a+c. -/
def records (B : Finset ℤ) (h : Fin n → ℤ) (s : ℤ) : Finset (ℤ × (Fin n → Letter)) :=
  (B ×ˢ univ).filter (fun p => 2*p.1=s+value h (fun i => defect (p.2 i)))

theorem crossing_bound {A : Set ℤ} {h : Fin n → ℤ} (hf : FourFree A)
    (nz : ∀ i,h i≠0) (B : Finset ℤ) (complete : ∀ b∈B,Complete A h b) (s : ℤ) :
    (records B h s).card≤6^n := by
  classical
  let tag (p : ℤ × (Fin n → Letter)) (i : Fin n) := label (p.2 i)
  have inj : Set.InjOn tag (records B h s : Set _) := by
    rintro ⟨b,x⟩ hx ⟨c,y⟩ hy same
    have bx := mem_filter.mp hx
    have cy := mem_filter.mp hy
    have cb := complete b (mem_product.mp bx.1).1
    have cc := complete c (mem_product.mp cy.1).1
    let v (i : Fin n) := defect (x i)
    let w (i : Fin n) := defect (y i)
    let o (i : Fin n) := offset (label (x i))
    have l (i) : label (x i)=label (y i) := congrFun same i
    have vx : Box 2 (v-o) := fun i => width (x i)
    have wy : Box 2 (w-o) := by
      intro i; change -2≤defect (y i)-offset (label (x i)) ∧ defect (y i)-offset (label (x i))≤2
      rw [l]; exact width (y i)
    have off1 : 2*b=s+value h v := bx.2
    have off2 : 2*c=s+value h w := cy.2
    have centers : b=c := by
      apply doubled_centres hf nz cb cc (v:=w-v)
      · intro i; have X := vx i; have Y := wy i
        change -2≤v i-o i ∧ v i-o i≤2 at X
        change -2≤w i-o i ∧ w i-o i≤2 at Y
        change -4≤w i-v i ∧ w i-v i≤4
        omega
      · rw [map_sub]; omega
    have eq := (enlarged_injective hf nz cb cc vx wy (by simp only [map_sub]; omega)).2
    exact Prod.ext centers (funext fun i => distinguish _ _ (l i) (by
      have e := congrFun eq i; change v i-o i=w i-o i at e; change v i=w i; omega))
  have bound := card_le_card_of_injOn (s:=records B h s) (t:=univ) tag (fun _ _ => mem_univ _) inj
  simpa using bound

end Erdos142.CrossingTriples
