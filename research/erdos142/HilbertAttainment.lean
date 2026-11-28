import HilbertDensity
import TernarySharpness

/-! Equality in the interval bound, as a Hilbert cube with repeated directions. -/

namespace Erdos142.HilbertCube
open Finset Erdos142.TernaryRigidity
variable {n : ℕ}

private lemma repeated_value (h : Fin n → ℤ) (x : Fin (n+n) → ℤ) :
    value (Fin.append h h) x=value h (fun i => x (Fin.castAdd n i)+x (Fin.natAdd n i)) := by
  change (∑ i, x i*Fin.append h h i)=∑ i : Fin n, (_+_)*h i
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,add_mul,sum_add_distrib]

theorem repeated_values (h : Fin n → ℤ) :
    values (Fin.append h h) univ 1=values h univ 2 := by
  ext a
  constructor
  · intro e
    obtain ⟨x,hx,rfl⟩ := mem_values.mp e
    refine mem_values.mpr ⟨_,⟨fun i => ?_,by simp⟩,(repeated_value h x).symm⟩
    have := hx.1 (Fin.castAdd n i); have := hx.1 (Fin.natAdd n i)
    omega
  · intro e
    obtain ⟨x,hx,rfl⟩ := mem_values.mp e
    let y i := min (x i) 1
    let z i := x i-y i
    have byz (i) : (0≤y i ∧ y i≤1) ∧ (0≤z i ∧ z i≤1) := by
      have := hx.1 i; dsimp [y,z]; omega
    refine mem_values.mpr ⟨Fin.append y z,⟨?_,by simp⟩,?_⟩
    · intro j; induction j using Fin.addCases with
      | left i => simpa only [Fin.append_left,Nat.cast_one] using (byz i).1
      | right i => simpa only [Fin.append_right,Nat.cast_one] using (byz i).2
    · rw [repeated_value]
      apply congrArg (value h); funext i
      simp only [Fin.append_left,Fin.append_right,z]; omega

theorem sharp_examples (n : ℕ) :
    ∃ (g : Fin (n+n) → ℤ) (c R : ℤ), FourFree (Cube g c) ∧
      (∀ a∈Cube g c, 0≤a ∧ a≤R) ∧ (values g univ 1).card=3^n ∧ 2*R+1=(5:ℤ)^n := by
  classical
  obtain ⟨A,h,b,R,free,pos,core,bounds,span⟩ := radix_attains n
  let S := ∑ i, h i
  let g := Fin.append h h
  let c := b-S
  have subset : Cube g c ⊆ A := by
    intro a ha
    have m : a-c∈values g univ 1 := (values_one (b:=c)).mpr (by rwa [show c+(a-c)=a by omega])
    rw [show g=Fin.append h h from rfl,repeated_values] at m
    obtain ⟨x,hx,ev⟩ := mem_values.mp m
    let v i := x i-1
    have bv : Box 1 v := fun i => by have := hx.1 i; dsimp [v]; omega
    have sum : value h v=value h x-S := by simp [v,value,S,sub_mul,sum_sub_distrib]
    have h0 := core v bv
    rwa [sum,ev,show b+(a-c-S)=a by dsimp [c]; omega] at h0
  refine ⟨g,c,R,fun a d h0 h1 h2 h3 => free a d (subset h0) (subset h1) (subset h2) (subset h3),
    fun a ha => bounds a (subset ha),?_,span⟩
  rw [show g=Fin.append h h from rfl,repeated_values]
  have inj : Function.Injective (fun w : Words (univ : Finset (Fin n)) 2 => value h (extWord w)) := by
    intro x y e
    have B (w : Words (univ : Finset (Fin n)) 2) : Box 2 (extWord w) :=
      fun i => by have := (show Allowed _ 2 (extWord w) from ext_allowed w).1 i; omega
    have same := (enlarged_injective free (fun i => (pos i).ne') core core (B x) (B y)
      (show b+value h (extWord x)=b+value h (extWord y) by exact congrArg (b+·) e)).2
    exact ext_inj same
  rw [values,card_image_of_injective _ inj]
  simp [Words]

end Erdos142.HilbertCube
