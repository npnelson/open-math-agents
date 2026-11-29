import RadixCrossing

/-! Realizing the base-five fibre inside a four-term-progression-free set. -/

namespace Erdos142.RadixCrossing
open Finset Erdos142.TernaryRigidity

private lemma macro_free (S : Fin 3 → Set ℤ) (R : ℤ) (hR : 0≤R)
    (bd : ∀ j,∀ x∈S j,-R≤x ∧ x≤R) (free : ∀ j,FourFree (S j)) :
    let L := 4*R+1
    FourFree {x | ∃ j : Fin 3,x-L*(j.val:ℤ)∈S j} := by
  intro L a d ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩
  have pos : 0 < L := by dsimp [L]; omega
  have mid (x y z : ℤ) (u v w : Fin 3) (hx : x-L*(u:ℕ)∈S u)
      (hy : y-L*(v:ℕ)∈S v) (hz : z-L*(w:ℕ)∈S w) (eq : x+z=2*y) :
      (u.val:ℤ)+w.val=2*v.val := by
    have X := bd u _ hx; have Y := bd v _ hy; have Z := bd w _ hz
    have small : |L*((u.val:ℤ)+w.val-2*v.val)|<L := by
      apply abs_lt.mpr; dsimp [L] at *; constructor <;> linarith
    have e := Int.eq_zero_of_abs_lt_dvd (dvd_mul_right L _) small
    rcases mul_eq_zero.mp e with h|h
    · omega
    · omega
  have a1 := mid _ _ _ _ _ _ hi hj hk (by ring)
  have a2 := mid _ _ _ _ _ _ hj hk hl (by ring)
  have ij : i=j := Fin.ext (by have := i.isLt; have := l.isLt; omega)
  have jk : j=k := Fin.ext (by have := i.isLt; have := l.isLt; omega)
  have kl : k=l := Fin.ext (by have := i.isLt; have := l.isLt; omega)
  subst j; subst k; subst l
  apply free i (a-L*(i.val:ℤ)) d hi
  · rwa [show a-L*(i.val:ℤ)+d=a+d-L*(i.val:ℤ) by ring]
  · rwa [show a-L*(i.val:ℤ)+2*d=a+2*d-L*(i.val:ℤ) by ring]
  · rwa [show a-L*(i.val:ℤ)+3*d=a+3*d-L*(i.val:ℤ) by ring]

/-- The base-five fibre occurs between three complete grids in a four-free
integer host. Its admissibility therefore survives the four-free restriction. -/
theorem chain_host (n : ℕ) :
    ∃ (L : ℤ) (A : Set ℤ), |translation n| < L ∧ FourFree A ∧
      ∀ b∈origins n L,Complete A (fun i : Fin (n+1) => 2*radix i) b := by
  let h (i : Fin (n+1)) := 2*radix i
  let shift (j : Fin 3) : ℤ := if j=1 then translation n else 0
  let S (j : Fin 3) := grid (shift j) h
  let R := |translation n|+∑ i,h i
  let L := 4*R+1
  have hp (i) : 0 < h i := by dsimp [h,radix]; positivity
  have hv (u : Fin (n+1) → ℤ) : value h u=2*value radix u := by
    simp [h,value,mul_sum,mul_left_comm]
  have fr (j) : FourFree (S j) := by
    apply (grid_free_iff (fun i => (hp i).ne')).mpr
    intro x y hx hy e
    apply (grid_free_iff (fun i => (show (0:ℤ)<radix i by dsimp [radix]; positivity).ne')).mp
      (radix_free (n+1) 0) x y hx hy
    rw [hv,hv] at e; omega
  have bounded (j) : ∀ x∈S j,-R≤x ∧ x≤R := by
    rintro x ⟨u,hu,rfl⟩
    have sv : -(∑ i,h i)≤value h u ∧ value h u≤∑ i,h i := by
      change _ ≤ ∑ i,u i*h i ∧ (∑ i,u i*h i) ≤ _
      rw [←sum_neg_distrib]; constructor <;> apply sum_le_sum <;> intro i _
      · have a := mul_le_mul_of_nonneg_right (hu i).1 (hp i).le; linarith
      · have a := mul_le_mul_of_nonneg_right (hu i).2 (hp i).le; linarith
    have off : |shift j|≤|translation n| := by dsimp [shift]; split <;> simp
    have := abs_le.mp off; dsimp [R]; omega
  have rpos : 0≤R := add_nonneg (abs_nonneg _) (sum_nonneg (fun i _ => (hp i).le))
  have dist : |translation n| < L := by
    dsimp [L,R]; have := sum_nonneg (s:=univ) (fun i _ => (hp i).le)
    have := abs_nonneg (translation n); omega
  refine ⟨L,_,dist,macro_free S R rpos bounded fr,?_⟩
  intro b hb v bv
  simp only [origins,mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl|rfl
  · exact ⟨0,v,bv,by simp [shift,h]⟩
  · refine ⟨1,v,bv,?_⟩
    change L+translation n+value h v-L*1=translation n+value h v
    ring
  · refine ⟨2,v,bv,?_⟩
    have off : shift 2=0 := if_neg (by decide)
    change 2*L+value h v-L*2=shift 2+value h v
    rw [off]; ring

end Erdos142.RadixCrossing
