import CrossingSharpness
import CrossingProjection

/-! Three parallel grids with exponentially many carries, all nonzero
carries separated by one weighted sum of digits. -/

namespace Erdos142.CrossingBlocks
open Finset Erdos142.TernaryRigidity Erdos142.CrossingTriples Erdos142.CrossingRotation
variable {m : ℕ}

attribute [local simp] Fin.addCases_left Fin.addCases_right

@[local simp] private lemma appended {α : Type*} (l r : Fin m → α) (i : Fin m) :
    Fin.addCases (motive:=fun _ => α) l r (i.addNat m)=r i := by
  rw [← Fin.natAdd_eq_addNat]; exact Fin.addCases_right _

private def origins : Finset ℤ := {0,27,52}
private def alphabet := ((origins ×ˢ ((Icc (-1) 1 : Finset ℤ) ×ˢ Icc (-1) 1)).image
  (fun p => p.1+p.2.1+5*p.2.2))
private lemma local_bd : ∀ x∈alphabet,-6≤x ∧ x≤60 := by decide
private lemma local_pair : ∀ x∈alphabet,∀ y∈alphabet,
    2*y-x∈alphabet → 3*y-2*x∈alphabet → x=y := by decide
private lemma free (m : ℕ) : FourFree (alphabetSet alphabet m : Set ℤ) := by
  apply alphabet_four_free _ _ local_bd
  intro x hx y hy z hz w hw eq1 eq2
  apply local_pair x hx y hy
  · rwa [show 2*y-x=z by omega]
  · rwa [show 3*y-2*x=w by omega]

def blockAxes (m : ℕ) : Fin (m+m) → ℤ := Fin.addCases scale (fun i => 5*scale i)
def certificate (m : ℕ) : Fin (m+m) → ℚ := Fin.addCases (fun _ => 1) (fun _ => 5)
def centres (m : ℕ) := origins.image (fun b => digitSum (fun _ : Fin m => b))
private def combine (v : Fin (m+m) → ℤ) (i : Fin m) := v (Fin.castAdd m i)+5*v (Fin.natAdd m i)

private lemma blocked (v : Fin (m+m) → ℤ) : value (blockAxes m) v=digitSum (combine v) := by
  simp only [value,AddMonoidHom.coe_mk,ZeroHom.coe_mk,digitSum]
  rw [Fin.sum_univ_add,←sum_add_distrib]
  apply sum_congr rfl; intro i _; simp [blockAxes,combine]; ring

private lemma projected (v : Fin (m+m) → ℤ) : dot (certificate m) v=∑ i,((combine v i:ℤ):ℚ) := by
  rw [dot,Fin.sum_univ_add,←sum_add_distrib]
  apply sum_congr rfl; intro i _; simp [combine,certificate]

theorem certificate_energy (m : ℕ) : energy (certificate m)=26*m := by
  simp [energy,Fin.sum_univ_add,certificate]; ring

private lemma complete (b) (hb : b∈centres m) : Complete (alphabetSet alphabet m : Set ℤ) (blockAxes m) b := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  intro v hv
  have mem (i : Fin m) : a+combine v i∈alphabet := mem_image.mpr ⟨(a,v (Fin.castAdd m i),v (Fin.natAdd m i)),
    mem_product.mpr ⟨ha,mem_product.mpr ⟨mem_Icc.mpr (hv _),mem_Icc.mpr (hv _)⟩⟩,by dsimp [combine]; ring⟩
  refine mem_image.mpr ⟨fun i => ⟨_,mem i⟩,mem_univ _,?_⟩
  rw [blocked]; change digitSum ((fun _ : Fin m => a)+combine v)=_
  exact map_add _ _ _

private lemma origin_defects : ∀ a∈origins,∀ b∈origins,∀ c∈origins,
    2*b-a-c=0 ∨ 2≤|2*b-a-c| := by decide

/-- Every nonzero admissible coordinate defect has a projection of magnitude
at least 2m, independent of its representation and of the centre ordering. -/
theorem all_separated {v : Fin (m+m) → ℤ} (hv : v∈possibleCarries (centres m) (blockAxes m)) :
    v=0 ∨ 2*(m:ℚ)≤|dot (certificate m) v| := by
  obtain ⟨w,_,repr⟩ := mem_image.mp (mem_filter.mp hv).1
  have small (i) : -4≤v i ∧ v i≤4 := by
    have e := congrFun repr i; change ((w i).val:ℤ)-4=v i at e
    have := (w i).isLt; omega
  obtain ⟨⟨⟨a,b⟩,c⟩,mem,eq⟩ := mem_image.mp (mem_filter.mp hv).2
  obtain ⟨a',ha,rfl⟩ := mem_image.mp (mem_product.mp (mem_product.mp mem).1).1
  obtain ⟨b',hb,rfl⟩ := mem_image.mp (mem_product.mp (mem_product.mp mem).1).2
  obtain ⟨c',hc,rfl⟩ := mem_image.mp (mem_product.mp mem).2
  let j := 2*b'-a'-c'
  have boundOrigin : ∀ x∈origins,0≤x ∧ x≤52 := by decide
  have jbd : -104≤j ∧ j≤104 := by
    have := boundOrigin _ ha; have := boundOrigin _ hb; have := boundOrigin _ hc; dsimp [j]; omega
  have ids : combine v=(fun _ => j) := by
    apply sub_eq_zero.mp
    apply digit_kernel
    · intro i; have := small (Fin.castAdd m i); have := small (Fin.natAdd m i)
      change -256<(v (Fin.castAdd m i)+5*v (Fin.natAdd m i))-j ∧
        (v (Fin.castAdd m i)+5*v (Fin.natAdd m i))-j<256; omega
    · change value scale (combine v-(fun _ => j))=0; rw [map_sub]
      change digitSum (combine v)-digitSum (fun _ => j)=0
      change 2*digitSum (fun _ => b')-digitSum (fun _ => a')-digitSum (fun _ => c')=value (blockAxes m) v at eq
      rw [blocked] at eq
      have same : digitSum (fun _ : Fin m => j)=2*digitSum (fun _ : Fin m => b')-
          digitSum (fun _ : Fin m => a')-digitSum (fun _ : Fin m => c') := by
        simp [j,digitSum,value,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
      omega
  rcases origin_defects _ ha _ hb _ hc with zero|large
  · left; funext i
    have pair (a : Fin m) : v (Fin.castAdd m a)=0 ∧ v (Fin.natAdd m a)=0 := by
      have e := congrFun ids a; change v (Fin.castAdd m a)+5*v (Fin.natAdd m a)=j at e
      have := small (Fin.castAdd m a); change j=0 at zero; omega
    exact Fin.addCases (fun a => (pair a).1) (fun a => (pair a).2) i
  · right; rw [projected,ids]; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,abs_mul,
      abs_of_nonneg (show (0:ℚ) ≤ (m:ℚ) by positivity)]
    have hj : (2:ℚ)≤|(j:ℚ)| := by exact_mod_cast large
    nlinarith only [mul_le_mul_of_nonneg_left hj (show (0:ℚ) ≤ (m:ℚ) by positivity)]

private def choiceWord (f : Fin m → Fin 2) : Fin (m+m) → ℤ :=
  Fin.addCases (fun i => if f i=0 then 2 else -3) (fun i => (f i).val)

private lemma choices (f : Fin m → Fin 2) : choiceWord f∈possibleCarries (centres m) (blockAxes m) := by
  let v := choiceWord f
  have bd (i) : -4≤v i ∧ v i≤4 := by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simp only [v,choiceWord,Fin.addCases_left]; split <;> decide
    · have := (f a).isLt; simp [v,choiceWord]; omega
  let w (i : Fin (m+m)) : Fin 9 := ⟨(v i+4).toNat,by have := bd i; omega⟩
  have present (a : ℤ) (ha : a∈origins) : digitSum (fun _ : Fin m => a)∈centres m :=
    mem_image.mpr ⟨a,ha,rfl⟩
  have same : combine v=fun _ => 2 := by
    funext i
    have e : f i=0 ∨ f i=1 := by have := (f i).isLt; omega
    rcases e with e|e <;> simp [combine,v,choiceWord,e]
  refine mem_filter.mpr ⟨mem_image.mpr ⟨w,mem_univ _,?_⟩, mem_image.mpr
    ⟨((digitSum (fun _ : Fin m => 0),digitSum (fun _ : Fin m => 27)),digitSum (fun _ : Fin m => 52)),
    mem_product.mpr ⟨mem_product.mpr ⟨present _ (by decide),present _ (by decide)⟩,present _ (by decide)⟩,?_⟩⟩
  · funext i; change ((w i).val:ℤ)-4=v i; dsimp [w]; have := bd i; omega
  · change 2*digitSum (fun _ : Fin m => 27)-digitSum (fun _ : Fin m => 0)-digitSum (fun _ : Fin m => 52)=value (blockAxes m) v
    rw [blocked,same]; simp [digitSum,value,←Finset.mul_sum]; ring

theorem many_carries (m : ℕ) : 2^m≤(possibleCarries (centres m) (blockAxes m)).card := by
  have inj : Function.Injective (@choiceWord m) := by
    intro f g eq; funext i; apply Fin.ext
    have e := congrFun eq (Fin.natAdd m i); simpa [choiceWord] using e
  simpa using card_le_card_of_injOn (s:=univ) choiceWord (fun f _ => choices f) inj.injOn

theorem block_host (m : ℕ) :
    ∃ A : Finset ℤ, FourFree (A:Set ℤ) ∧ ∀ b∈centres m,Complete (A:Set ℤ) (blockAxes m) b :=
  ⟨_,free m,complete⟩

/-- A single set of words meets every crossing with nonzero centre defect,
independently of the common difference. -/
theorem block_crossing_cover (m : ℕ) (hm : 0 < m) :
    ∃ E : Finset (Fin (m+m) → Fin 3),
      (E.card:ℚ) ≤ (3:ℚ)^(m+m)*(208/(3*(m:ℚ))) ∧
      ∀ a∈centres m,∀ b∈centres m,∀ c∈centres m,2*b≠a+c →
        ∀ (x y z : Fin (m+m) → Fin 3) (k : ℤ),
          b+value (blockAxes m) (ternary y)=a+value (blockAxes m) (ternary x)+k →
          c+value (blockAxes m) (ternary z)=b+value (blockAxes m) (ternary y)+k →
          x∈E ∨ y∈E ∨ z∈E := by
  have pos : (0:ℚ) < m := by exact_mod_cast hm
  refine ⟨outliers (certificate m) (2*m),?_,?_⟩
  · have bound := outlier_bound (certificate m) (L:=2*(m:ℚ)) (by positivity)
    rw [certificate_energy] at bound
    convert bound using 1
    field_simp
    ring
  · intro a ha b hb c hc ne x y z k first second
    apply projected_hit
    rcases all_separated (carry_mem ha hb hc first second) with zero|large
    · have e := congrArg (value (blockAxes m)) zero
      simp only [carry,map_add,map_sub,map_zero] at e
      omega
    · exact large

end Erdos142.CrossingBlocks
