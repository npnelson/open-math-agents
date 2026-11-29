import CrossingTriples

/-! A radix product attaining the crossing count with a three-free centre set. -/

namespace Erdos142.CrossingTriples
open Finset TernaryRigidity
variable {n : ℕ}

private def C : Finset ℤ := {0,18,23,40}
private def D : Finset ℤ := {-2,0,2,16,18,20,21,23,25,38,40,42}
def scale (i : Fin n) : ℤ := 256^i.val
def digitSum (v : Fin n → ℤ) := value scale v
def alphabetSet (E : Finset ℤ) (n : ℕ) : Finset ℤ :=
  univ.image (fun v : Fin n → ↥E => digitSum (fun i => (v i).val))

lemma digit_kernel (v : Fin n → ℤ) (small : ∀ i,-256<v i ∧ v i<256)
    (zero : digitSum v=0) : v=0 := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have expand : digitSum v=v 0+256*digitSum (fun i : Fin n => v i.succ) := by
      simp [digitSum,value,scale,Fin.sum_univ_succ,pow_succ,Finset.mul_sum]
      apply sum_congr rfl; intros; ring
    have dv : (256:ℤ)∣v 0 := ⟨-digitSum (fun i : Fin n => v i.succ),by omega⟩
    have first := Int.eq_zero_of_abs_lt_dvd dv (abs_lt.mpr (small 0))
    have tail := ih (fun i : Fin n => v i.succ) (fun i => small _) (by omega)
    funext i; exact Fin.cases first (fun j => congrFun tail j) i

private lemma lift_midpoint (x y z : Fin n → ℤ)
    (bounds : ∀ i,-6≤x i ∧ x i≤60 ∧ -6≤y i ∧ y i≤60 ∧ -6≤z i ∧ z i≤60)
    (mid : digitSum x+digitSum z=2*digitSum y) : ∀ i,x i+z i=2*y i := by
  have eq := digit_kernel (x+z-y-y) (fun i => by
    have := bounds i; change -256<x i+z i-y i-y i ∧ x i+z i-y i-y i<256; omega)
    (by change value scale (x+z-y-y)=0; simp only [map_sub,map_add]; dsimp [digitSum] at mid; omega)
  intro i; have e := congrFun eq i; change x i+z i-y i-y i=0 at e; omega

private lemma boundsD : ∀ x∈D,-6≤x ∧ x≤60 := by decide
private lemma localFree : ∀ a∈D, ∀ b∈D, ∀ c∈D, ∀ e∈D,
    a+c=2*b → b+e=2*c → a=b := by decide

lemma alphabet_four_free (n : ℕ) (E : Finset ℤ) (bd : ∀ x∈E,-6≤x ∧ x≤60)
    (ff : ∀ a∈E,∀ b∈E,∀ c∈E,∀ e∈E,a+c=2*b → b+e=2*c → a=b) :
    FourFree (alphabetSet E n : Set ℤ) := by
  intro a d ha hb hc he
  obtain ⟨x,_,h0⟩ := mem_image.mp ha
  obtain ⟨y,_,h1⟩ := mem_image.mp hb
  obtain ⟨z,_,h2⟩ := mem_image.mp hc
  obtain ⟨w,_,h3⟩ := mem_image.mp he
  have p := lift_midpoint (fun i => (x i).val) (fun i => (y i).val) (fun i => (z i).val)
    (fun i => ⟨(bd _ (x i).property).1,(bd _ (x i).property).2,
      (bd _ (y i).property).1,(bd _ (y i).property).2,bd _ (z i).property⟩)
    (by rw [h0,h1,h2]; ring)
  have q := lift_midpoint (fun i => (y i).val) (fun i => (z i).val) (fun i => (w i).val)
    (fun i => ⟨(bd _ (y i).property).1,(bd _ (y i).property).2,
      (bd _ (z i).property).1,(bd _ (z i).property).2,bd _ (w i).property⟩)
    (by rw [h1,h2,h3]; ring)
  have same : x=y := funext fun i => Subtype.ext (ff _ (x i).property _ (y i).property
    _ (z i).property _ (w i).property (p i) (q i))
  subst y; omega

private lemma host_free (n : ℕ) : FourFree (alphabetSet D n : Set ℤ) :=
  alphabet_four_free n D boundsD localFree

private def axes (i : Fin n) := 2*scale i
private lemma axes_value (u : Fin n → ℤ) : value axes u=2*digitSum u := by
  simp [axes,digitSum,value,mul_sum]; apply sum_congr rfl; intros; ring

private lemma complete_examples (b : ℤ) (hb : b∈alphabetSet C n) :
    Complete (alphabetSet D n : Set ℤ) (@axes n) b := by
  obtain ⟨c,_,rfl⟩ := mem_image.mp hb
  intro u hu
  have each (i) : (c i).val+2*u i∈D := by
    have localD : ∀ a∈C,∀ j : Fin 3,a+2*((j.val:ℤ)-1)∈D := by decide
    have bd := hu i
    let j : Fin 3 := ⟨(u i+1).toNat,by omega⟩
    have e : (j.val:ℤ)-1=u i := by dsimp [j]; omega
    simpa [e] using localD _ (c i).property j
  refine mem_image.mpr ⟨fun i => ⟨_,each i⟩,mem_univ _,?_⟩
  change digitSum (fun i => (c i).val+2*u i)=digitSum (fun i => (c i).val)+value axes u
  simp [digitSum,value,axes,add_mul,sum_add_distrib]; congr 1
  funext i; ring

private def localRows := (C ×ˢ (univ : Finset Letter)).filter (fun p => 2*p.1=40+2*defect p.2)
private lemma six : localRows.card=6 := by decide

private lemma centres_three_free (a b c : ℤ) (ha : a∈alphabetSet C n)
    (hb : b∈alphabetSet C n) (hc : c∈alphabetSet C n) (eq : a+c=2*b) : a=b := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  obtain ⟨z,_,rfl⟩ := mem_image.mp hc
  have bd : ∀ x∈C,-6≤x ∧ x≤60 := by decide
  have p := lift_midpoint _ _ _ (fun i => ⟨(bd _ (x i).property).1,(bd _ (x i).property).2,
    (bd _ (y i).property).1,(bd _ (y i).property).2,bd _ (z i).property⟩) eq
  have cf : ∀ a∈C,∀ b∈C,∀ c∈C,a+c=2*b → a=b := by decide
  have same : x=y := funext fun i => Subtype.ext (cf _ (x i).property _ (y i).property
    _ (z i).property (p i))
  rw [same]

/-- Sharp at every positive rank, even with both endpoint centres present
and the whole set of centres free of nonconstant three-term progressions. -/
theorem sharp_crossing (n : ℕ) (hn : 0<n) :
    ∃ (A : Finset ℤ) (B : Finset ℤ) (h : Fin n → ℤ) (a c : ℤ),
      FourFree (A:Set ℤ) ∧ (∀ i,h i≠0) ∧ (∀ b∈B,Complete (A:Set ℤ) h b) ∧
      a∈B ∧ c∈B ∧ a≠c ∧
      (∀ x∈B,∀ y∈B,∀ z∈B,x+z=2*y → x=y) ∧ (records B h (a+c)).card=6^n := by
  classical
  let B := alphabetSet C n
  let c := digitSum (fun _ : Fin n => 40)
  have nz (i : Fin n) : axes i≠0 := by dsimp [axes,scale]; positivity
  have cm : c∈B := mem_image.mpr ⟨fun _ => ⟨40,by decide⟩,mem_univ _,rfl⟩
  have zm : (0:ℤ)∈B := mem_image.mpr ⟨fun _ => ⟨0,by decide⟩,mem_univ _,by simp [digitSum,value]⟩
  have ne : 0≠c := by
    intro eq
    have z := digit_kernel (fun _ : Fin n => 40) (by intro; decide) eq.symm
    have e := congrFun z ⟨0,hn⟩; norm_num at e
  refine ⟨_,B,axes,0,c,host_free n,nz,complete_examples,zm,cm,ne,
    fun x hx y hy z hz => centres_three_free x y z hx hy hz,?_⟩
  apply le_antisymm (crossing_bound (host_free n) nz B complete_examples _)
  let f (p : Fin n → ↥localRows) := (digitSum (fun i => (p i).val.1),fun i => (p i).val.2)
  have belongs (p : Fin n → ↥localRows) : f p∈records B axes (0+c) := by
    have centre (i) : (p i).val.1∈C := (mem_product.mp (mem_filter.mp (p i).property).1).1
    have localEq (i) : 2*(p i).val.1=40+2*defect (p i).val.2 := (mem_filter.mp (p i).property).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image.mpr
      ⟨fun i => ⟨_,centre i⟩,mem_univ _,rfl⟩,mem_univ _⟩,?_⟩
    simp only [f,zero_add,axes_value]; dsimp [c,digitSum,value]
    rw [mul_sum,mul_sum,←sum_add_distrib]; apply sum_congr rfl
    intro i _; linear_combination (scale i)*localEq i
  have inject : Function.Injective f := by
    intro p q eq
    have snd := congrArg Prod.snd eq
    funext i; apply Subtype.ext; apply Prod.ext _ (congrFun snd i)
    have eqp := (mem_filter.mp (p i).property).2
    have eqq := (mem_filter.mp (q i).property).2
    have letter : (p i).val.2=(q i).val.2 := congrFun snd i
    change 2*(p i).val.1=40+2*defect (p i).val.2 at eqp
    change 2*(q i).val.1=40+2*defect (q i).val.2 at eqq
    rw [letter] at eqp; omega
  have count := card_le_card_of_injOn (s:=univ) f (fun p _ => belongs p) inject.injOn
  simpa [six] using count

end Erdos142.CrossingTriples
