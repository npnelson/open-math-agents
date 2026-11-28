import TernaryRigidity

/-! Sharp interval length for complete ternary grids and a one-point exception. -/

namespace Erdos142.TernaryRigidity

open Finset

def radix {n : ℕ} (i : Fin n) : ℤ := 5^i.val

private lemma radix_split {n : ℕ} (v : Fin (n+1) → ℤ) :
    value radix v = v 0+5*value radix (fun j : Fin n => v j.succ) := by
  simp [value,radix,Fin.sum_univ_succ,pow_succ,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private lemma radix_kernel {n : ℕ} (v : Fin n → ℤ) (bd : Box 4 v) (zero : value radix v=0) :
    v=0 := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [radix_split] at zero
    have dv : (5:ℤ) ∣ v 0 := ⟨-value radix (fun j : Fin n => v j.succ),by omega⟩
    have small := bd 0
    have first := Int.eq_zero_of_abs_lt_dvd dv (abs_lt.mpr ⟨by omega,by omega⟩)
    have tail := ih (fun j : Fin n => v j.succ) (fun j => bd j.succ) (by omega)
    funext i
    exact Fin.cases first (fun j => congrFun tail j) i

theorem radix_free (n : ℕ) (b : ℤ) : FourFree (grid b (@radix n)) := by
  apply (grid_free_iff (fun i => by dsimp [radix]; positivity)).mpr
  intro x y hx hy eq
  have h := radix_kernel (x-y) (fun i => by
    have := hx i; have := hy i; change -4≤x i-y i ∧ x i-y i≤4; omega)
    (by rw [map_sub,eq,sub_self])
  exact sub_eq_zero.mp h

theorem radix_span (n : ℕ) : 4*(∑ i : Fin n, radix i)+1=(5:ℤ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ,pow_succ]
    have shift : (∑ i : Fin n, radix i.succ) = 5*∑ i : Fin n, radix i := by
      rw [Finset.mul_sum]; apply sum_congr rfl
      intro i _
      simp [radix,pow_succ,mul_comm]
    rw [shift]
    change 4*(1+5*∑ i : Fin n, radix i)+1=_
    omega

/-- The lower diameter bound is attained, with all coordinates represented. -/
theorem radix_attains (n : ℕ) :
    ∃ (A : Set ℤ) (h : Fin n → ℤ) (b R : ℤ), FourFree A ∧ (∀ i, 0<h i) ∧
      Complete A h b ∧ (∀ x∈A, 0≤x ∧ x≤R) ∧ 2*R+1=(5:ℤ)^n := by
  let s := ∑ i : Fin n, radix i
  refine ⟨grid s radix,radix,s,2*s,radix_free n s,fun i => by dsimp [radix]; positivity,
    fun v hv => ⟨v,hv,rfl⟩,?_,by dsimp [s]; linarith only [radix_span n]⟩
  rintro _ ⟨v,hv,rfl⟩
  have hv1 : -s≤value radix v ∧ value radix v≤ s := by
    dsimp [s,value]
    rw [← Finset.sum_neg_distrib]
    constructor <;> apply sum_le_sum <;> intro i _
    · have := mul_le_mul_of_nonneg_right (hv i).1 (show 0≤radix i by dsimp [radix]; positivity)
      linarith
    · have := mul_le_mul_of_nonneg_right (hv i).2 (show 0≤radix i by dsimp [radix]; positivity)
      linarith
  omega

/-- Three copies are placed with first coordinates 0, 2L and 4L.
Removing the position 2L intercepts every progression crossing the end gaps. -/
def clipped (B : Set ℤ) (L : ℤ) : Set ℤ :=
  {a | a≠2*L ∧ ∃ x∈B, a=x ∨ a=x+2*L ∨ a=x+4*L}

private lemma low_midpoints {L a d x y z w : ℤ} (hL : 0<L)
    (bounds : (0≤x ∧ x≤L) ∧ (0≤y ∧ y≤L) ∧ (0≤z ∧ z≤L) ∧ (0≤w ∧ w≤L))
    (avoids : a≠2*L ∧ a+d≠2*L ∧ a+2*d≠2*L ∧ a+3*d≠2*L)
    (a0 : a=x ∨ a=x+2*L ∨ a=x+4*L)
    (a1 : a+d=y ∨ a+d=y+2*L ∨ a+d=y+4*L)
    (a2 : a+2*d=z ∨ a+2*d=z+2*L ∨ a+2*d=z+4*L)
    (a3 : a+3*d=w ∨ a+3*d=w+2*L ∨ a+3*d=w+4*L) :
    x+z=2*y ∧ y+w=2*z ∧ (x=y → d=0) := by
  rcases a0 with h|h|h <;> rcases a1 with i|i|i <;> rcases a2 with j|j|j <;>
    rcases a3 with k|k|k <;> omega

theorem clipped_free {L : ℤ} {B : Set ℤ} (hL : 0<L) (hs : ∀ x∈B, 0≤x ∧ x≤L)
    (free : FourFree B) : FourFree (clipped B L) := by
  rintro a d ⟨n0,x,hx,ax⟩ ⟨n1,y,hy,ay⟩ ⟨n2,z,hz,az⟩ ⟨n3,w,hw,aw⟩
  obtain ⟨first,second,last⟩ := low_midpoints hL ⟨hs x hx,hs y hy,hs z hz,hs w hw⟩
    ⟨n0,n1,n2,n3⟩ ax ay az aw
  have e : y-x=0 := by
    apply free x (y-x) hx
    · rwa [show x+(y-x)=y by omega]
    · rwa [show x+2*(y-x)=z by omega]
    · rwa [show x+3*(y-x)=w by omega]
  exact last (by omega)

def radius (n : ℕ) : ℤ := ∑ i : Fin n, radix i

private def lowValue {n : ℕ} (w : Fin n → Fin 3) : ℤ :=
  radius n+value radix (ternary w)

private lemma low_bounds {n : ℕ} {x : ℤ} (hx : x ∈ grid (radius n) (@radix n)) :
    0≤x ∧ x≤2*radius n := by
  obtain ⟨v,hv,rfl⟩ := hx
  have low : -radius n≤value radix v := by
    unfold radius
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro i _
    have := mul_le_mul_of_nonneg_right (hv i).1 (show 0≤radix i by dsimp [radix]; positivity)
    linarith
  have high : value radix v≤radius n := by
    change (∑ i, v i * radix i) ≤ ∑ i : Fin n, radix i
    apply sum_le_sum
    intro i _
    have := mul_le_mul_of_nonneg_right (hv i).2 (show 0≤radix i by dsimp [radix]; positivity)
    linarith
  omega

private lemma low_mem {n : ℕ} (w : Fin n → Fin 3) :
    lowValue w ∈ grid (radius n) (@radix n) := ⟨_,ternary_box w,rfl⟩

private lemma low_inj {n : ℕ} : Function.Injective (@lowValue n) := by
  intro v w eq
  have ev : value radix (ternary v)=value radix (ternary w) := add_left_cancel eq
  have z := radix_kernel (ternary v-ternary w) (fun i => by
    have := ternary_box v i; have := ternary_box w i
    change -4≤ternary v i-ternary w i ∧ ternary v i-ternary w i≤4
    omega) (by rw [map_sub,ev,sub_self])
  have same := sub_eq_zero.mp z
  funext i
  apply Fin.ext
  have e := congrFun same i
  dsimp [ternary] at e
  omega

def shortCode {n : ℕ} (p : Fin 3 × (Fin n → Fin 3)) : ℤ :=
  (p.1.val:ℤ)*(4*radius n)+lowValue p.2

/-- A proper rank n+1 ternary grid shortened by two integer positions becomes
four-free after one word is removed. This holds at every rank n+1 ≥ 2. -/
theorem one_hole (n : ℕ) (hn : 0<n) :
    Function.Injective (@shortCode n) ∧
    (∀ p : Fin 3 × (Fin n → Fin 3), 0 ≤ shortCode p ∧ shortCode p ≤ 10*radius n) ∧
    (2*(10*radius n)+1=(5:ℤ)^(n+1)-4) ∧
    FourFree (shortCode '' {p : Fin 3 × (Fin n → Fin 3) | p≠(1,fun _ => 0)}) := by
  let L := 2*radius n
  have pos : 0<L := by
    have h : 0<radius n := Finset.sum_pos (fun i _ => by dsimp [radix]; positivity)
      ⟨⟨0,hn⟩,mem_univ _⟩
    dsimp [L]; omega
  have code (p : Fin 3 × (Fin n → Fin 3)) :
      shortCode p=lowValue p.2+2*L*(p.1.val:ℤ) := by dsimp [shortCode,L]; ring
  have inj : Function.Injective (@shortCode n) := by
    intro p q eq
    rw [code,code] at eq
    have a := low_bounds (low_mem p.2)
    have b := low_bounds (low_mem q.2)
    change 0≤_ ∧ _≤L at a b
    have same : p.1.val=q.1.val := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with le|ge
      · have h : (p.1.val:ℤ)+1≤q.1.val := by exact_mod_cast le
        nlinarith only [mul_le_mul_of_nonneg_left h pos.le,eq,a.2,b.1,pos]
      · have h : (q.1.val:ℤ)+1≤p.1.val := by exact_mod_cast ge
        nlinarith only [mul_le_mul_of_nonneg_left h pos.le,eq,b.2,a.1,pos]
    rw [same] at eq
    exact Prod.ext (Fin.ext same) (low_inj (add_right_cancel eq))
  have belongs (p : Fin 3 × (Fin n → Fin 3)) :
      shortCode p=lowValue p.2 ∨ shortCode p=lowValue p.2+2*L ∨ shortCode p=lowValue p.2+4*L := by
    rw [code]
    have h := p.1.isLt
    interval_cases p.1.val <;> simp
    omega
  have special : shortCode (1,fun _ : Fin n => (0:Fin 3))=2*L := by
    simp [shortCode,lowValue,ternary,value,radius,L]
    ring
  refine ⟨inj,?_,?_,?_⟩
  · intro p
    have h := low_bounds (low_mem p.2)
    rcases belongs p with e|e|e <;> (try dsimp [L] at e) <;> omega
  · have := radix_span n
    rw [pow_succ]
    dsimp [radius]; omega
  · have free := clipped_free pos (fun x hx => low_bounds (n:=n) (x:=x) hx) (radix_free n (radius n))
    have sub : shortCode '' {p : Fin 3 × (Fin n → Fin 3) | p≠(1,fun _ => 0)} ⊆
        clipped (grid (radius n) (@radix n)) L := by
      rintro _ ⟨p,hp,rfl⟩
      exact ⟨fun e => hp (inj (e.trans special.symm)),lowValue p.2,low_mem _,belongs p⟩
    exact fun a d h0 h1 h2 h3 => free a d (sub h0) (sub h1) (sub h2) (sub h3)

end Erdos142.TernaryRigidity
