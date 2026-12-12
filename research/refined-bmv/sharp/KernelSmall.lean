import KernelCurve

/-! The kernel 2r-r² on a ratio of smaller to larger arguments. -/
namespace SharpBMV.Kernel
open Finset
noncomputable section
variable {I : Type} [Fintype I]

def lowerCurve (t x y : ℝ) :=
  6*(x/t)*(y/t) - 4*(x/t)*(y/t)^2 - 4*(x/t)^2*(y/t) + 3*(x/t)^2*(y/t)^2

theorem lower_rate (x y t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => lowerCurve s x y)
      (-(12/t * ((x/t-(x/t)^2)*(y/t-(y/t)^2)))) t := by
  have hx := ratio x t ht
  have hy := ratio y t ht
  have h₁ := ((hx.const_mul (6:ℝ)).mul hy).sub ((hx.const_mul (4:ℝ)).mul (hy.fun_pow 2))
  have h₂ := h₁.sub (((hx.fun_pow 2).const_mul (4:ℝ)).mul hy)
  have h := h₂.add (((hx.fun_pow 2).const_mul (3:ℝ)).mul (hy.fun_pow 2))
  exact h.congr_deriv (by ring)

def rel (a b : ℝ) := phi (min a b / max a b)

theorem lower (u : I → ℝ) (hu : ∀ i, u i ∈ Set.Ioc (0:ℝ) 1) :
    Good (fun i j => rel (u i) (u j)) := by
  have ht : Good (fun i j => lowerCurve 1 (u i) (u j)) := by
    have h := ((rank (fun i => 3*u i-2*(u i)^2)).mul (r:=2/3) (by norm_num)).add
      ((rank (fun i => (u i)^2)).mul (r:=1/3) (by norm_num))
    convert h using 1
    funext i j
    unfold lowerCurve
    ring
  have he (i j : I) : rel (u i) (u j) = lowerCurve (max (u i) (u j)) (u i) (u j) := by
    unfold lowerCurve rel phi
    rcases le_total (u i) (u j) with h|h
    · rw [max_eq_right h,min_eq_left h,div_self (hu j).1.ne']
      ring
    · rw [max_eq_left h,min_eq_right h,div_self (hu i).1.ne']
      ring
  simp_rw [he]
  exact flow u hu (fun t i j => lowerCurve t (u i) (u j))
    (fun t i j => 12/t*((u i/t-(u i/t)^2)*(u j/t-(u j/t)^2))) ht
    (fun t h i j => lower_rate _ _ _ h.1)
    (fun t h => (rank (fun i => u i/t-(u i/t)^2)).mul (div_nonneg (by norm_num) h.1.le))

def low (a b c : ℝ) :=
  if a ≤ b ∧ a ≤ c then anchor a b c * rel b c else 0

theorem rel_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    rel (a/b) (a/c) = rel b c := by
  unfold rel
  rcases le_total b c with h|h
  · have ht := div_le_div_of_nonneg_left ha.le hb h
    rw [max_eq_left ht,min_eq_right ht,max_eq_right h,min_eq_left h]
    congr 1
    field_simp
  · have ht := div_le_div_of_nonneg_left ha.le hc h
    rw [max_eq_right ht,min_eq_left ht,max_eq_left h,min_eq_right h]
    congr 1
    field_simp

theorem low_good {a : ℝ} (ha : 0 < a) (u : I → ℝ) (hu : ∀ i, 0 < u i) :
    Good (fun i j => low a (u i) (u j)) := by
  let v := fun i => if a ≤ u i then a/u i else 1
  have hv (i) : v i ∈ Set.Ioc (0:ℝ) 1 := by
    unfold v
    split
    · exact ⟨div_pos ha (hu i),(div_le_one (hu i)).mpr (by assumption)⟩
    · simp
  have h := lower v hv
  have hw := (h.scale (fun i => if a ≤ u i then a*(u i-a)*(u i+a) else 0)).add
    (h.scale (fun i => if a ≤ u i then 2*a*(u i-a)*u i else 0))
  convert hw using 1
  funext i j
  by_cases hi : a ≤ u i <;> by_cases hj : a ≤ u j <;>
    simp [low,anchor,hi,hj,v,rel_inv ha (hu i) (hu j)]
  ring

#print axioms low_good
end
end SharpBMV.Kernel
