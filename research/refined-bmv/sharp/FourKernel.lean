import KernelFinal

/-! The two kernels for the reversed counts 4,3. -/
namespace SharpBMV.Four
open Finset Kernel
noncomputable section
variable {I : Type} [Fintype I]

def poly (a b c : ℝ) :=
  a^4+b^4+c^4 + a^3*(b+c)+b^3*(a+c)+c^3*(a+b) +
  a*b*c*(a+b+c) - 4*(a^2*b^2+b^2*c^2+c^2*a^2)

def profile (t x y : ℝ) :=
  (1/t) * (15/2 - 5/2*(x/t)^2 - 5/2*(y/t)^2 + 3/2*(x/t)^2*(y/t)^2)

private theorem rate (x y t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => profile s x y)
      (-(15/2/t^2*((1-(x/t)^2)*(1-(y/t)^2)))) t := by
  have hx := (ratio x t ht).fun_pow 2
  have hy := (ratio y t ht).fun_pow 2
  have h := (ratio 1 t ht).mul ((((hasDerivAt_const t (15/2:ℝ)).sub
    (hx.const_mul (5/2:ℝ))).sub (hy.const_mul (5/2:ℝ))).add
      ((hx.const_mul (3/2:ℝ)).mul hy))
  exact h.congr_deriv (by simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply]; ring)

theorem profile_good (u : I → ℝ) (hu : ∀ i, u i ∈ Set.Ioc (0:ℝ) 1) :
    Good (fun i j => profile (max (u i) (u j)) (u i) (u j)) := by
  have ht : Good (fun i j => profile 1 (u i) (u j)) := by
    have h := ((rank (fun i => 3-(u i)^2)).mul (r:=5/6) (by norm_num)).add
      ((rank (fun i => (u i)^2)).mul (r:=2/3) (by norm_num))
    convert h using 1
    funext i j
    unfold profile
    ring
  exact flow u hu (fun t i j => profile t (u i) (u j))
    (fun t i j => 15/2/t^2*((1-(u i/t)^2)*(1-(u j/t)^2))) ht
    (fun t h i j => rate _ _ _ h.1)
    (fun t _ => (rank (fun i => 1-(u i/t)^2)).mul (div_nonneg (by norm_num) (sq_nonneg _)))

def minor (a b c : ℝ) :=
  if a ≤ b ∧ a ≤ c then
    a^2*(b-a)*(c-a)*(profile (max (a/b) (a/c)) (a/b) (a/c) + rel (a/b) (a/c))
  else 0

theorem minor_good {a : ℝ} (ha : 0 < a) (u : I → ℝ) (hu : ∀ i, 0 < u i) :
    Good (fun i j => minor a (u i) (u j)) := by
  let v := fun i => if a ≤ u i then a/u i else 1
  have hv (i) : v i ∈ Set.Ioc (0:ℝ) 1 := by
    unfold v
    split
    · exact ⟨div_pos ha (hu i),(div_le_one (hu i)).mpr (by assumption)⟩
    · simp
  have hw := ((profile_good v hv).add (lower v hv)).scale
    (fun i => if a ≤ u i then a*(u i-a) else 0)
  convert hw using 1
  funext i j
  by_cases hi : a ≤ u i <;> by_cases hj : a ≤ u j <;> simp only [minor,hi,hj,v,ite_true,ite_false,true_and,false_and,mul_zero,zero_mul]
  ring

def q (t : ℝ) := 3-t-t^2
def w (t : ℝ) := (1-t)^2/t
def z (t : ℝ) := (1-t)*(1-t)/q t * (1+3/t)

private theorem qp {t : ℝ} (h : t ∈ Set.Ioc (0:ℝ) 1) : 0 < q t := by
  unfold q
  nlinarith [h.1,h.2]

private theorem dec_w {x y : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (hy : y ∈ Set.Ioc (0:ℝ) 1) (h : x ≤ y) : w y ≤ w x :=
  div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (by linarith) 2)
    hx.1 h

private theorem dec_z {x y : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (hy : y ∈ Set.Ioc (0:ℝ) 1) (h : x ≤ y) : z y ≤ z x := by
  have he : (1-y)/q y ≤ (1-x)/q x := by
    rw [div_le_div_iff₀ (qp hy) (qp hx)]
    have ht : (1-x)*q y - (1-y)*q x = (y-x)*(1+(1-x)*(1-y)) := by
      unfold q; ring
    rw [← sub_nonneg, ht]
    exact mul_nonneg (sub_nonneg.mpr h) (add_nonneg zero_le_one
      (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)))
  unfold z
  rw [mul_div_assoc,mul_div_assoc]
  exact mul_le_mul (mul_le_mul (by linarith) he
    (div_nonneg (sub_nonneg.mpr hy.2) (qp hy).le) (sub_nonneg.mpr hx.2))
    (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) hx.1 h))
    (add_nonneg zero_le_one (div_nonneg (by norm_num) hy.1.le))
    (mul_nonneg (sub_nonneg.mpr hx.2) (div_nonneg (sub_nonneg.mpr hx.2) (qp hx).le))

def remK (x y : ℝ) := poly 1 x 0 * poly 1 y 0 +
  x^2*y^2*(w (max x y) + q x*q y*z (max x y))

theorem rem_good (u : I → ℝ) (hu : ∀ i, u i ∈ Set.Ioc (0:ℝ) 1) :
    Good (fun i j => remK (u i) (u j)) := by
  have aux (f : ℝ → ℝ) (hf : f 1 = 0)
      (hd : ∀ {x y : ℝ}, x ∈ Set.Ioc (0:ℝ) 1 → y ∈ Set.Ioc (0:ℝ) 1 → x ≤ y → f y ≤ f x) :
      Good (fun i j => f (max (u i) (u j))) := by
    refine max_kernel u hu (fun t _ _ => f t) ?_ ?_
    · intro G _
      simp [hf]
    · intro x hx y hy h
      simpa using (rank (fun _ : I => (1:ℝ))).mul (sub_nonneg.mpr (hd hx hy h))
  exact (rank (fun i => poly 1 (u i) 0)).add
    (((aux w (by norm_num [w]) dec_w).add
      ((aux z (by norm_num [z]) dec_z).scale (fun i => q (u i)))).scale (fun i => (u i)^2))

end
end SharpBMV.Four
