import StripCurve

/-! Schatten interpolation. Pair with the singular vectors at the
interior point. No choice of analytic singular vectors is required.
The bound on the right edge is affine in the two trace powers. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Real
noncomputable section
variable {d : ℕ}

private def dual (m q : ℝ) (s : Fin d → ℝ) (z : ℂ) (i : Fin d) :=
  lineExp (2*m*s i) (-(m/q)*s i) z

private theorem dual_center (m q r : ℝ) (hq : 1 ≤ q) (hr : m*r = q) (s : Fin d → ℝ) :
    pairing (dual m q s r) (scales s) = (mass m s : ℂ) := by
  have hp : 0 < q := by linarith
  unfold pairing mass scales diagR
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : 2*m*s i+r*(-(m/q)*s i)+s i = 2*m*s i := by
    field_simp
    linarith only [congrArg (fun t => t*s i) hr]
  rw [diagonal_apply_eq]
  unfold dual lineExp
  rw [← Complex.ofReal_mul r, ← Complex.ofReal_add, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, ← exp_add, he]

private theorem interpolate_mass (m q r : ℝ) (hq : 1 ≤ q) (hr : m*r = q)
    (hp : 0 < r) (hr' : r ≤ 1) (s t : Fin d → ℝ) (G : ℂ → CMatrix d)
    (hg : GoodMatrix G) (hcenter : G r = scales s)
    (hleft : ∀ z : ℂ, z.re = 0 → G z ∈ unitary (CMatrix d))
    (hright : ∀ z : ℂ, z.re = 1 → ∃ A B : Rotation d,
      G z = (A : CMatrix d) * scales t * (B : CMatrix d)) :
    mass m s ≤ mass q t := by
  let f := fun z : ℂ => pairing (dual m q s z) (G z)
  have hf : Good f :=
    good_sum (fun i z => dual m q s z i * G z i i)
      (fun i => (good_exp _ _).mul (hg i i))
  have h₀ (z : ℂ) (hz : z.re = 0) : ‖f z‖ ≤ mass m s := by
    apply le_trans (left_edge _ _ (hleft z hz))
    simp only [dual, line_norm, hz, zero_mul, add_zero, mass, le_refl]
  have h₁ (z : ℂ) (hz : z.re = 1) : ‖f z‖ ≤
      (1-1/(2*q))*mass m s + (1/(2*q))*mass q t := by
    obtain ⟨A,B,h⟩ := hright z hz
    unfold f
    rw [h]
    apply right_edge q m hq s t
    intro i
    rw [dual, line_norm, hz]
    congr 1
    ring
  have ha : 0 ≤ mass m s := Finset.sum_nonneg fun _ _ => (exp_pos _).le
  have hb : 0 ≤ mass q t := Finset.sum_nonneg fun _ _ => (exp_pos _).le
  have hh : mass m s ≤ ‖f r‖ := by
    unfold f
    rw [hcenter, dual_center m q r hq hr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  have hq' : 0 < q := by linarith
  have hw : 0 ≤ 1-1/(2*q) := sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2*q)).mpr
    (by linarith))
  have h := strip_bound hf (mass m s) ((1-1/(2*q))*mass m s + (1/(2*q))*mass q t) r hp hr' (by positivity) h₀ h₁ hh
  apply le_of_mul_le_mul_left _ (show 0 < 1/(2*q) by positivity)
  linarith only [h]

theorem gram_interpolation (F : ℂ → CMatrix d) (hf : GoodMatrix F)
    (hunit : ∀ z, IsUnit (F z))
    (h₀ : ∀ z : ℂ, z.re = 0 → F z ∈ unitary (CMatrix d))
    (h₁ : ∀ z : ℂ, z.re = 1 → ∃ A B : Rotation d, F z = (A : CMatrix d) * F 1 * (B : CMatrix d))
    (m q : ℕ) (r : ℝ) (hq : 0 < q) (hm : q ≤ m) (hr : (m:ℝ)*r = q) :
    ((star (F r) * F r)^m).trace.re ≤ ((star (F 1) * F 1)^q).trace.re := by
  obtain ⟨A,B,s,hs⟩ := svd (hunit r)
  obtain ⟨C,D,t,ht⟩ := svd (hunit 1)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hm' : (q:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0:ℝ) < m := by linarith
  have hp : 0 < r := pos_of_mul_pos_right (by linarith : 0 < (m:ℝ)*r) hm₀.le
  have hr' : r ≤ 1 := le_of_mul_le_mul_left (by linarith : (m:ℝ)*r ≤ (m:ℝ)*1) hm₀
  let G := fun z => star (A : CMatrix d) * F z * star (B : CMatrix d)
  rw [hs, ht, mass_trace, mass_trace]
  apply interpolate_mass m q r hq' hr hp hr' s t G
  · exact ((good_matrix_const _).mul hf).mul (good_matrix_const _)
  · unfold G
    rw [hs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show star (A : CMatrix d)*A = 1 from A.property.1,
      Matrix.one_mul, Matrix.mul_assoc, show (B : CMatrix d)*star (B : CMatrix d) = 1 from B.property.2,
      Matrix.mul_one]
  · intro z hz
    exact (unitary (CMatrix d)).mul_mem
      ((unitary (CMatrix d)).mul_mem (star A).property (h₀ z hz)) (star B).property
  · intro z hz
    obtain ⟨L,R,he⟩ := h₁ z hz
    refine ⟨star A * L * C, D * R * star B, ?_⟩
    unfold G
    rw [he, ht]
    simp only [Submonoid.coe_mul, Unitary.coe_star, Matrix.mul_assoc]

theorem alt_proved (d : ℕ) : ALT d := by
  intro X Y hx hy m q r hq hm hr
  obtain ⟨U,x,hx⟩ := hx
  obtain ⟨V,y,hy⟩ := hy
  rw [hx, hy, hx 1, hy 1, line_trace, line_trace]
  simp only [Complex.ofReal_one]
  let b := fun i => y i/2
  apply gram_interpolation (lineProduct U V x y) _ _ _ _ m q r hq hm hr
  · exact (good_curve V b).mul (good_curve U x)
  · intro z
    exact (curve_unit V b z).mul (curve_unit U x z)
  · intro z hz
    exact (unitary (CMatrix d)).mul_mem (curve_imag V b z hz) (curve_imag U x z hz)
  · intro z hz
    have hi : (z-1).re = 0 := by simp [hz]
    refine ⟨⟨curve V b (z-1),curve_imag _ _ _ hi⟩,
      ⟨curve U x (z-1),curve_imag _ _ _ hi⟩, ?_⟩
    have hl : curve V b z = curve V b (z-1) * curve V b 1 := by
      rw [← curve_add, sub_add_cancel]
    have hu : curve U x z = curve U x 1 * curve U x (z-1) := by
      rw [← curve_add, add_comm, sub_add_cancel]
    change curve V b z * curve U x z = curve V b (z-1) * (curve V b 1 * curve U x 1) * curve U x (z-1)
    rw [hl, hu]
    simp only [Matrix.mul_assoc]

#print axioms alt_proved
end
end RefinedBMVShift
