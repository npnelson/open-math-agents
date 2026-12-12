import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A primitive for the regular term of the scalar integral. The square
root lifts any compact arc in the slit plane to a disk in the right half
plane, even when the original arc visits the left half plane. -/
namespace RefinedBMVShift
open Set Metric
noncomputable section

theorem lift_slit {z : ℂ} (hz : 0 < z.re) : z^2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, pow_two, Complex.mul_re, Complex.mul_im]
  by_cases h : z.im = 0
  · left
    rw [h, zero_mul, sub_zero]
    exact mul_pos hz hz
  · right
    rw [mul_comm z.im, ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hz.ne' h)

private theorem disk_iff (z : ℂ) {c : ℝ} (hc : 0 < c) :
    z ∈ ball (c:ℂ) c ↔ z.re^2+z.im^2 < 2*c*z.re := by
  rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hc.le, Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]
  constructor <;> intro h <;> linarith

theorem disk_positive {z : ℂ} {c : ℝ} (hc : 0 < c) (h : z ∈ ball (c:ℂ) c) :
    0 < z.re := by
  have hh := (disk_iff z hc).mp h
  exact pos_of_mul_pos_right ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt hh)
    (by positivity)

theorem lift_disk {l h : ℝ} (w : ℝ → ℂ) (hw : ContinuousOn w (Icc l h))
    (hp : ∀ s ∈ Icc l h, 0 < (w s).re) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc l h, w s ∈ ball (c:ℂ) c := by
  let f := fun s => ((w s).re^2+(w s).im^2)/(2*(w s).re)
  have hr := Complex.continuous_re.comp_continuousOn hw
  have hi := Complex.continuous_im.comp_continuousOn hw
  have hf : ContinuousOn f (Icc l h) :=
    ((hr.pow 2).add (hi.pow 2)).div (continuousOn_const.mul hr) fun s hs =>
      (mul_pos (by norm_num) (hp s hs)).ne'
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hf
  let c := max 0 C + 1
  have hc : 0 < c := by unfold c; linarith [le_max_left (0:ℝ) C]
  refine ⟨c,hc,fun s hs => (disk_iff _ hc).mpr ?_⟩
  have he : f s < c := lt_of_le_of_lt (hC ⟨s,hs,rfl⟩)
    (by unfold c; linarith [le_max_right (0:ℝ) C])
  have hh := (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (hp s hs))).mp he
  linarith

def regular (a r : ℝ) (z : ℂ) :=
  dslope (fun t : ℂ => t ^ (r:ℂ)) (a:ℂ) (z^2) * (2*z)

theorem regular_primitive {a : ℝ} (ha : 0 < a) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ g : ℂ → ℂ, ∀ z ∈ ball (c:ℂ) c, HasDerivAt g (regular a r z) z := by
  have hd : DifferentiableOn ℂ (dslope (fun t : ℂ => t ^ (r:ℂ)) (a:ℂ)) Complex.slitPlane :=
    (Complex.differentiableOn_dslope
      (Complex.isOpen_slitPlane.mem_nhds (Complex.ofReal_mem_slitPlane.mpr ha))).mpr
      (fun _ h => (Complex.hasStrictDerivAt_cpow_const h).hasDerivAt.differentiableAt.differentiableWithinAt)
  apply DifferentiableOn.isExactOn_ball
  intro z hz
  have he := hd.differentiableAt
    (Complex.isOpen_slitPlane.mem_nhds (lift_slit (disk_positive hc hz)))
  exact ((he.comp z ((differentiableAt_id.pow 2))).mul
    (show DifferentiableAt ℂ (fun z : ℂ => 2*z) z by fun_prop)).differentiableWithinAt

theorem regular_real {a : ℝ} (ha : 0 < a) (r : ℝ) {v : ℝ} (_hv : 0 < v) :
    (regular a r (v:ℂ)).im = 0 := by
  unfold regular
  rw [← Complex.ofReal_pow]
  by_cases h : (↑(v^2:ℝ) : ℂ) = a
  · rw [h, dslope_same, (Complex.hasStrictDerivAt_cpow_const
      (c := (r:ℂ)) (Complex.ofReal_mem_slitPlane.mpr ha)).hasDerivAt.deriv,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ha.le]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.im_ofNat,
      mul_zero, zero_mul, add_zero]
  · rw [dslope_of_ne _ h, slope_def_field, ← Complex.ofReal_cpow (sq_nonneg v),
        ← Complex.ofReal_cpow ha.le, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        ← Complex.ofReal_div]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.im_ofNat,
      mul_zero, zero_mul, add_zero]

theorem imag_deriv {f : ℝ → ℂ} {x : ℝ} {d : ℂ} (h : HasDerivAt f d x) :
    HasDerivAt (fun s => (f s).im) d.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

theorem primitive_difference {a c x y : ℝ} (r : ℝ) (ha : 0 < a) (hc : 0 < c)
    {g : ℂ → ℂ} (hg : ∀ z ∈ ball (c:ℂ) c, HasDerivAt g (regular a r z) z)
    (hx : (x:ℂ) ∈ ball (c:ℂ) c) (hy : (y:ℂ) ∈ ball (c:ℂ) c) (hyx : y ≤ x) :
    (g x).im = (g y).im := by
  have hm (v : ℝ) (hv : v ∈ Icc y x) : (v:ℂ) ∈ ball (c:ℂ) c := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hx hy ⊢
    rw [abs_lt] at hx hy ⊢
    constructor <;> linarith [hv.1, hv.2]
  have hd (v : ℝ) (hv : v ∈ Icc y x) : HasDerivAt (fun t : ℝ => (g t).im) 0 v := by
    have hh := imag_deriv (hg (v:ℂ) (hm v hv)).comp_ofReal
    rw [regular_real ha r (show 0 < v from disk_positive hc (hm v hv))] at hh
    exact hh
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyx
    (show ContinuousOn (fun t : ℝ => (g t).im) (Icc y x) from
      fun v hv => (hd v hv).continuousAt.continuousWithinAt)
    (f' := fun _ => 0) (fun v hv => hd v (Ioo_subset_Icc_self hv)) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at he
  exact sub_eq_zero.mp he.symm

#print axioms regular_primitive
#print axioms primitive_difference
end
end RefinedBMVShift
