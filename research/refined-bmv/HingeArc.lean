import HingePrimitive
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.LinearCombination

/-! A second route to (3), by integrating along the active real interval.
The hypothesis is a lifted branch with the stated real endpoints. No
differentiability at either endpoint or global complex continuation in
the slope parameter is used. -/

namespace RefinedBMVShift
open Set Metric
noncomputable section

def hingePower (r : ℝ) (z : ℂ) := z ^ ((r:ℂ)+1) / ((r:ℂ)+1)

def logArg (a : ℝ) (z : ℂ) := (z^2-(a:ℂ)) * (-Complex.I)

def primitive (a b r u : ℝ) (g : ℂ → ℂ) (w : ℝ → ℂ) (s : ℝ) :=
  (s:ℂ) * hingePower r ((w s)^2) +
    ((u-b*a^r : ℝ) : ℂ) * Complex.log (logArg a (w s)) - (b:ℂ) * g (w s)

private theorem power_deriv {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (hingePower r) (z^(r:ℂ)) z := by
  have hn : (r:ℂ)+1 ≠ 0 := by exact_mod_cast (show r + 1 ≠ 0 by linarith)
  have h := (Complex.hasStrictDerivAt_cpow_const (c := (r:ℂ)+1) hz).hasDerivAt.div_const ((r:ℂ)+1)
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hn] at h
  exact h

private theorem log_slit {a : ℝ} {z : ℂ} (h : 0 < (z^2).im) :
    logArg a z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  simpa [logArg, Complex.mul_re] using h

set_option maxHeartbeats 550000 in
private theorem derivative_cancel (t v a b u s w : ℂ) (ht : t ≠ a)
    (h : v * (s*(t-a)-b) + u = 0) (c : ℂ) :
    s * (v*w) + (u-b*c) * (w*(-Complex.I)/((t-a)*(-Complex.I))) -
      b*((v-c)/(t-a)*w) = 0 := by
  rw [mul_div_mul_right _ _ (neg_ne_zero.mpr Complex.I_ne_zero)]
  have he := sub_ne_zero.mpr ht
  field_simp
  linear_combination w*h

theorem primitive_deriv {a b r u s : ℝ} (ha : 0 < a) (hr : 0 < r)
    {g : ℂ → ℂ} {w : ℝ → ℂ} {w' : ℂ}
    (hw : HasDerivAt w w' s) (hp : 0 < (w s).re) (ht : 0 < ((w s)^2).im)
    (hg : HasDerivAt g (regular a r (w s)) (w s))
    (h : ((w s)^2)^(r:ℂ) * ((s:ℂ)*((w s)^2-a)-b) + u = 0) :
    HasDerivAt (primitive a b r u g w) (hingePower r ((w s)^2)) s := by
  have hn : (w s)^2 ≠ (a:ℂ) := by
    intro he
    rw [he, Complex.ofReal_im] at ht
    exact lt_irrefl _ ht
  have hw₂ : HasDerivAt (fun x => (w x)^2) (2*w s*w') s := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_def] using hw.pow 2
  have h₁ := (power_deriv hr (lift_slit hp)).comp s hw₂
  have h₂ := (((hw₂.sub_const (a:ℂ)).mul_const (-Complex.I)).clog_real (log_slit ht)).const_mul
    ((u-b*a^r : ℝ) : ℂ)
  have h₃ := (hg.comp s hw).const_mul (b:ℂ)
  have h₄ := ((((hasDerivAt_id' s).ofReal_comp).mul h₁).add h₂).sub h₃
  have he := derivative_cancel _ _ _ _ _ _ (2*w s*w') hn h ((a^r:ℝ):ℂ)
  refine h₄.congr_deriv ?_
  simp only [Function.comp_apply, Complex.ofReal_one, one_mul, regular, dslope_of_ne _ hn,
    slope_def_field, ← Complex.ofReal_cpow ha.le, Complex.ofReal_sub, Complex.ofReal_mul]
  linear_combination he


private theorem endpoint {a b r u s x : ℝ} {g : ℂ → ℂ} {w : ℝ → ℂ} (he : w s = x) :
    (primitive a b r u g w s).im =
      (u-b*a^r) * (logArg a (x:ℂ)).arg - b*(g x).im := by
  have hp : (hingePower r ((x:ℂ)^2)).im = 0 := by
    unfold hingePower
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_cpow (sq_nonneg x), ← Complex.ofReal_div, Complex.ofReal_im]
  simp only [primitive, he, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, Complex.log_im, hp, mul_zero, zero_mul, add_zero, zero_add]

/-- The branch assumptions concern only positive real slopes.
Here w is the principal square root of t in (3). -/
structure ActiveArc (a b r u l h : ℝ) (w : ℝ → ℂ) : Prop where
  range : l < h
  cont : ContinuousOn w (Icc l h)
  right : ∀ s ∈ Icc l h, 0 < (w s).re
  ends : ∃ x y : ℝ, w l = x ∧ w h = y ∧ a < x^2 ∧ y^2 < a
  upper : ∀ s ∈ Ioo l h, 0 < ((w s)^2).im
  smooth : ∀ s ∈ Ioo l h, DifferentiableAt ℝ w s
  equation : ∀ s ∈ Ioo l h, ((w s)^2)^(r:ℂ) * ((s:ℂ)*((w s)^2-a)-b) + u = 0

theorem arc_identity {a b r u l h : ℝ} (ha : 0 < a) (hr : 0 < r)
    (w : ℝ → ℂ) (arc : ActiveArc a b r u l h w) :
    (∫ s in l..h, (hingePower r ((w s)^2)).im / Real.pi) = u-b*a^r := by
  obtain ⟨c,hc,hd⟩ := lift_disk w arc.cont arc.right
  obtain ⟨g,hg⟩ := regular_primitive ha r hc
  have hlh := arc.range.le
  obtain ⟨x,y,hx,hy,hxa,hya⟩ := arc.ends
  have hx' : (x:ℂ) ∈ ball (c:ℂ) c := hx ▸ hd l (left_mem_Icc.mpr hlh)
  have hy' : (y:ℂ) ∈ ball (c:ℂ) c := hy ▸ hd h (right_mem_Icc.mpr hlh)
  have hxy : y ≤ x := by
    have hx₀ : 0 < x := disk_positive hc hx'
    have hy₀ : 0 < y := disk_positive hc hy'
    nlinarith
  have hs (s : ℝ) (hs : s ∈ Icc l h) : logArg a (w s) ∈ Complex.slitPlane := by
    rcases hs.1.eq_or_lt with hh|hh
    · subst s
      rw [hx]
      apply Complex.mem_slitPlane_iff.mpr
      right
      simp only [logArg, ← Complex.ofReal_pow, Complex.mul_im, Complex.sub_re, Complex.ofReal_re,
        Complex.neg_im, Complex.I_im, Complex.neg_re, Complex.I_re, mul_zero,
        neg_zero, add_zero]
      linarith
    rcases hs.2.eq_or_lt with hh'|hh'
    · subst s
      rw [hy]
      apply Complex.mem_slitPlane_iff.mpr
      right
      simp only [logArg, ← Complex.ofReal_pow, Complex.mul_im, Complex.sub_re, Complex.ofReal_re,
        Complex.neg_im, Complex.I_im, Complex.neg_re, Complex.I_re, mul_zero,
        neg_zero, add_zero]
      linarith
    exact log_slit (arc.upper _ ⟨hh,hh'⟩)
  have hp : ContinuousOn (fun s => hingePower r ((w s)^2)) (Icc l h) :=
    fun s h₀ => (power_deriv hr (lift_slit (arc.right s h₀))).continuousAt.comp_continuousWithinAt_of_eq
      (arc.cont.pow 2 s h₀) rfl
  have harg : ContinuousOn (fun s => logArg a (w s)) (Icc l h) :=
    ((arc.cont.pow 2).sub continuousOn_const).mul continuousOn_const
  have hlog : ContinuousOn (fun s => Complex.log (logArg a (w s))) (Icc l h) :=
    fun s h₀ => (Complex.hasDerivAt_log (hs s h₀)).continuousAt.comp_continuousWithinAt_of_eq
      (harg s h₀) rfl
  have hgp : ContinuousOn (fun s => g (w s)) (Icc l h) :=
    fun s h₀ => (hg _ (hd s h₀)).continuousAt.comp_continuousWithinAt (arc.cont s h₀)
  have hc₁ : ContinuousOn (primitive a b r u g w) (Icc l h) :=
    ((Complex.continuous_ofReal.continuousOn.mul hp).add (continuousOn_const.mul hlog)).sub
      (continuousOn_const.mul hgp)
  have hdiff (s : ℝ) (hh : s ∈ Ioo l h) :
      HasDerivAt (fun t => (primitive a b r u g w t).im) (hingePower r ((w s)^2)).im s :=
    imag_deriv (primitive_deriv ha hr (arc.smooth s hh).hasDerivAt
      (arc.right s (Ioo_subset_Icc_self hh)) (arc.upper s hh)
      (hg _ (hd s (Ioo_subset_Icc_self hh))) (arc.equation s hh))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlh
    (show ContinuousOn (fun t => (primitive a b r u g w t).im) (Icc l h) from
      Complex.continuous_im.comp_continuousOn hc₁)
    hdiff ((Complex.continuous_im.comp_continuousOn hp).intervalIntegrable_of_Icc hlh)
  have hl : (logArg a (x:ℂ)).arg = -(Real.pi/2) := by
    rw [logArg, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
      Complex.arg_real_mul _ (sub_pos.mpr hxa), Complex.arg_neg_I]
  have hh : (logArg a (y:ℂ)).arg = Real.pi/2 := by
    rw [logArg, ← Complex.ofReal_pow, ← Complex.ofReal_sub, mul_neg, ← neg_mul,
      ← Complex.ofReal_neg, neg_sub, Complex.arg_real_mul _ (sub_pos.mpr hya), Complex.arg_I]
  rw [intervalIntegral.integral_div, hi, endpoint hy, endpoint hx, hl, hh,
      primitive_difference r ha hc hg hx' hy' hxy]
  field_simp
  ring

#print axioms arc_identity
end
end RefinedBMVShift
