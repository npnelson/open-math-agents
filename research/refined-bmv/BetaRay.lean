import BetaCutoff
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Passing from the normalized cutoff to a common nonnegative kernel
on affine rays. The kernel depends on s,w but does not know a,b. -/
namespace RefinedBMVShift
open Real MeasureTheory Set
noncomputable section
variable {r z a b s u : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem unit_integrable (hr : 0 < r) (h : BinLaw r ν) (hz : 0 < z) :
    Integrable (unitKernel r z) (rawLaw ν) := by
  rcases lt_or_ge z 1 with hlt|hge
  · by_contra hh
    have he := unit_hinge hr h hz
    rw [integral_undef hh, max_eq_left (sub_nonneg.mpr hlt.le)] at he
    linarith
  · apply (integrable_zero _ _ _).congr
    filter_upwards [joint_bounds hr h] with v hv
    simp only [Pi.zero_apply, unitKernel, if_neg (not_lt.mpr (hv.2.2.trans hge))]

def ray (a b s : ℝ) := s*a/(s*a+b)
def speed (a b s : ℝ) := a*b/(s*a+b)^2

private theorem ray_int (ha : 0 < a) (hb : 0 < b) (g : ℝ → ℝ) :
    (∫ t in Ioo (0:ℝ) 1, g t) = ∫ s in Ioi (0:ℝ), speed a b s * g (ray a b s) := by
  have hh (s : ℝ) (hs : 0 < s) : 0 < s*a+b := by positivity
  have hd (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (ray a b) (speed a b s) (Ioi (0:ℝ)) s := by
    have hd₀ := (hasDerivAt_id' s).mul_const a
    have h₁ := hd₀.div (hd₀.add_const b) (hh s hs).ne'
    exact (h₁.congr_deriv (show _ = speed a b s by unfold speed; ring)).hasDerivWithinAt
  have hi : InjOn (ray a b) (Ioi 0) := by
    intro s hs t ht he
    have hh' := (div_eq_div_iff (hh s hs).ne' (hh t ht).ne').mp he
    apply mul_left_cancel₀ (mul_pos ha hb).ne'
    linear_combination hh'
  have he : ray a b '' Ioi 0 = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨s,hs,rfl⟩
      refine ⟨div_pos (mul_pos hs ha) (hh s hs), ?_⟩
      exact (div_lt_one (hh s hs)).mpr (by linarith)
    · rintro ⟨ht,ht'⟩
      have hp : 0 < 1-t := sub_pos.mpr ht'
      refine ⟨t*b/(a*(1-t)), by exact div_pos (mul_pos ht hb) (mul_pos ha hp), ?_⟩
      unfold ray
      apply (div_eq_iff (hh _ (div_pos (mul_pos ht hb) (mul_pos ha hp))).ne').mpr
      field_simp
      ring
  rw [← he, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [abs_of_pos (show 0 < speed a b s from div_pos (mul_pos ha hb) (pow_pos (hh s hs) _)),
    smul_eq_mul]

def rayPoint (r u s w x : ℝ) :=
  if w^r*w/u < x*s^r then r/(1+r)*(w^r*w/(x*s^r))/s else 0

def betaKernel (ν : Measure ℝ) (r u s w : ℝ) :=
  if 0 < u ∧ 0 < s ∧ 0 < w then ∫ x, rayPoint r u s w x ∂ν else 0

theorem betaKernel_nonneg (ν : Measure ℝ) (hr : 0 < r) (u s w : ℝ) :
    0 ≤ betaKernel ν r u s w := by
  unfold betaKernel
  split
  · next h =>
    obtain ⟨hu,hs,hw⟩ := h
    apply integral_nonneg
    intro x
    unfold rayPoint
    split
    · next hh =>
      have hp : 0 < x*s^r := lt_trans (by positivity) hh
      exact (div_pos (mul_pos (by positivity) (div_pos (by positivity) hp)) hs).le
    · exact le_rfl
  · exact le_rfl

private theorem transformed (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (hs : 0 < s) (x : ℝ) (hx : 0 < x) :
    u * (speed a b s * unitKernel r (a^r*b/u) (x,ray a b s)) = rayPoint r u s (s*a+b) x := by
  let w := s*a+b
  have hw : 0 < w := by unfold w; positivity
  have hj : 1-ray a b s = b/w := by
    change 1-s*a/w = b/w
    field_simp
    unfold w
    ring
  have ht : 0 < ray a b s := div_pos (mul_pos hs ha) hw
  have he : mark r (x,ray a b s) = (a^r*b/(w^r*w)) * (x*s^r) := by
    change x*(ray a b s ^ r * (1-ray a b s)) = _
    rw [hj, show ray a b s = (s*a)/w from rfl, Real.div_rpow (mul_pos hs ha).le hw.le,
      Real.mul_rpow hs.le ha.le]
    field_simp
  have hq : a^r*b/u = a^r*b/(w^r*w) * (w^r*w/u) := by field_simp
  have hc : 0 < a^r*b/(w^r*w) := by positivity
  have hvel : speed a b s = ray a b s * (1-ray a b s) / s := by
    rw [hj]
    change a*b/w^2 = s*a/w*(b/w)/s
    field_simp
  simp only [unitKernel, rayPoint, he, hq, mul_lt_mul_iff_right₀ hc]
  change _ = if w^r*w/u < x*s^r then r/(1+r)*(w^r*w/(x*s^r))/s else 0
  split
  · rw [hvel, hj]
    field_simp
  · ring

theorem ray_hinge (hr : 0 < r) (h : BinLaw r ν) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    (∫ s in Ioi (0:ℝ), betaKernel ν r u s (s*a+b)) = max (u-a^r*b) 0 := by
  let z := a^r*b/u
  have hz : 0 < z := by unfold z; positivity
  have he := unit_hinge hr h hz
  rw [rawLaw, integral_prod_symm _ (unit_integrable hr h hz), ray_int ha hb] at he
  have heq : max (u-a^r*b) 0 = u*max (1-z) 0 := by
    rw [mul_max_of_nonneg _ _ hu.le, mul_zero, mul_sub, mul_one]
    unfold z
    rw [mul_div_cancel₀ _ hu.ne']
  rw [heq, ← he, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hw : 0 < s*a+b := add_pos (mul_pos hs ha) hb
  simp only [betaKernel, if_pos (show 0 < u ∧ 0 < s ∧ 0 < s*a+b from ⟨hu,hs,hw⟩)]
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (h.bounds.mono fun x hx => (transformed ha hb hu hs x hx.1).symm)

theorem ray_integrable (hr : 0 < r) (h : BinLaw r ν) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    IntegrableOn (fun s => betaKernel ν r u s (s*a+b)) (Ioi 0) := by
  rcases lt_or_ge (a^r*b) u with hlt|hge
  · by_contra hh
    have he := ray_hinge hr h ha hb hu
    rw [integral_undef hh, max_eq_left (sub_nonneg.mpr hlt.le)] at he
    linarith
  · apply (integrable_zero _ _ _).congr
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_)
    have hw : 0 < s*a+b := add_pos (mul_pos hs ha) hb
    have ht : ray a b s ∈ Ioo 0 1 :=
      ⟨div_pos (mul_pos hs ha) hw, (div_lt_one hw).mpr (by linarith)⟩
    have hz : 1 ≤ a^r*b/u := (one_le_div hu).mpr hge
    simp only [Pi.zero_apply, betaKernel, if_pos (show 0 < u ∧ 0 < s ∧ 0 < s*a+b from ⟨hu,hs,hw⟩)]
    rw [← integral_zero ℝ ℝ (μ := ν)]
    refine integral_congr_ae (h.bounds.mono fun x hx => ?_)
    rw [← transformed ha hb hu hs x hx.1]
    have hh : mark r (x,ray a b s) ≤ a^r*b/u := (hx.2 _ ht).trans hz
    simp [unitKernel, if_neg (not_lt.mpr hh)]

#print axioms ray_hinge
#print axioms ray_integrable
end
end RefinedBMVShift
