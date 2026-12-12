import SlopeDensity

/-! Integrate the one-sided difference of K over the plane first.
Joint integrability follows from the first hinge on each ray. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter Topology Real
noncomputable section
variable {ζ : Measure (ℝ × ℝ)} [IsFiniteMeasure ζ] {r u : ℝ}
  {ν : Measure ℝ} [IsFiniteMeasure ν]

def InBox (ζ : Measure (ℝ × ℝ)) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ᵐ z ∂ζ, z.1 ∈ Ioc (0:ℝ) R ∧ z.2 ∈ Ioc (0:ℝ) R

def planeCut (r u : ℝ) (z : ℝ × ℝ) :=
  if z.1^r*z.2 < u then z.1^r else 0

def planeRamp (r u h : ℝ) (z : ℝ × ℝ) :=
  ramp h (z.1^r) (u-z.1^r*z.2)

theorem plane_limit (hr : 0 < r) (hζ : InBox ζ) (u : ℝ) :
    Tendsto (fun h => ∫ z, planeRamp r u h z ∂ζ) (𝓝[>] 0) (𝓝 (∫ z, planeCut r u z ∂ζ)) := by
  obtain ⟨R,_,hb⟩ := hζ
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => R^r) _ _ (integrable_const _)
  · filter_upwards [hb] with z hz
    simpa only [planeCut, planeRamp, sub_pos] using
      ramp_limit (rpow_nonneg hz.1.1.le r) (u-z.1^r*z.2)
  · refine Eventually.of_forall (fun h => Measurable.aestronglyMeasurable ?_)
    unfold planeRamp ramp
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with h hh
    filter_upwards [hb] with z hz
    have hp := rightRamp_bounds (show 0 < h from hh) (rpow_nonneg hz.1.1.le r) (u-z.1^r*z.2)
    rw [planeRamp, Real.norm_of_nonneg hp.1]
    exact hp.2.trans (Real.rpow_le_rpow hz.1.1.le hz.1.2 hr.le)

private def shiftedK (ν : Measure ℝ) [IsFiniteMeasure ν] (r u h : ℝ) (z : ℝ × ℝ) (s : ℝ) :=
  betaKernel ν r u s (s*z.1+z.2+h)

private theorem shift_joint (hr : 0 < r) (hn : BinLaw r ν) (hu : 0 < u) (hζ : InBox ζ)
    {h : ℝ} (hh : 0 ≤ h) :
    Integrable (Function.uncurry (shiftedK ν r u h)) (ζ.prod (volume.restrict (Ioi (0:ℝ)))) := by
  obtain ⟨_,_,hb⟩ := hζ
  have hm : Measurable (Function.uncurry (shiftedK ν r u h)) :=
    (beta_meas ν r u).comp (show Measurable (fun x : (ℝ × ℝ) × ℝ =>
      (x.2,x.2*x.1.1+x.1.2+h)) by fun_prop)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hb] with z hz
    simp only [Function.uncurry, shiftedK, add_assoc]
    exact ray_integrable hr hn hz.1.1 (add_pos_of_pos_of_nonneg hz.2.1 hh) hu
  · have hm' := hm.stronglyMeasurable.norm.integral_prod_right'
      (ν := volume.restrict (Ioi (0:ℝ)))
    refine (integrable_const u).mono' hm'.aestronglyMeasurable ?_
    filter_upwards [hb] with z hz
    have hp := add_pos_of_pos_of_nonneg hz.2.1 hh
    simp only [Function.uncurry, shiftedK, add_assoc,
      Real.norm_of_nonneg (betaKernel_nonneg ν hr _ _ _), ray_hinge hr hn hz.1.1 hp hu]
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (mul_nonneg (rpow_nonneg hz.1.1.le _) hp.le)) hu.le

theorem plane_swap (hr : 0 < r) (hn : BinLaw r ν) (hu : 0 < u) (hζ : InBox ζ)
    {h : ℝ} (hh : 0 < h) :
    (∫ z, planeRamp r u h z ∂ζ) = ∫ s in Ioi (0:ℝ), ∫ z,
      (betaKernel ν r u s (s*z.1+z.2) - betaKernel ν r u s (s*z.1+z.2+h))/h ∂ζ := by
  have h₀ := shift_joint hr hn hu hζ (le_refl (0:ℝ))
  have h₁ := shift_joint hr hn hu hζ hh.le
  let f := fun (z : ℝ × ℝ) (s : ℝ) =>
    (shiftedK ν r u 0 z s - shiftedK ν r u h z s)/h
  have hi : Integrable (Function.uncurry f) (ζ.prod (volume.restrict (Ioi (0:ℝ)))) :=
    (h₀.sub h₁).div_const h
  have he := integral_integral_swap hi
  simp only [f, shiftedK, add_zero] at he
  rw [← he]
  obtain ⟨_,_,hb⟩ := hζ
  refine integral_congr_ae ?_
  filter_upwards [hb] with z hz
  have hp := add_pos hz.2.1 hh
  simp only [add_assoc]
  rw [integral_div, integral_sub (ray_integrable hr hn hz.1.1 hz.2.1 hu)
    (ray_integrable hr hn hz.1.1 hp hu), ray_hinge hr hn hz.1.1 hz.2.1 hu,
    ray_hinge hr hn hz.1.1 hp hu]
  rw [planeRamp, ramp, mul_add, ← sub_sub, mul_comm (z.1^r) h]

#print axioms plane_limit
#print axioms plane_swap
end
end RefinedBMVShift
