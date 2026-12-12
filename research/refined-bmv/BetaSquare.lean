import BetaRay

/-! Integrate the first power hinge in b. Joint integrability is obtained
from the already evaluated ray integrals and nonnegativity. -/
namespace RefinedBMVShift
open Real MeasureTheory Set
noncomputable section
variable {r a b u : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem betaKernel_meas (ν : Measure ℝ) [IsFiniteMeasure ν] (r u a : ℝ) :
    StronglyMeasurable (fun z : ℝ × ℝ => betaKernel ν r u z.2 (z.2*a+z.1)) := by
  have hp : StronglyMeasurable (fun z : (ℝ × ℝ) × ℝ =>
      rayPoint r u z.1.2 (z.1.2*a+z.1.1) z.2) := by
    apply Measurable.stronglyMeasurable
    unfold rayPoint
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  have hi := hp.integral_prod_right' (ν := ν)
  apply Measurable.stronglyMeasurable
  unfold betaKernel
  exact Measurable.ite (by measurability) hi.measurable measurable_const

private theorem hinge_area {c : ℝ} (hc : 0 < c) (b u : ℝ) :
    IntegrableOn (fun t => max (u-c*t) 0) (Ioi b) ∧
    2*(∫ t in Ioi b, max (u-c*t) 0) = (max (u-c*b) 0)^2/c := by
  have he : (fun t => max (u-c*t) 0) = (Iic (u/c)).indicator (fun t => u-c*t) := by
    funext t
    by_cases hh : t ≤ u/c
    · rw [indicator_of_mem (mem_Iic.mpr hh)]
      exact max_eq_left (sub_nonneg.mpr ((le_div_iff₀' hc).mp hh))
    · rw [indicator_of_notMem (show t ∉ Iic (u/c) from hh)]
      exact max_eq_right (sub_nonpos.mpr ((div_lt_iff₀' hc).mp (not_le.mp hh)).le)
  have hi : IntegrableOn (fun t => u-c*t) (Ioc b (u/c)) :=
    (show Continuous (fun t : ℝ => u-c*t) by fun_prop).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [he]
  constructor
  · rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    exact hi
  · rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioi_inter_Iic]
    rcases le_total b (u/c) with h|h
    · rw [← intervalIntegral.integral_of_le h,
        intervalIntegral.integral_sub (intervalIntegrable_const)
          ((show Continuous (fun t : ℝ => c*t) by fun_prop).intervalIntegrable b (u/c)),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
        max_eq_left (sub_nonneg.mpr ((le_div_iff₀' hc).mp h)), smul_eq_mul]
      field_simp
      ring
    · simp [Ioc_eq_empty_of_le h, max_eq_right (sub_nonpos.mpr ((div_le_iff₀' hc).mp h))]

private theorem translate_tail (g : ℝ → ℝ) (c b : ℝ) :
    (∫ w in Ioi (c+b), g w) = ∫ t in Ioi b, g (c+t) := by
  have he : (fun t => c+t) '' Ioi b = Ioi (c+b) := by
    ext w
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact add_lt_add_right ht c
    · intro hw
      change c+b < w at hw
      exact ⟨w-c,show b < w-c by linarith,show c+(w-c)=w by ring⟩
  have hd : ∀ t ∈ Ioi b, HasDerivWithinAt (fun x => c+x) ((fun _ => (1:ℝ)) t) (Ioi b) t :=
    fun t _ => ((hasDerivAt_id' t).const_add c).hasDerivWithinAt
  rw [← he, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
    (fun _ _ _ _ eq => add_left_cancel eq)]
  simp

theorem square_data (hr : 0 < r) (h : BinLaw r ν) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    IntegrableOn (fun s => ∫ w in Ioi (s*a+b), betaKernel ν r u s w) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), 2 * ∫ w in Ioi (s*a+b), betaKernel ν r u s w) =
      (max (u-a^r*b) 0)^2/a^r := by
  let f := fun t s => betaKernel ν r u s (s*a+t)
  have ha' := Real.rpow_pos_of_pos ha r
  obtain ⟨hi,he⟩ := hinge_area ha' b u
  have hc : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi b)).prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply (integrable_prod_iff (betaKernel_meas ν r u a).aestronglyMeasurable).mpr
    constructor
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        ray_integrable hr h ha (hb.trans ht) hu
    · refine hi.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      simp only [Real.norm_eq_abs, abs_of_nonneg (betaKernel_nonneg ν hr _ _ _)]
      exact (ray_hinge hr h ha (hb.trans ht) hu).symm
  constructor
  · simp_rw [translate_tail]
    exact hc.integral_prod_right
  · simp_rw [translate_tail]
    rw [integral_const_mul, ← integral_integral_swap hc, ← he]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => ray_hinge hr h ha (hb.trans ht) hu

theorem square_hinge (hr : 0 < r) (h : BinLaw r ν) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    (∫ s in Ioi (0:ℝ), 2 * ∫ w in Ioi (s*a+b), betaKernel ν r u s w) =
      (max (u-a^r*b) 0)^2/a^r := by
  exact (square_data hr h ha hb hu).2

#print axioms square_hinge
end
end RefinedBMVShift
