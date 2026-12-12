import BetaPencil

/-! One-sided differences of the first hinge. At the threshold the
limit is zero, even if the measure charges the threshold. -/
namespace RefinedBMVShift
open MeasureTheory Filter Set Topology
noncomputable section

def ramp (h c x : ℝ) := (max x 0 - max (x-h*c) 0)/h

theorem rightRamp_bounds {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (x : ℝ) :
    ramp h c x ∈ Icc 0 c := by
  have hm := mul_nonneg hh.le hc
  constructor
  · exact div_nonneg (sub_nonneg.mpr (max_le_max (sub_le_self _ hm) le_rfl)) hh.le
  · apply (div_le_iff₀ hh).mpr
    rw [mul_comm c h]
    have hb := abs_max_sub_max_le_abs x (x-h*c) 0
    rw [sub_sub_cancel, abs_of_nonneg hm] at hb
    exact (le_abs_self _).trans hb

theorem ramp_zero {h c x : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (hx : x ≤ 0) :
    ramp h c x = 0 := by
  rw [ramp, max_eq_right hx, max_eq_right (sub_nonpos.mpr (hx.trans (mul_nonneg hh.le hc)))]
  simp

theorem ramp_limit {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    Tendsto (fun h => ramp h c x) (𝓝[>] 0) (𝓝 (if 0 < x then c else 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases hx : 0 < x
  · have ht : Tendsto (fun h : ℝ => h*c) (𝓝[>] 0) (𝓝 0) := by
      simpa using (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0) |>
        tendsto_id.mono_left).mul_const c
    filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hx)] with h hh hm
    have hh' : 0 < h := hh
    rw [if_pos hx, ramp, max_eq_left hx.le, max_eq_left (sub_nonneg.mpr (le_of_lt hm)),
      sub_sub_cancel, mul_div_cancel_left₀ _ hh'.ne']
  · filter_upwards [self_mem_nhdsWithin] with h hh
    rw [if_neg hx, ramp_zero hh hc (le_of_not_gt hx)]

def rampIntegral (g : ℝ → ℝ) (h e : ℝ) := ∫ w, g w * ramp h 1 (w-e)

theorem cut_integrable {g : ℝ → ℝ} (hg : Integrable g) {h : ℝ} (hh : 0 < h) (e : ℝ) :
    Integrable (fun w => g w * ramp h 1 (w-e)) := by
  refine hg.mul_bdd (c := 1) ?_ (Eventually.of_forall fun w => ?_)
  · exact (show Continuous (fun w => ramp h 1 (w-e)) by unfold ramp; fun_prop).aestronglyMeasurable
  · have hb := rightRamp_bounds hh zero_le_one (w-e)
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2

theorem cut_limit {g : ℝ → ℝ} (hg : Integrable g) (e : ℝ) :
    Tendsto (fun h => rampIntegral g h e) (𝓝[>] 0) (𝓝 (∫ w in Ioi e, g w)) := by
  rw [← integral_indicator measurableSet_Ioi]
  unfold rampIntegral
  apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖g w‖) _ _ hg.norm
  · refine Eventually.of_forall fun w => ?_
    have ht := (ramp_limit zero_le_one (w-e)).const_mul (g w)
    simpa [indicator, sub_pos] using ht
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (cut_integrable hg hh e).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    refine Eventually.of_forall fun w => ?_
    have hb := rightRamp_bounds (show 0 < h from hh) zero_le_one (w-e)
    rw [norm_mul, Real.norm_of_nonneg hb.1]
    exact mul_le_of_le_one_right (norm_nonneg _) hb.2

theorem cut_bounds {g : ℝ → ℝ} (hg : Integrable g) (hp : ∀ w, 0 ≤ g w)
    {h : ℝ} (hh : 0 < h) (e : ℝ) :
    ‖rampIntegral g h e‖ ≤ ∫ w in Ioi e, g w := by
  rw [← integral_indicator measurableSet_Ioi, Real.norm_of_nonneg
    (show 0 ≤ rampIntegral g h e from integral_nonneg fun w =>
      mul_nonneg (hp w) (rightRamp_bounds hh zero_le_one _).1)]
  apply integral_mono (cut_integrable hg hh e) (hg.indicator measurableSet_Ioi)
  intro w
  change g w * ramp h 1 (w-e) ≤ _
  by_cases hw : w ∈ Ioi e
  · rw [indicator_of_mem hw]
    exact mul_le_of_le_one_right (hp w) (rightRamp_bounds hh zero_le_one _).2
  · rw [indicator_of_notMem hw, ramp_zero hh zero_le_one
      (sub_nonpos.mpr (le_of_not_gt hw)), mul_zero]

#print axioms cut_limit
end
end RefinedBMVShift
