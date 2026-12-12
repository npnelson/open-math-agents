import BetaSquare

/-! Compact support and a uniform bound in the w coordinate. -/
namespace RefinedBMVShift
open Real MeasureTheory Set
noncomputable section
variable {r s u : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem beta_meas (ν : Measure ℝ) [IsFiniteMeasure ν] (r u : ℝ) :
    Measurable (fun z : ℝ × ℝ => betaKernel ν r u z.1 z.2) := by
  simpa [Function.comp_def] using (betaKernel_meas ν r u 0).measurable.comp measurable_swap

private theorem point_bound (hr : 0 < r) (hu : 0 < u) (hs : 0 < s) {w : ℝ} (hw : 0 < w) (x : ℝ) :
    0 ≤ rayPoint r u s w x ∧ rayPoint r u s w x ≤ r/(1+r)*u/s := by
  unfold rayPoint
  split
  · next h =>
    have hp : 0 < x*s^r := lt_trans (by positivity) h
    have he : w^r*w < u*(x*s^r) := (div_lt_iff₀' hu).mp h
    exact ⟨(div_pos (mul_pos (by positivity) (div_pos (by positivity) hp)) hs).le,
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((div_lt_iff₀ hp).mpr he).le (by positivity)) hs.le⟩
  · exact ⟨le_rfl,by positivity⟩

theorem inner_integrable (hr : 0 < r) (h : BinLaw r ν) (u : ℝ) (hs : 0 < s) :
    Integrable (betaKernel ν r u s) := by
  by_cases hu : 0 < u
  · let c := bump r (1/2)
    have hc : 0 < c := by unfold c bump; positivity
    let R := 1+u*s^r/c
    let M := ∫ _ : ℝ, r/(1+r)*u/s ∂ν
    have hM : 0 ≤ M := integral_nonneg (fun _ => by positivity)
    have hi : Integrable ((Icc 0 R).indicator (fun _ : ℝ => M)) :=
      (integrableOn_const (measure_Icc_lt_top (a := 0) (b := R) (μ := volume)).ne).integrable_indicator measurableSet_Icc
    have hm : Measurable (betaKernel ν r u s) := (beta_meas ν r u).comp
      (measurable_const.prodMk measurable_id)
    refine hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (betaKernel_nonneg ν hr _ _ _)]
    by_cases hw : 0 < w
    · rw [betaKernel, if_pos ⟨hu,hs,hw⟩]
      by_cases hw' : w ≤ R
      · rw [indicator_of_mem (show w ∈ Icc 0 R from ⟨hw.le,hw'⟩)]
        exact integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun x => (point_bound hr hu hs hw x).1)
          (integrable_const _) (Filter.Eventually.of_forall fun x => (point_bound hr hu hs hw x).2)
      · rw [indicator_of_notMem (show w ∉ Icc 0 R from fun q => hw' q.2)]
        have he : ∀ᵐ x ∂ν, rayPoint r u s w x = (0:ℝ) := by
          filter_upwards [h.bounds] with x hx
          have hx' : x ≤ 1/c := (le_div_iff₀ hc).mpr (hx.2 (1/2) (by constructor <;> norm_num))
          have h₁ : 1 ≤ w := le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ u*s^r/c)) (le_of_not_ge hw')
          have h₂ : 1 ≤ w^r := Real.one_le_rpow h₁ hr.le
          have h₃ : x*s^r ≤ w^r*w/u := by
            apply (le_div_iff₀ hu).mpr
            calc
              _ ≤ (1/c)*s^r*u := by gcongr
              _ = u*s^r/c := by ring
              _ ≤ w := by unfold R at hw'; linarith
              _ ≤ w^r*w := le_mul_of_one_le_left hw.le h₂
          rw [rayPoint, if_neg (not_lt.mpr h₃)]
        exact le_of_eq ((integral_congr_ae he).trans (integral_zero ℝ ℝ))
    · simp only [betaKernel, hw, and_false, if_false]
      exact indicator_nonneg (fun _ _ => hM) _
  · have he : betaKernel ν r u s = fun _ => 0 := by funext w; simp [betaKernel, hu]
    rw [he]
    exact integrable_zero _ _ _

#print axioms inner_integrable
end
end RefinedBMVShift
