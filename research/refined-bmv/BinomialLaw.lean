import EulerLimit
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Sharp support and exclusion of a zero atom. The resulting measure
has the positive real Mellin moments and the required integer moments. -/

namespace RefinedBMVShift
open Real MeasureTheory Set Filter Topology
noncomputable section

theorem radius_bump {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (0:ℝ) 1) :
    binRadius r * bump r t ≤ 1 := by
  have ht' := ht.1
  have hu : 0 < 1-t := sub_pos.mpr ht.2
  have hp : 0 < 1+r := by positivity
  have hg := geom_mean_le_arith_mean2_weighted
    (show 0 ≤ r/(1+r) by positivity) (show 0 ≤ 1/(1+r) by positivity)
    (show 0 ≤ (1+r)*t/r by positivity) (show 0 ≤ (1+r)*(1-t) by positivity)
    (by field_simp; ring)
  have he : r/(1+r)*((1+r)*t/r)+1/(1+r)*((1+r)*(1-t)) = 1 := by field_simp; ring
  rw [he] at hg
  have hx := rpow_le_one (by positivity) hg hp.le
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
    ← rpow_mul (by positivity), div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne',
    rpow_one, div_rpow (by positivity) hr.le, mul_rpow hp.le ht'.le] at hx
  rw [binRadius, bump, rpow_add hp, rpow_one]
  convert hx using 1
  ring

private theorem mellin_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun q => binMellin r q / binRadius r ^ q) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h (a : ℝ) : Tendsto (fun q : ℝ => Gamma (a*q+1)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h₁ : ContinuousAt Gamma 1 :=
      (Real.differentiableAt_Gamma (fun m => by linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt
    have h₂ : Tendsto (fun q : ℝ => a*q+1) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      simpa [ContinuousWithinAt] using (continuousAt_id.const_mul a |>.add_const 1 :
        ContinuousAt (fun q : ℝ => a*q+1) 0).continuousWithinAt (s := Ioi 0)
    simpa [Function.comp_def] using h₁.tendsto.comp h₂
  have hp := (Real.continuousAt_const_rpow (b := 0) (binRadius_pos hr).ne').continuousWithinAt
    (s := Ioi (0:ℝ))
  have hx := ((h (1+r)).div ((h r).mul (h 1)) (by norm_num)).div hp (by simp)
  simp only [one_mul, rpow_zero, div_one] at hx
  exact hx

private theorem pos_ae {r : ℝ} (hr : 0 < r) (μ : Measure Segment) [IsProbabilityMeasure μ]
    (h : ∀ q : ℝ, 0 < q → (∫ x : Segment, x.val^q ∂μ) = binMellin r q / binRadius r ^ q) :
    ∀ᵐ x ∂μ, 0 < x.val := by
  let S := {x : Segment | 0 < x.val}
  have hs : MeasurableSet S := measurableSet_lt measurable_const measurable_subtype_coe
  have hm : 1 ≤ μ.real S := by
    apply le_of_tendsto (mellin_zero hr)
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq' : 0 < q := hq
    rw [← h q hq']
    have hi := (integrable_const (μ := μ) (1:ℝ)).indicator hs
    have hl : ∀ x : Segment, x.val^q ≤ S.indicator (fun _ => (1:ℝ)) x := by
      intro x
      by_cases hx : 0 < x.val
      · rw [indicator_of_mem (show x ∈ S from hx)]
        exact rpow_le_one x.property.1 x.property.2 hq'.le
      · rw [indicator_of_notMem (show x ∉ S from hx),
          le_antisymm (not_lt.mp hx) x.property.1, zero_rpow hq'.ne']
    have hc : Continuous (fun x : Segment => x.val ^ q) :=
      (Real.continuous_rpow_const hq'.le).comp continuous_subtype_val
    have hh := hi.mono_nonneg hc.aestronglyMeasurable
      (Eventually.of_forall fun x => rpow_nonneg x.property.1 q) (Eventually.of_forall hl)
    simpa [integral_indicator hs] using integral_mono hh hi hl
  change S ∈ ae μ
  rw [mem_ae_iff_prob_eq_one hs, ← ENNReal.toReal_eq_one_iff]
  change μ.real S = 1
  exact le_antisymm ((measureReal_mono (μ := μ) (subset_univ S)).trans_eq probReal_univ) hm

theorem bin_law_exists {r : ℝ} (hr : 0 < r) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ BinLaw r ν ∧
      ∀ q : ℝ, 0 < q → (∫ x, x^q ∂ν) = binMellin r q := by
  obtain ⟨μ,hμ⟩ := normalized_moments hr
  let D := binRadius r
  have hd : 0 < D := binRadius_pos hr
  let f := fun x : Segment => D*x.val
  have hf : Measurable f := measurable_const.mul measurable_subtype_coe
  let ν := (μ : Measure Segment).map f
  have pv : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]
  have hm (q : ℝ) (hq : 0 < q) : (∫ x, x^q ∂ν) = binMellin r q := by
    unfold ν
    rw [integral_map hf.aemeasurable (continuous_rpow_const hq.le).aestronglyMeasurable]
    calc
      _ = ∫ x : Segment, D^q * x.val^q ∂(μ : Measure Segment) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => mul_rpow hd.le x.property.1
      _ = _ := by
        rw [integral_const_mul, hμ q hq]
        exact mul_div_cancel₀ _ (rpow_pos_of_pos hd q).ne'
  refine ⟨ν, pv, ⟨?_,?_⟩, hm⟩
  · have hb : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) D := by
      apply (ae_map_iff hf.aemeasurable measurableSet_Ioc).mpr
      filter_upwards [pos_ae hr (μ : Measure Segment) hμ] with x hx
      exact ⟨mul_pos hd hx, mul_le_of_le_one_right hd.le x.property.2⟩
    filter_upwards [hb] with x hx
    refine ⟨hx.1, fun t ht => ?_⟩
    exact (mul_le_mul_of_nonneg_right hx.2
      (mul_nonneg (rpow_nonneg ht.1.le r) (sub_nonneg.mpr ht.2.le))).trans (radius_bump hr ht)
  · intro j
    cases j with
    | zero => simp [binMoment]
    | succ j =>
      simpa only [rpow_natCast, binMoment, binMellin] using hm (↑(j+1:ℕ)) (by positivity)

#print axioms bin_law_exists
end
end RefinedBMVShift
