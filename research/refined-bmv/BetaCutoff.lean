import BetaUniform

/-! Evaluate the discontinuous cutoff after tilting. This proof applies
also at equality and when the active interval is empty. -/
namespace RefinedBMVShift
open Real MeasureTheory Set
noncomputable section

def cutoffTest (z : ℝ) : ℝ → ℝ :=
  (Ioi z).indicator (fun y => z * y^(-2:ℤ))

theorem cutoff_integral {z : ℝ} (hz : 0 < z) :
    (∫ y in Icc (0:ℝ) 1, cutoffTest z y) = max (1-z) 0 := by
  rw [cutoffTest, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    show Ioi z ∩ Icc 0 1 = Ioc z 1 from by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(hz.trans h.1).le,h.2⟩⟩]
  rcases le_total z 1 with h|h
  · rw [max_eq_left (sub_nonneg.mpr h), ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_const_mul,
      integral_zpow (n := -2) (.inr ⟨by decide, notMem_uIcc_of_lt hz zero_lt_one⟩)]
    norm_num
    field_simp
    ring
  · simp [Ioc_eq_empty_of_le h, max_eq_right (sub_nonpos.mpr h)]

def unitKernel (r z : ℝ) (v : ℝ × ℝ) :=
  if z < mark r v then r/(1+r) * (z/mark r v)/(v.2*(1-v.2)) else 0

private theorem remove_tilt {r z : ℝ} (hz : 0 < z) {v : ℝ × ℝ} (ht : 0 < v.2) :
    tilt r v * cutoffTest z (mark r v) = unitKernel r z v := by
  by_cases h : z < mark r v
  · have hm : 0 < mark r v := hz.trans h
    have he : tilt r v * (v.2 * (1-v.2)) = r/(1+r) * mark r v := by
      unfold tilt mark bump
      rw [Real.rpow_sub_one ht.ne']
      field_simp
    have hd : v.2 * (1-v.2) ≠ 0 := by
      apply mul_ne_zero ht.ne'
      intro hv
      simp [mark, bump, hv] at hm
    rw [cutoffTest, indicator_of_mem (mem_Ioi.mpr h), unitKernel, if_pos h,
      zpow_neg, zpow_ofNat, eq_div_iff hd]
    field_simp
    linear_combination he
  · rw [cutoffTest, indicator_of_notMem (show mark r v ∉ Ioi z from h),
      mul_zero, unitKernel, if_neg h]

theorem unit_hinge {r z : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hr : 0 < r) (h : BinLaw r ν) (hz : 0 < z) :
    (∫ v, unitKernel r z v ∂rawLaw ν) = max (1-z) 0 := by
  have hg : Measurable (cutoffTest z) := by
    unfold cutoffTest
    exact Measurable.indicator (by fun_prop) measurableSet_Ioi
  rw [← cutoff_integral hz, ← tilted_uniform hr h, integral_map
    (mark_measurable r).aemeasurable hg.aestronglyMeasurable,
    tiltedLaw, integral_withDensity_eq_integral_toReal_smul (tilt_measurable r).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  have ht := (Measure.quasiMeasurePreserving_snd
    (μ := ν) (ν := volume.restrict (Ioo (0:ℝ) 1))).ae
      (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [joint_bounds hr h,ht] with v hv hh
  rw [ENNReal.toReal_ofReal hv.1, smul_eq_mul, remove_tilt hz (show 0 < v.2 from hh.1)]

#print axioms unit_hinge
end
end RefinedBMVShift
