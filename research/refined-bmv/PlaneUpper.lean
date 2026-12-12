import LowerMarginal

/-! Transfer the positive part of the planar second derivative directly
to a measure on thresholds. This part carries equality at the cutoff. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter Real
noncomputable section

variable {ζ : Measure (ℝ × ℝ)} [IsFiniteMeasure ζ] {p : ℝ}

theorem factor_power (p : ℝ) {a : ℝ} (ha : 0 < a) : factor p a = a^(1+p) := by
  rw [factor, Real.rpow_def_of_pos ha, mul_comm]

def weightedSheet (p : ℝ) (ζ : Measure (ℝ × ℝ)) :=
  ζ.withDensity (fun z => ENNReal.ofReal (factor p z.1))

def sheet (p : ℝ) (ζ : Measure (ℝ × ℝ)) :=
  (weightedSheet p ζ).map (threshold p)

private theorem weight_meas (p : ℝ) : Measurable (fun z : ℝ × ℝ => factor p z.1) := by
  unfold factor
  fun_prop

theorem weight_int (hp : -1 < p) (hz : InBox ζ) :
    Integrable (fun z => factor p z.1) ζ := by
  obtain ⟨R,_,hb⟩ := hz
  refine (integrable_const (R^(1+p))).mono' (weight_meas p).aestronglyMeasurable ?_
  filter_upwards [hb] with z h
  rw [Real.norm_of_nonneg (show 0 ≤ factor p z.1 from (exp_pos _).le), factor_power _ h.1.1]
  exact rpow_le_rpow h.1.1.le h.1.2 (by linarith)

theorem sheet_finite (hp : -1 < p) (hz : InBox ζ) : IsFiniteMeasure (sheet p ζ) := by
  have hi : IsFiniteMeasure (weightedSheet p ζ) := by
    constructor
    rw [weightedSheet, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt (weight_int hp hz).2
  unfold sheet
  infer_instance

omit [IsFiniteMeasure ζ] in
theorem sheet_box (hp : -1 < p) {R : ℝ}
    (hb : ∀ᵐ z ∂ζ, z.1 ∈ Ioc (0:ℝ) R ∧ z.2 ∈ Ioc (0:ℝ) R)
    {M : ℝ} (hm : R^(1+p)*R ≤ M) : ∀ᵐ t ∂sheet p ζ, t ∈ Icc (0:ℝ) M := by
  apply (ae_map_iff (threshold_measurable p).aemeasurable measurableSet_Icc).mpr
  apply Eventually.filter_mono (withDensity_absolutelyContinuous ζ _).ae_le
  filter_upwards [hb] with z h
  unfold threshold
  rw [factor_power p h.1.1]
  exact ⟨mul_nonneg (rpow_nonneg h.1.1.le _) h.2.1.le,
    (mul_le_mul (rpow_le_rpow h.1.1.le h.1.2 (by linarith : 0 ≤ 1+p))
      h.2.2 h.2.1.le (rpow_nonneg (h.1.1.le.trans h.1.2) _)).trans hm⟩

theorem sheet_apply (p : ℝ) (ζ : Measure (ℝ × ℝ)) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ t, f t ∂sheet p ζ) = ∫ z, factor p z.1 * f (threshold p z) ∂ζ := by
  rw [sheet, integral_map (threshold_measurable p).aemeasurable hf.aestronglyMeasurable,
    weightedSheet, integral_withDensity_eq_integral_toReal_smul
      (weight_meas p).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (show 0 ≤ factor p z.1 from (exp_pos _).le), smul_eq_mul]

theorem sheet_split (hp : -1 < p) (hz : InBox ζ) (u : ℝ) :
    tail (sheet p ζ) u + (∫ z, planeCut (1+p) u z ∂ζ) = ∫ z, factor p z.1 ∂ζ := by
  have hw := weight_int hp hz
  let F := fun z : ℝ × ℝ => factor p z.1 * (Ici u).indicator (1 : ℝ → ℝ) (threshold p z)
  have he : tail (sheet p ζ) u = ∫ z, F z ∂ζ := by
    rw [tail, ← integral_indicator_one measurableSet_Ici]
    exact sheet_apply p ζ _ (measurable_one.indicator measurableSet_Ici)
  have hi : Integrable F ζ := by
    apply hw.mul_bdd (c := 1)
    · exact ((measurable_one.indicator measurableSet_Ici).comp
        (threshold_measurable p)).aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      simp [indicator]
      split <;> norm_num
  have hG : (∫ z, planeCut (1+p) u z ∂ζ) = ∫ z, factor p z.1 - F z ∂ζ := by
    obtain ⟨_,_,hb⟩ := hz
    apply integral_congr_ae
    filter_upwards [hb] with z hz
    simp only [planeCut, F, indicator, threshold, factor_power p hz.1.1, mem_Ici, Pi.one_apply]
    split_ifs <;> grind
  rw [he, hG, integral_sub hw hi]
  ring

#print axioms sheet_split
end
end RefinedBMVShift
