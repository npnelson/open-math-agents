import BetaNormalization
import MomentDensity
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Weighting the logarithmic measure by its coordinate gives a finite
measure. Polynomial uniqueness now handles all Borel tests, including
a discontinuity at the cutoff of the hinge. -/
namespace RefinedBMVShift
open Real ProbabilityTheory MeasureTheory Set
noncomputable section

private theorem pos_measure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
    IntervalPositive (Icc 0 1) (fun f => ∫ x, f x ∂μ) := by
  have hi {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) : Integrable f μ := by
    have hh := hf.integrableOn_Icc (μ := μ)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hh
  exact ⟨fun _ _ f g => integral_add (hi f) (hi g),
    fun c f _ => integral_const_mul c f,
    fun _ _ f g h => integral_mono_ae (hi f) (hi g) (hμ.mono h)⟩

theorem uniform_moments {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (h : ∀ j : ℕ, (∫ x, x^j ∂μ) = 1/((j+1:ℕ):ℝ)) :
    μ = volume.restrict (Icc 0 1) := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  refine moment_unique (pos_measure hμ)
    (pos_measure (μ := volume.restrict (Icc 0 1)) (ae_restrict_mem measurableSet_Icc))
      ?_ f f.continuous.continuousOn
  intro j
  rw [h, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

def rawLaw (ν : Measure ℝ) := ν.prod (volume.restrict (Ioo (0:ℝ) 1))
def mark (r : ℝ) (z : ℝ × ℝ) := z.1 * bump r z.2
def tilt (r : ℝ) (z : ℝ × ℝ) := r/(1+r) * z.1 * z.2^(r-1)
def tiltedLaw (r : ℝ) (ν : Measure ℝ) :=
  (rawLaw ν).withDensity (fun z => ENNReal.ofReal (tilt r z))

/-- A binomial law bounded by the reciprocal maximum of t^r(1-t). -/
structure BinLaw (r : ℝ) (ν : Measure ℝ) : Prop where
  bounds : ∀ᵐ x ∂ν, 0 < x ∧ ∀ t ∈ Ioo (0:ℝ) 1, x * bump r t ≤ 1
  moments : ∀ j : ℕ, (∫ x, x^j ∂ν) = binMoment r j

variable {r : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem mark_measurable (r : ℝ) : Measurable (mark r) := by
  unfold mark bump
  fun_prop

theorem tilt_measurable (r : ℝ) : Measurable (tilt r) := by
  unfold tilt
  fun_prop

omit [IsFiniteMeasure ν] in
theorem joint_bounds (hr : 0 < r) (h : BinLaw r ν) :
    ∀ᵐ z ∂rawLaw ν, 0 ≤ tilt r z ∧ mark r z ∈ Icc 0 1 := by
  have hx := (Measure.quasiMeasurePreserving_fst
    (μ := ν) (ν := volume.restrict (Ioo (0:ℝ) 1))).ae h.bounds
  have ht := (Measure.quasiMeasurePreserving_snd
    (μ := ν) (ν := volume.restrict (Ioo (0:ℝ) 1))).ae
      (ae_restrict_mem measurableSet_Ioo)
  unfold rawLaw
  filter_upwards [hx,ht] with z hx ht
  obtain ⟨hp,hu⟩ := hx
  refine ⟨?_,?_,hu _ ht⟩
  · unfold tilt
    have ht' : 0 < z.2 := ht.1
    positivity
  · unfold mark bump
    exact mul_nonneg hp.le (mul_nonneg (rpow_nonneg ht.1.le _) (sub_nonneg.mpr ht.2.le))

theorem tilted_moment (hr : 0 < r) (h : BinLaw r ν) (j : ℕ) :
    (∫ z, mark r z ^ j ∂tiltedLaw r ν) = 1/((j+1:ℕ):ℝ) := by
  rw [tiltedLaw, integral_withDensity_eq_integral_toReal_smul
    (tilt_measurable r).ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ z, r/(1+r) * (z.1^(j+1)*(z.2^(r-1)*bump r z.2^j)) ∂rawLaw ν := by
      apply integral_congr_ae
      filter_upwards [joint_bounds hr h] with z hz
      rw [ENNReal.toReal_ofReal hz.1, smul_eq_mul, mark, tilt, mul_pow, pow_succ]
      ring
    _ = _ := by
      rw [integral_const_mul, rawLaw, integral_prod_mul (fun x => x^(j+1))
        (fun t => t^(r-1)*bump r t^j), h.moments, ← mul_assoc, bump_cancel hr]

theorem tilted_finite (hr : 0 < r) (h : BinLaw r ν) : IsFiniteMeasure (tiltedLaw r ν) := by
  have hh := tilted_moment hr h 0
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one, Nat.zero_add,
    Nat.cast_one, div_one, Measure.real] at hh
  constructor
  exact lt_top_iff_ne_top.mpr (fun he => by simp [he] at hh)

theorem tilted_uniform (hr : 0 < r) (h : BinLaw r ν) :
    (tiltedLaw r ν).map (mark r) = volume.restrict (Icc 0 1) := by
  let _ := tilted_finite hr h
  apply uniform_moments
  · apply (ae_map_iff (mark_measurable r).aemeasurable measurableSet_Icc).mpr
    exact ((joint_bounds hr h).mono (fun z hz => hz.2)).filter_mono
      (withDensity_absolutelyContinuous (rawLaw ν) (fun z => ENNReal.ofReal (tilt r z))).ae_le
  · intro j
    rw [integral_map (mark_measurable r).aemeasurable (continuous_pow j).aestronglyMeasurable]
    exact tilted_moment hr h j

#print axioms tilted_uniform
end
end RefinedBMVShift
