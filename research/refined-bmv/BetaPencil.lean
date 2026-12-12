import BetaSupport
import PencilFloor

/-! Construct the ordered, integrable lower kernel used by the matrix
proof from the scalar binomial law. No matrix projection is used here. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix MeasureTheory Set
noncomputable section
variable {r p : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] {d : ℕ}

theorem tail_meas (ν : Measure ℝ) [IsFiniteMeasure ν] (r u : ℝ) {e : ℝ → ℝ}
    (he : Measurable e) :
    StronglyMeasurable (fun s => ∫ w in Ioi (e s), betaKernel ν r u s w) := by
  have hm : StronglyMeasurable (fun v : ℝ × ℝ =>
      (Ioi (e v.1)).indicator (betaKernel ν r u v.1) v.2) := by
    simp only [indicator, mem_Ioi]
    exact (Measurable.ite (measurableSet_lt (he.comp measurable_fst) measurable_snd)
      (beta_meas ν r u) measurable_const).stronglyMeasurable
  simpa only [integral_indicator measurableSet_Ioi] using
    (hm.integral_prod_right' (ν := volume))

theorem outer_integrable (hr : 0 < r) (h : BinLaw r ν) {u : ℝ} (hu : 0 ≤ u)
    {e : ℝ → ℝ} (he : Measurable e)
    (hf : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s : ℝ, 0 < s → s*a+b ≤ e s) :
    IntegrableOn (fun s => ∫ w in Ioi (e s), betaKernel ν r u s w) (Ioi 0) := by
  obtain ⟨a,b,ha,hb,hfloor⟩ := hf
  rcases hu.eq_or_lt with hz|hp
  · subst u
    simp [betaKernel]
  have hi := (square_data hr h ha hb hp).1
  apply Integrable.mono' hi (tail_meas ν r u he).aestronglyMeasurable
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun w => betaKernel_nonneg ν hr u s w))]
  exact setIntegral_mono_set (inner_integrable hr h u hs).integrableOn
    (Filter.Eventually.of_forall fun w => betaKernel_nonneg ν hr u s w)
    (Filter.Eventually.of_forall fun _ hw => Ioi_subset_Ioi (hfloor s hs) hw)

def betaLower (U : Rotation d) (x : Fin d → ℝ) (hp : -1 < p) (h : BinLaw (1+p) ν) :
    LowerKernel (Fin d) where
  K := betaKernel ν (1+p)
  pencil := orderedPencil U p x
  pos u s w _ _ := betaKernel_nonneg ν (by linarith : 0 < 1+p) u s w
  zero s w := by simp [betaKernel]
  ordered V W _ hv s _ i := pencil_order U p x V W hv s i
  innerInt u s w _ hs := (inner_integrable (by linarith : 0 < 1+p) h u hs).integrableOn
  outerInt u V hu hv := by
    unfold pencilSum IntegrableOn
    refine integrable_finsetSum _ (fun i _ => Integrable.const_mul ?_ _)
    exact outer_integrable (by linarith : 0 < 1+p) h hu
      (slope_order U p x V i).measurable (pencil_floor U p x V hv i)

/-- A property needed for the scalar-to-matrix transfer, with the actual
kernel used by betaLower. -/
theorem betaLower_scalar (U : Rotation d) (x : Fin d → ℝ) (hp : -1 < p)
    (h : BinLaw (1+p) ν) {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    (∫ s in Ioi (0:ℝ), 2 * ∫ w in Ioi (s*a+b), (betaLower U x hp h).K u s w) =
      lowerTest p u (a,b) := by
  change _ = (max (u-factor p a*b) 0)^2 / factor p a
  have hpow : factor p a = a^(1+p) := by
    rw [factor, Real.rpow_def_of_pos ha, mul_comm]
  rw [hpow]
  exact square_hinge (by linarith : 0 < 1+p) h ha hb hu

#print axioms betaLower
#print axioms betaLower_scalar
end
end RefinedBMVShift
