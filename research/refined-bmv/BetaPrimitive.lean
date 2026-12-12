import BetaPencil
import SmoothLimit

/-! Continuity of a kernel tail uses only integrability of its density.
A single ray at the lower corner dominates all positive translates. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter
noncomputable section
variable {p u s : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]

def betaJ (ν : Measure ℝ) (p u s w : ℝ) :=
  2 * ∫ t in Ioi w, betaKernel ν (1+p) u s t

theorem betaJ_pos (ν : Measure ℝ) (hp : -1 < p) (u s w : ℝ) :
    0 ≤ betaJ ν p u s w :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => betaKernel_nonneg ν (by linarith) _ _ _)

theorem betaJ_cont (hp : -1 < p) (h : BinLaw (1+p) ν) (u : ℝ) (hs : 0 < s) :
    Continuous (betaJ ν p u s) := by
  have hi := inner_integrable (by linarith : 0 < 1+p) h u hs
  have he (w : ℝ) : betaJ ν p u s w = 2*((∫ t in Ioi (0:ℝ), betaKernel ν (1+p) u s t)
      - ∫ t in (0:ℝ)..w, betaKernel ν (1+p) u s t) := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' hi.integrableOn hi.integrableOn,
      sub_sub_cancel, betaJ]
  rw [funext he]
  exact continuous_const.mul (continuous_const.sub (hi.continuous_primitive _))

theorem betaJ_anti (hp : -1 < p) (h : BinLaw (1+p) ν) (u : ℝ) (hs : 0 < s) :
    Antitone (betaJ ν p u s) := by
  intro a b hab
  have hr : 0 < 1+p := by linarith
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (inner_integrable hr h u hs).integrableOn
    (Eventually.of_forall fun _ => betaKernel_nonneg ν hr u s _)
    (Eventually.of_forall fun _ ht => Ioi_subset_Ioi hab ht)) (by norm_num)

theorem betaJ_meas (ν : Measure ℝ) [IsFiniteMeasure ν] (p u : ℝ) :
    Measurable (Function.uncurry (betaJ ν p u)) := by
  have hm : StronglyMeasurable (fun z : (ℝ × ℝ) × ℝ =>
      (Ioi z.1.2).indicator (betaKernel ν (1+p) u z.1.1) z.2) := by
    simp only [indicator, mem_Ioi]
    exact (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
      ((beta_meas ν (1+p) u).comp (show Measurable (fun z : (ℝ × ℝ) × ℝ =>
        (z.1.1,z.2)) by fun_prop)) measurable_const).stronglyMeasurable
  have hi := (hm.integral_prod_right' (ν := volume)).measurable
  simp only [integral_indicator measurableSet_Ioi] at hi
  exact measurable_const.mul hi

def boxSupport (ζ : Measure (ℝ × ℝ)) (l R : ℝ) : Prop :=
  ∀ᵐ z ∂ζ, z.1 ∈ Icc l R ∧ z.2 ∈ Icc l R

variable {ζ : Measure (ℝ × ℝ)} [IsFiniteMeasure ζ] {l R : ℝ}

theorem shifted_integrable (hp : -1 < p) (h : BinLaw (1+p) ν) (hu : 0 ≤ u)
    (hl : 0 < l) (hb : boxSupport ζ l R) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun z : ℝ × (ℝ × ℝ) => betaJ ν p u z.1 (z.1*z.2.1+z.2.2+c)) (slopes.prod ζ) := by
  have h₀ : Integrable (fun s => betaJ ν p u s (s*l+l)) slopes :=
    (outer_integrable (by linarith : 0 < 1+p) h hu (e := fun s => s*l+l)
      (by fun_prop) ⟨l,l,hl,hl,fun _ _ => le_rfl⟩).const_mul _
  have hm := (betaJ_meas ν p u).comp (show Measurable (fun z : ℝ × (ℝ × ℝ) =>
    (z.1,z.1*z.2.1+z.2.2+c)) by fun_prop)
  refine (h₀.comp_fst ζ).mono' hm.aestronglyMeasurable ?_
  have ha : ∀ᵐ s ∂slopes, 0 < s := ae_restrict_mem measurableSet_Ioi
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := ζ)).ae ha,
    (Measure.quasiMeasurePreserving_snd (μ := slopes)).ae hb] with z hs hz
  change ‖betaJ ν p u z.1 _‖ ≤ betaJ ν p u z.1 _
  rw [Real.norm_eq_abs, abs_of_nonneg (betaJ_pos ν hp _ _ _)]
  apply betaJ_anti hp h u hs
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hz.1.1 hs.le) hz.2.1)
    (le_add_of_nonneg_right hc)

#print axioms shifted_integrable
end
end RefinedBMVShift
