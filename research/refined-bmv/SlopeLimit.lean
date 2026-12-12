import SlopeDensity

/-! Dominated convergence on the pencil side of a line marginal. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter Topology
noncomputable section
variable {d : ℕ} {r u : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]

structure Rays (e : ℝ → Fin d → ℝ) : Prop where
  meas : ∀ i, Measurable (fun s => e s i)
  floor : ∀ i, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s : ℝ, 0 < s → s*a+b ≤ e s i

def cutTrace (ν : Measure ℝ) [IsFiniteMeasure ν] (r u : ℝ)
    (e : ℝ → Fin d → ℝ) (h s : ℝ) :=
  ∑ i, rampIntegral (betaKernel ν r u s) h (e s i)

private def cutBound (ν : Measure ℝ) [IsFiniteMeasure ν] (r u : ℝ)
    (e : ℝ → Fin d → ℝ) (s : ℝ) :=
  ∑ i, ∫ w in Ioi (e s i), betaKernel ν r u s w

variable {e : ℝ → Fin d → ℝ}

private theorem trace_meas (he : Rays e) (ν : Measure ℝ) [IsFiniteMeasure ν] (r u h : ℝ) :
    StronglyMeasurable (cutTrace ν r u e h) := by
  apply Finset.stronglyMeasurable_fun_sum
  intro i _
  have hm : StronglyMeasurable (fun z : ℝ × ℝ =>
      betaKernel ν r u z.1 z.2 * ramp h 1 (z.2-e z.1 i)) := by
    apply Measurable.stronglyMeasurable
    apply (beta_meas ν r u).mul
    have hm : Measurable (fun z : ℝ × ℝ => e z.1 i) := (he.meas i).comp measurable_fst
    exact (show Continuous (ramp h 1) by unfold ramp; fun_prop).measurable.comp
      (measurable_snd.sub hm)
  exact hm.integral_prod_right'

private theorem cut_majorant (hr : 0 < r) (hn : BinLaw r ν) (e : ℝ → Fin d → ℝ)
    {h s : ℝ} (hh : 0 < h) (hs : 0 < s) :
    ‖cutTrace ν r u e h s‖ ≤ cutBound ν r u e s := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact cut_bounds (inner_integrable hr hn u hs) (betaKernel_nonneg ν hr u s) hh (e s i)

private theorem cut_bound_int (hr : 0 < r) (hn : BinLaw r ν) (hu : 0 ≤ u) (he : Rays e) :
    IntegrableOn (cutBound ν r u e) (Ioi 0) := by
  exact integrable_finsetSum _ fun i _ => outer_integrable hr hn hu (he.meas i) (he.floor i)

theorem cut_trace_int (hr : 0 < r) (hn : BinLaw r ν) (hu : 0 ≤ u) (he : Rays e)
    {h : ℝ} (hh : 0 < h) : IntegrableOn (cutTrace ν r u e h) (Ioi 0) :=
  (cut_bound_int hr hn hu he).mono' (trace_meas he ν r u h).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hs => cut_majorant hr hn e hh hs)

theorem cut_trace_tendsto (hr : 0 < r) (hn : BinLaw r ν) (hu : 0 ≤ u) (he : Rays e) :
    Tendsto (fun h => 2 * ∫ s in Ioi (0:ℝ), cutTrace ν r u e h s) (𝓝[>] 0)
      (𝓝 (lo (betaKernel ν r) e u)) := by
  have heq : lo (betaKernel ν r) e u = 2 * ∫ s in Ioi (0:ℝ), cutBound ν r u e s := by
    simp [lo, pencilSum, cutBound, ← Finset.mul_sum, integral_const_mul]
  rw [heq]
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ (cut_bound_int hr hn hu he)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_)
    exact tendsto_finsetSum _ (fun i _ => cut_limit (inner_integrable hr hn u hs) (e s i))
  · exact Eventually.of_forall fun h => (trace_meas he ν r u h).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ hs => cut_majorant hr hn e hh hs

#print axioms cut_trace_tendsto
end
end RefinedBMVShift
