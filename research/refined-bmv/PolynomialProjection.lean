import TaylorMoment
import SmoothPlanar

/-! The remaining geometric statement can be posed with powers alone.
Put the Taylor remainders of the pinching lines on the measure side.
Both resulting functionals are positive, so moment uniqueness applies. -/
namespace RefinedBMVShift
open MeasureTheory Set Real
noncomputable section
variable {ι : Type} [Fintype ι] {e a : ι → ℝ} {s : ℝ} {ζ : Measure (ℝ × ℝ)}

structure PowerLine (ζ : Measure (ℝ × ℝ)) (s : ℝ) (e a : ι → ℝ) : Prop where
  trace : ∑ i, e i = ∑ i, a i
  moments : ∀ n : ℕ, ((n:ℝ)+2)*((n:ℝ)+1)*(∫ z, (s*z.1+z.2)^n ∂ζ) =
    (∑ i, e i^(n+2)) - ∑ i, a i^(n+2)

private theorem cancel_affine (he : ∑ i, e i = ∑ i, a i) (f : ℝ → ℝ) (l c b : ℝ) :
    (∑ i, (f (e i) - (c+(e i-l)*b))) - (∑ i, (f (a i) - (c+(a i-l)*b))) =
      (∑ i, f (e i)) - ∑ i, f (a i) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [he]
  ring

private theorem plane_pos [IsFiniteMeasure ζ] {l h : ℝ}
    (hs : ∀ᵐ z ∂ζ, s*z.1+z.2 ∈ Icc l h) :
    IntervalPositive (Icc l h) (fun f => ∫ z, f (s*z.1+z.2) ∂ζ) := by
  let w := fun z : ℝ × ℝ => s*z.1+z.2
  have hw : Measurable w := by unfold w; fun_prop
  have hi (f : ℝ → ℝ) (hf : ContinuousOn f (Icc l h)) : Integrable (fun z => f (s*z.1+z.2)) ζ := by
    have hh := hf.integrableOn_Icc (μ := ζ.map w)
    have hm : ∀ᵐ t ∂ζ.map w, t ∈ Icc l h := (ae_map_iff hw.aemeasurable measurableSet_Icc).mpr hs
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hh
    exact hh.comp_measurable hw
  exact ⟨fun f g hf hg => integral_add (hi f hf) (hi g hg),
    fun c f _ => integral_const_mul c _, fun f g hf hg hfg =>
      integral_mono_ae (hi f hf) (hi g hg) (hs.mono (fun z hz => hfg _ hz))⟩

theorem PowerLine.smooth [IsFiniteMeasure ζ] (P : PowerLine ζ s e a) {l h : ℝ}
    (he : ∀ i, e i ∈ Icc l h) (ha : ∀ i, a i ∈ Icc l h)
    (hs : ∀ᵐ z ∂ζ, s*z.1+z.2 ∈ Icc l h) : SmoothLine ζ s e a := by
  intro f g j hf hg hj
  have hm (n : ℕ) : (∫ z, (s*z.1+z.2)^n ∂ζ) + (∑ i, remAt l (a i) (fun t => t^n)) =
      ∑ i, remAt l (e i) (fun t => t^n) := by
    rw [← eq_sub_iff_add_eq]
    apply mul_left_cancel₀ (by positivity : ((n:ℝ)+2)*((n:ℝ)+1) ≠ 0)
    rw [P.moments n, mul_sub, Finset.mul_sum, Finset.mul_sum]
    simp_rw [rem_pow]
    exact (cancel_affine P.trace (fun t => t^(n+2)) l _ _).symm
  have hq := moment_unique (interval_pos_add (plane_pos hs) (rem_sum_pos ha))
    (rem_sum_pos he) hm j hj.continuousOn
  rw [← eq_sub_iff_add_eq] at hq
  simp_rw [taylor_line hf hg hj] at hq
  exact hq.trans (cancel_affine P.trace f l _ _)

theorem line_interval {l R : ℝ} (hb : boxSupport ζ l R) (s : ℝ) (e a : ι → ℝ) :
    ∃ c d : ℝ, (∀ i, e i ∈ Icc c d) ∧ (∀ i, a i ∈ Icc c d) ∧
      ∀ᵐ z ∂ζ, s*z.1+z.2 ∈ Icc c d := by
  let w := fun z : ℝ × ℝ => s*z.1+z.2
  have hw : Continuous w := by unfold w; fun_prop
  have hc := ((finite_range e).isCompact.union (finite_range a).isCompact).union
    ((show IsCompact (Icc l R ×ˢ Icc l R) from isCompact_Icc.prod isCompact_Icc).image hw)
  obtain ⟨c,hl⟩ := hc.bddBelow
  obtain ⟨d,hd⟩ := hc.bddAbove
  refine ⟨c,d,fun i => ?_,fun i => ?_,hb.mono (fun z hz => ?_)⟩
  · exact ⟨hl (Or.inl (Or.inl (mem_range_self i))),hd (Or.inl (Or.inl (mem_range_self i)))⟩
  · exact ⟨hl (Or.inl (Or.inr (mem_range_self i))),hd (Or.inl (Or.inr (mem_range_self i)))⟩
  · exact ⟨hl (Or.inr (mem_image_of_mem w hz)),hd (Or.inr (mem_image_of_mem w hz))⟩

#print axioms PowerLine.smooth
end
end RefinedBMVShift
