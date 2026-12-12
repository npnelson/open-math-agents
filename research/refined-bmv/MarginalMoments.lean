import TriangleMeasure

/-! The line-marginal identity follows from ordinary moments. Add the
pinched triangles to the projected measure and recover the unpinched
triangles by compact moment uniqueness. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter
noncomputable section
variable {d : ℕ} {x y : Fin d → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {M : ℝ}

private theorem int_on_box (hμ : ∀ᵐ w ∂μ, w ∈ Icc 0 M)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 M)) : Integrable f μ := by
  have hh := hf.integrableOn_Icc (μ := μ)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hh

private theorem positive_on_box (hμ : ∀ᵐ w ∂μ, w ∈ Icc 0 M) :
    IntervalPositive (Icc 0 M) (fun f => ∫ w, f w ∂μ) :=
  ⟨fun _ _ f g => integral_add (int_on_box hμ f) (int_on_box hμ g),
    fun c f _ => integral_const_mul c f,
    fun _ _ f g h => integral_mono_ae (int_on_box hμ f) (int_on_box hμ g) (hμ.mono h)⟩

theorem triangle_balance (hx : ∀ i, x i ∈ Icc (0:ℝ) M) (hy : ∀ i, y i ∈ Icc (0:ℝ) M)
    (hμ : ∀ᵐ w ∂μ, w ∈ Icc 0 M)
    (hm : ∀ k : ℕ, (∑ i, x i^(k+2)) =
      (∑ i, y i^(k+2)) + ((k:ℝ)+2)*(k+1:ℝ)*(∫ w, w^k ∂μ)) :
    μ + triangles M y = triangles M x := by
  have hs : ∀ᵐ w ∂μ + triangles M y, w ∈ Icc 0 M :=
    ae_add_measure_iff.mpr ⟨hμ,triangles_box _ _⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  refine moment_unique (positive_on_box hs) (positive_on_box (triangles_box M x))
    ?_ f f.continuous.continuousOn
  intro k
  rw [integral_add_measure (int_on_box hμ (continuous_pow _).continuousOn)
    (int_on_box (triangles_box _ _) (continuous_pow _).continuousOn)]
  apply mul_left_cancel₀ (show ((k:ℝ)+2)*(k+1:ℝ) ≠ 0 by positivity)
  rw [mul_add, triangle_moment hy, triangle_moment hx, hm, add_comm]

private theorem density_as_tents (he : ∑ i, x i = ∑ i, y i) (w : ℝ) :
    lineDensity x y w = tents x w - tents y w := by
  have hh (a : ℝ) : max (w-a) 0 = max (a-w) 0 + (w-a) := by
    rcases le_total a w with h|h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), zero_add]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
  unfold lineDensity tents
  rw [Finset.sum_sub_distrib]
  have hx' (v : Fin d → ℝ) : (∑ i, max (w-v i) 0) = (∑ i, max (v i-w) 0) + ((∑ _i : Fin d, w) - ∑ i, v i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hh (v i)
  rw [hx' x, hx' y, he]
  ring

private theorem density_restrict (hx : ∀ i, x i ∈ Icc (0:ℝ) M)
    (hy : ∀ i, y i ∈ Icc (0:ℝ) M) (he : ∑ i, x i = ∑ i, y i) (g : ℝ → ℝ) :
    (∫ w, g w * lineDensity x y w) =
      ∫ w in Icc (0:ℝ) M, g w * (tents x w - tents y w) := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  dsimp only
  by_cases hw : w ∈ Icc (0:ℝ) M
  · rw [indicator_of_mem hw, density_as_tents he]
  rw [indicator_of_notMem hw]
  by_cases h : w < 0
  · have hx' (i) := max_eq_right (sub_nonpos.mpr (h.le.trans (hx i).1))
    have hy' (i) := max_eq_right (sub_nonpos.mpr (h.le.trans (hy i).1))
    simp [lineDensity,hx',hy']
  · have ht : M ≤ w := le_of_not_ge (fun ha => hw ⟨le_of_not_gt h,ha⟩)
    have hx' (i) := max_eq_right (sub_nonpos.mpr ((hx i).2.trans ht))
    have hy' (i) := max_eq_right (sub_nonpos.mpr ((hy i).2.trans ht))
    simp [density_as_tents he,tents,hx',hy']

theorem marginal_of_balance {ζ : Measure (ℝ × ℝ)} {s : ℝ}
    (hx : ∀ i, x i ∈ Icc (0:ℝ) M) (hy : ∀ i, y i ∈ Icc (0:ℝ) M)
    (he : ∑ i, x i = ∑ i, y i)
    (hb : ζ.map (fun z => s*z.1+z.2) + triangles M y = triangles M x) :
    LineMarginal ζ s x y := by
  intro g hg
  have hi := triangles_integrable M x hg
  rw [← hb] at hi
  have hj := hi.mono_measure (Measure.le_add_right le_rfl)
  have hv := congrArg (fun η : Measure ℝ => ∫ w, g w ∂η) hb
  rw [integral_add_measure hj (triangles_integrable M y hg),
    triangles_apply, triangles_apply, integral_map
      (show Measurable (fun z : ℝ × ℝ => s*z.1+z.2) by fun_prop).aemeasurable
      hj.aestronglyMeasurable] at hv
  rw [density_restrict hx hy he]
  simp_rw [mul_sub]
  rw [integral_sub (tents_integrable M x hg) (tents_integrable M y hg)]
  exact eq_sub_of_add_eq hv

#print axioms marginal_of_balance
#print axioms triangle_balance
end
end RefinedBMVShift
