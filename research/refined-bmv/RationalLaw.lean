import BinomialScale
import BetaFactors
import BetaUniform

/-! An explicit binomial moment law for every positive rational r.
There is no coprimality condition or upper bound on r. -/
namespace RefinedBMVShift
open Real MeasureTheory Set
noncomputable section

theorem binLaw_ratio {N L : ℕ} (hN : 0 < N) (hL : 0 < L) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ BinLaw ((N:ℝ)/L) ν := by
  let r := (N:ℝ)/L
  have hr : 0 < r := by unfold r; positivity
  have h : unitMoments (combined N L) :=
    unit_sum Finset.univ (fun i v => gammaDiff v (grid i) - gammaDiff v (paired N L i))
      (fun i => unit_beta (grid_pos i) (grid_le_paired N L i))
  obtain ⟨μ,hμ,hs,hm⟩ := h
  let X := fun z : ℝ => exp (logScale r) * z^(1/(L:ℝ))
  have hX : Measurable X := by unfold X; fun_prop
  have hb : ∀ᵐ x ∂μ.map X, x ∈ Ioc (0:ℝ) (exp (logScale r)) := by
    apply (ae_map_iff hX.aemeasurable measurableSet_Ioc).mpr
    filter_upwards [hs] with z hz
    have hz' : 0 < z := hz.1
    unfold X
    exact ⟨by positivity, mul_le_of_le_one_right (exp_pos _).le
      (rpow_le_one hz'.le hz.2 (by positivity))⟩
  refine ⟨μ.map X, inferInstance, ?_, ?_⟩
  · filter_upwards [hb] with x hx
    refine ⟨hx.1, fun t ht => ?_⟩
    have hp : 0 ≤ bump r t := mul_nonneg (rpow_nonneg ht.1.le _) (sub_nonneg.mpr ht.2.le)
    exact (mul_le_mul_of_nonneg_right hx.2 hp).trans (scale_bound hr ht)
  · intro j
    rw [integral_map hX.aemeasurable (continuous_pow j).aestronglyMeasurable,
        ← cancel_grid hN hL, exp_add, exp_nat_mul, ← hm _ (by positivity), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hs] with z hz
    unfold X
    rw [mul_pow, rpow_mul_natCast hz.1.le]

#print axioms binLaw_ratio
end
end RefinedBMVShift
