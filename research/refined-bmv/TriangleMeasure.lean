import ProjectionPowers

/-! The reference measure for a list v has density ∑ (vᵢ-w)₊
on [0,M]. Its moments are trace powers divided by two consecutive
integers. Comparing positive measures avoids signed moment problems. -/
namespace RefinedBMVShift
open Real MeasureTheory Set Filter
noncomputable section

variable {d : ℕ}

def tents (v : Fin d → ℝ) (w : ℝ) := ∑ i, max (v i-w) 0
def triangles (M : ℝ) (v : Fin d → ℝ) :=
  (volume.restrict (Icc (0:ℝ) M)).withDensity (fun w => ENNReal.ofReal (tents v w))

theorem tents_pos (v : Fin d → ℝ) (w : ℝ) : 0 ≤ tents v w :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)

theorem tents_cont (v : Fin d → ℝ) : Continuous (tents v) := by
  unfold tents
  fun_prop

instance triangles_finite (M : ℝ) (v : Fin d → ℝ) : IsFiniteMeasure (triangles M v) := by
  constructor
  rw [triangles, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt
    ((tents_cont v).continuousOn.integrableOn_Icc (a := 0) (b := M)).2

theorem triangles_box (M : ℝ) (v : Fin d → ℝ) : ∀ᵐ w ∂triangles M v, w ∈ Icc (0:ℝ) M :=
  (ae_restrict_mem measurableSet_Icc).filter_mono
    (withDensity_absolutelyContinuous (volume.restrict (Icc (0:ℝ) M)) _).ae_le

theorem triangles_apply (M : ℝ) (v : Fin d → ℝ) (g : ℝ → ℝ) :
    (∫ w, g w ∂triangles M v) = ∫ w in Icc (0:ℝ) M, g w * tents v w := by
  rw [triangles, integral_withDensity_eq_integral_toReal_smul
    (tents_cont v).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  dsimp only
  rw [ENNReal.toReal_ofReal (tents_pos _ _), smul_eq_mul, mul_comm]

theorem tents_integrable (M : ℝ) (v : Fin d → ℝ) {g : ℝ → ℝ} (hg : Integrable g) :
    IntegrableOn (fun w => g w * tents v w) (Icc (0:ℝ) M) := by
  refine hg.integrableOn.mul_bdd (tents_cont v).aestronglyMeasurable
    (c := tents v 0) (ae_restrict_of_forall_mem measurableSet_Icc fun w hw => ?_)
  rw [Real.norm_of_nonneg (tents_pos _ _)]
  exact Finset.sum_le_sum fun i _ => max_le_max (sub_le_sub_left hw.1 _) le_rfl

theorem triangles_integrable (M : ℝ) (v : Fin d → ℝ) {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable g (triangles M v) := by
  rw [triangles, integrable_withDensity_iff_integrable_smul'
    (tents_cont v).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (tents_integrable M v hg).congr (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (tents_pos _ _), smul_eq_mul, mul_comm]

private theorem one_triangle {M v : ℝ} (hv : v ∈ Icc (0:ℝ) M) (k : ℕ) :
    ((k:ℝ)+2)*(k+1:ℝ)*(∫ w in Icc (0:ℝ) M, w^k * max (v-w) 0) = v^(k+2) := by
  have he : (fun w : ℝ => w^k * max (v-w) 0) =
      (Iic v).indicator (fun w => v*w^k-w^(k+1)) := by
    ext w
    by_cases h : w ≤ v
    · rw [indicator_of_mem (mem_Iic.mpr h), max_eq_left (sub_nonneg.mpr h), pow_succ]
      ring
    · rw [indicator_of_notMem (show w ∉ Iic v from h), max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), mul_zero]
  rw [integral_Icc_eq_integral_Ioc, he, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioc_of_le hv.2,
    ← intervalIntegral.integral_of_le hv.1,
    intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => v*x^k) by fun_prop).intervalIntegrable _ _)
      ((continuous_pow _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, zero_pow (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _)]
  push_cast
  rw [show v^(k+2) = v^(k+1)*v from pow_succ _ _]
  field_simp
  ring

theorem triangle_moment {M : ℝ} {v : Fin d → ℝ} (hv : ∀ i, v i ∈ Icc (0:ℝ) M) (k : ℕ) :
    ((k:ℝ)+2)*(k+1:ℝ)*(∫ w, w^k ∂triangles M v) = ∑ i, v i^(k+2) := by
  rw [triangles_apply]
  simp only [tents, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ =>
    (show Continuous (fun w : ℝ => w^k * max (v i-w) 0) by fun_prop).continuousOn.integrableOn_Icc),
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => one_triangle (hv i) k)

#print axioms triangle_moment
end
end RefinedBMVShift
