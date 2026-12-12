import HingeDensity
import TaylorMoment
import Mathlib.MeasureTheory.Integral.Prod

/-! Continuous hinge superpositions. The endpoints need no nondegeneracy assumption. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable {l R : ℝ} {f : ℝ → ℝ}

def liftHinge (l R : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ t in l..R, f t * max (x-t) 0

theorem liftHinge_pow {x : ℝ} (hx : x ∈ Icc l R) (k : ℕ) :
    liftHinge l R (fun t => t^k) x =
      (x^(k+2) - (l^(k+2)+(x-l)*(((k:ℝ)+2)*l^(k+1))))/(((k:ℝ)+1)*((k:ℝ)+2)) := by
  rw [eq_div_iff (by positivity), mul_comm, mul_comm ((k:ℝ)+1), ← rem_pow]
  congr 1
  have hc : Continuous (fun t : ℝ => t^k * max (x-t) 0) := by fun_prop
  unfold liftHinge remAt
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable l x) (hc.intervalIntegrable x R)]
  have hz : (∫ t in x..R, t^k * max (x-t) 0) = 0 := by
    conv_rhs => rw [← intervalIntegral.integral_zero (a := x) (b := R) (μ := volume) (E := ℝ)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.2] at ht
    simp [max_eq_right (sub_nonpos.mpr ht.1)]
  rw [hz, add_zero]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hx.1] at ht
  dsimp only
  rw [max_eq_left (sub_nonneg.mpr ht.2), mul_comm]

theorem cont_segment (x y : ℝ) :
    Continuous (fun t => ∫ w in (0:ℝ)..1, max (linePt x y w-t) 0) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t w => max (linePt x y w-t) 0)
  unfold Function.uncurry linePt
  fun_prop

theorem lift_segment (h : l ≤ R) (hf : Continuous f) (x y : ℝ) :
    (∫ t in l..R, f t * ∫ w in (0:ℝ)..1, max (linePt x y w-t) 0) =
      ∫ w in (0:ℝ)..1, liftHinge l R f (linePt x y w) := by
  let F := fun t w => f t * max (linePt x y w-t) 0
  have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F linePt; fun_prop
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc l R)).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := l) (b := R)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))
      (μ := volume.prod volume)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [liftHinge, intervalIntegral.integral_of_le h,
    intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  exact integral_integral_swap hi

#print axioms lift_segment
end
end RefinedBMVShift
