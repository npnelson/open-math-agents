import TraceSeries
import Mathlib.LinearAlgebra.Vandermonde

/-! For a simple first spectrum the ordinary trace power series determine
each slope. No differentiable eigenvector selection is involved. -/
namespace RefinedBMVShift
open PowerSeries Finset OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {L : Fin d → PowerSeries ℝ} {a : Fin d → ℝ} {B : CMatrix d}

theorem first_series_power (f : PowerSeries ℝ) (n : ℕ) :
    coeff 1 (f^(n+1)) = ((n:ℝ)+1) * coeff 1 f * (constantCoeff f)^n := by
  have e := coeff_derivative (f^(n+1)) 0
  rw [derivative_pow, Nat.add_sub_cancel, coeff_zero_eq_constantCoeff,
    map_mul, map_mul, map_pow, map_natCast] at e
  have he : constantCoeff (derivative ℝ f) = coeff 1 f := by
    rw [← coeff_zero_eq_constantCoeff, coeff_derivative]
    simp
  rw [he] at e
  simp only [Nat.cast_succ, Nat.cast_zero, zero_add, mul_one] at e
  rw [← e]
  ring

theorem first_slope (hi : Function.Injective a) (hc : ∀ i, constantCoeff (L i) = a i)
    (ht : traceSeries a B L) (i : Fin d) : coeff 1 (L i) = (B i i).re := by
  let v := fun i => coeff 1 (L i) - (B i i).re
  have he : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
    intro j
    have hh := ht (j.val+1) 1
    have hw := sub_eq_zero.mp (loss_one a B j.val)
    simp only [first_series_power, hc, Nat.add_sub_cancel, Nat.choose_one_right, Nat.cast_succ,
      hw, pow_one, mul_assoc, ← Finset.mul_sum] at hh
    have hh' := mul_left_cancel₀ (by positivity : (j.val:ℝ)+1 ≠ 0) hh
    simp only [v, sub_mul, sum_sub_distrib, hh']
    exact sub_eq_zero.mpr (sum_congr rfl fun i _ => mul_comm _ _)
  exact sub_eq_zero.mp (congrFun he i)

#print axioms first_slope
end
end RefinedBMVShift
