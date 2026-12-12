import BetaNormalization
import Mathlib.Data.Nat.Choose.Cast

/-! Integrate one coefficient of a pole at the right endpoint of a cut.
Only orders 1 through k+1 occur in the ordinary density. -/
namespace RefinedBMVShift
open MeasureTheory Set Real ProbabilityTheory
noncomputable section

theorem cut_beta {a : ℝ} (ha : 0 < a) (j k : ℕ) :
    (∫ t in (0:ℝ)..a, t^j*(a-t)^k) =
      a^(j+k+1)*j.factorial*k.factorial / ((j+k+1).factorial : ℝ) := by
  have hb := beta_real_integral (a := (j:ℝ)+1) (b := (k:ℝ)+1) (by positivity) (by positivity)
  rw [add_sub_cancel_right, add_sub_cancel_right, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, beta, Gamma_nat_eq_factorial,
      Gamma_nat_eq_factorial,
      show (j:ℝ)+1+((k:ℝ)+1) = ((j+k+1 : ℕ):ℝ)+1 by push_cast; ring,
      Gamma_nat_eq_factorial] at hb
  simp only [Real.rpow_natCast] at hb
  have he := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun t => t^j*(a-t)^k) ha.ne'
  have ht : (fun t : ℝ => (a*t)^j*(a-a*t)^k) =
      (fun t => a^(j+k)*(t^j*(1-t)^k)) := by
    funext t
    rw [show a-a*t = a*(1-t) by ring, mul_pow, mul_pow, pow_add]
    ring
  rw [ht, intervalIntegral.integral_const_mul, hb, mul_zero, mul_one, smul_eq_mul] at he
  have he := congrArg (a * ·) he
  change a * _ = a * (a⁻¹ * _) at he
  rw [mul_inv_cancel_left₀ ha.ne'] at he
  rw [← he]
  ring

theorem cut_pole {a : ℝ} (ha : 0 < a) (j k r : ℕ) (hr : r ≤ k) :
    (j+k+1).choose (k+1) * ((k:ℝ)+1) *
      ((k.choose r:ℝ) * ∫ t in (0:ℝ)..a, t^j * (a-t)^(k-r)) =
      ((j+k+1).choose r:ℝ)*a^(j+k+1-r) := by
  rw [cut_beta ha, Nat.cast_choose ℝ (by omega : k+1 ≤ j+k+1), Nat.cast_choose ℝ hr,
    Nat.cast_choose ℝ (by omega : r ≤ j+k+1), show j+k+1-(k+1) = j by omega,
    show j+(k-r)+1 = j+k+1-r by omega, Nat.factorial_succ k]
  push_cast
  field_simp

#print axioms cut_pole
end
end RefinedBMVShift
