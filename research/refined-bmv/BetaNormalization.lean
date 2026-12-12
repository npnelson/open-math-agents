import Mathlib.Probability.Distributions.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Cancellation for the lower hinge. The binomial moment coefficient
and the beta integral have reciprocal gamma factors. -/
namespace RefinedBMVShift
open Real ProbabilityTheory MeasureTheory Set
noncomputable section

def binMoment (r : ℝ) (q : ℕ) : ℝ :=
  Gamma ((1+r)*q+1) / (Gamma (r*q+1)*Gamma ((q:ℝ)+1))

theorem bin_cancel {r : ℝ} (hr : 0 < r) {q : ℕ} (hq : 0 < q) :
    r/(1+r) * binMoment r q * beta (r*q) q = 1/(q:ℝ) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have hx := mul_pos hr hp
  have hy : 0 < (1+r)*q := by positivity
  have h₁ := (Gamma_pos_of_pos hp).ne'
  have h₂ := (Gamma_pos_of_pos hx).ne'
  have h₃ := (Gamma_pos_of_pos hy).ne'
  rw [binMoment, beta, show r*(q:ℝ)+q = (1+r)*q by ring,
    Gamma_add_one hy.ne', Gamma_add_one hx.ne', Gamma_add_one hp.ne']
  field_simp

theorem beta_real_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ioo (0:ℝ) 1, t^(a-1) * (1-t)^(b-1)) = beta a b := by
  rw [beta_eq_betaIntegralReal a b ha hb, Complex.betaIntegral,
    intervalIntegral.integral_of_le (by norm_num), ← integral_Ioc_eq_integral_Ioo,
    ← RCLike.re_to_complex, ← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    norm_cast
    rw [← Complex.ofReal_cpow, ← Complex.ofReal_cpow, RCLike.re_to_complex,
        Complex.re_mul_ofReal, Complex.ofReal_re]
    all_goals linarith [ht.1,ht.2]
  · convert! Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by simp), IntegrableOn]

def bump (r t : ℝ) := t^r * (1-t)

theorem beta_bump {r : ℝ} (hr : 0 < r) (j : ℕ) :
    (∫ t in Ioo (0:ℝ) 1, t^(r-1) * bump r t ^ j) =
      beta (r*((j+1:ℕ):ℝ)) ((j+1:ℕ):ℝ) := by
  rw [← beta_real_integral (by positivity) (by positivity)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht' : 0 < t := ht.1
  simp only [bump]
  rw [mul_pow, ← mul_assoc, ← Real.rpow_mul_natCast ht'.le,
    ← Real.rpow_add ht', Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast,
    show r-1 + r*(j:ℝ) = r*(j+1)-1 by ring]

theorem bump_cancel {r : ℝ} (hr : 0 < r) (j : ℕ) :
    r/(1+r)*binMoment r (j+1)*(∫ t in Ioo (0:ℝ) 1, t^(r-1)*bump r t ^ j) =
      1/((j+1:ℕ):ℝ) := by
  rw [beta_bump hr]
  exact bin_cancel hr (Nat.succ_pos _)

#print axioms bump_cancel
end
end RefinedBMVShift
