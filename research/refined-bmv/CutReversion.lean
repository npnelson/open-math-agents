import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A coefficient change of variables for the reciprocal quotient roots.
This is a formal Lagrange inversion argument using a single shift. -/
namespace RefinedBMVShift
open PowerSeries
noncomputable section

variable {h g : PowerSeries ℝ}

def cutJac (g h : PowerSeries ℝ) := 1 - X * derivative ℝ g * h

theorem jac_zero (he : h*g = 1) (m : ℕ) :
    coeff (m+1) (g^(m+1)*cutJac g h) = 0 := by
  have e : g^(m+1)*cutJac g h = g^(m+1)-X*(g^m*derivative ℝ g) := by
    unfold cutJac
    rw [mul_sub, mul_one]
    congr 1
    rw [pow_succ]
    calc
      _ = X*(g^m*derivative ℝ g)*(h*g) := by ring
      _ = _ := by rw [he,mul_one]
  have hd := coeff_derivative (g^(m+1)) m
  rw [derivative_pow, Nat.add_sub_cancel, mul_assoc,
    ← map_natCast (C : ℝ →+* PowerSeries ℝ), coeff_C_mul, Nat.cast_succ] at hd
  rw [e,map_sub,coeff_succ_X_mul,sub_eq_zero]
  apply mul_left_cancel₀ (by positivity : (m:ℝ)+1 ≠ 0)
  rw [hd, mul_comm]

theorem change_coeff (he : h*g = 1) (m : ℕ) (f : PowerSeries ℝ) :
    coeff m (subst (X*h) f * g^m * cutJac g h) = coeff m f := by
  have hs : HasSubst (X*h) := HasSubst.of_constantCoeff_zero' (by simp)
  obtain ⟨p,hp⟩ : ∃ p : PowerSeries ℝ, f = X*p+C (constantCoeff f) := by
    exact ⟨_, (eq_shift_mul_X_add_const f).trans (by rw [mul_comm _ X])⟩
  induction m generalizing f p with
  | zero =>
    rw [hp,subst_add hs,subst_mul hs,subst_X hs,subst_C]
    change coeff 0 (((X*h)*subst (X*h) p + C (constantCoeff f))*g^0*cutJac g h) = _
    simp [cutJac]
  | succ m ih =>
    have ih' : coeff m (subst (X*h) p * g^m * cutJac g h) = coeff m p := by
      exact ih p _ ((eq_shift_mul_X_add_const p).trans (by rw [mul_comm _ X]))
    rw [hp,subst_add hs,subst_mul hs,subst_X hs,subst_C]
    change coeff (m+1) (((X*h)*subst (X*h) p + C (constantCoeff f))*g^(m+1)*cutJac g h) = _
    have hx : (X*h)*subst (X*h) p * g^(m+1)*cutJac g h =
        X*(subst (X*h) p * g^m * cutJac g h) := by
      rw [pow_succ]
      calc
        _ = X*(subst (X*h) p * g^m * cutJac g h)*(h*g) := by ring
        _ = _ := by rw [he,mul_one]
    rw [add_mul, add_mul, hx, map_add, coeff_succ_X_mul, ih', mul_assoc (C _),
      coeff_C_mul, jac_zero he, map_add, coeff_succ_X_mul]
    simp

theorem reciprocal_coeff {f : PowerSeries ℝ} (he : h*g = 1) (hf : subst (X*h) f = h) (k : ℕ) :
    coeff (k+2) (f^(k+1)) = -((k:ℝ)+1)*coeff (k+2) g := by
  have hs : HasSubst (X*h) := HasSubst.of_constantCoeff_zero' (by simp)
  have hpow : h^(k+1)*g^(k+2) = g := by
    rw [pow_succ g (k+1), ← mul_assoc, ← mul_pow, he, one_pow, one_mul]
  have hj : g*cutJac g h = g-X*derivative ℝ g := by
    unfold cutJac
    rw [mul_sub, mul_one]
    congr 1
    calc
      _ = X*derivative ℝ g*(h*g) := by ring
      _ = _ := by rw [he,mul_one]
  rw [← change_coeff he, subst_pow hs, hf, hpow, hj, map_sub, coeff_succ_X_mul, coeff_derivative]
  push_cast
  ring

#print axioms reciprocal_coeff
end
end RefinedBMVShift
