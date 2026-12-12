import FiniteComparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integrate the *difference* in (6) on a common finite support.
At m=2 the layer operator is evaluation at zero. -/

namespace RefinedBMVShift
open Real MeasureTheory
noncomputable section

def layer (m : ℕ) (R : ℝ) (f : ℝ → ℝ) : ℝ :=
  if m = 2 then f 0 else
    (m : ℝ)*(m-1:ℝ)*(m-2:ℝ)/2 * ∫ u in (0:ℝ)..R, u^(m-3) * f u

def clippedPair (X Y u : ℝ) :=
  (X-u)*(Y-u) - max (u-X) 0 * max (u-Y) 0

private theorem poly_integral (d : ℕ) (X Y : ℝ) :
    (∫ u in (0:ℝ)..X, u^d * ((X-u)*(Y-u))) =
      X*Y*(X^(d+1)/(d+1:ℝ)) - (X+Y)*(X^(d+2)/(d+2:ℝ)) + X^(d+3)/(d+3:ℝ) := by
  have he (u : ℝ) : u^d * ((X-u)*(Y-u)) =
      (X*Y)*u^d - (X+Y)*u^(d+1) + u^(d+2) := by
    rw [pow_succ, pow_succ, pow_succ]
    ring
  have h₁ : Continuous (fun u : ℝ => X*Y*u^d) := by fun_prop
  have h₂ : Continuous (fun u : ℝ => (X+Y)*u^(d+1)) := by fun_prop
  have h₃ : Continuous (fun u : ℝ => u^(d+2)) := by fun_prop
  have h₄ : Continuous (fun u : ℝ => X*Y*u^d - (X+Y)*u^(d+1)) := h₁.sub h₂
  simp_rw [he]
  rw [intervalIntegral.integral_add (h₄.intervalIntegrable _ _)
    (h₃.intervalIntegrable _ _), intervalIntegral.integral_sub (h₁.intervalIntegrable _ _)
    (h₂.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

private theorem clipped_integral (d : ℕ) (R X Y : ℝ) (hx : 0 ≤ X) (hxy : Y ≤ X) (hr : X ≤ R) :
    (∫ u in (0:ℝ)..R, u^d * clippedPair X Y u) =
      X*Y*(X^(d+1)/(d+1:ℝ)) - (X+Y)*(X^(d+2)/(d+2:ℝ)) + X^(d+3)/(d+3:ℝ) := by
  have hc : Continuous (fun u : ℝ => u^d * clippedPair X Y u) := by unfold clippedPair; fun_prop
  have hz : (∫ u in X..R, u^d * clippedPair X Y u) = ∫ _ in X..R, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hr
    intro u hu
    dsimp only [clippedPair]
    rw [max_eq_left (sub_nonneg.mpr hu.1.le), max_eq_left (sub_nonneg.mpr (hxy.trans hu.1.le))]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 X)
    (hc.intervalIntegrable X R), hz, intervalIntegral.integral_zero, add_zero, ← poly_integral]
  apply intervalIntegral.integral_congr_Ioo_of_le hx
  intro u hu
  dsimp only [clippedPair]
  rw [max_eq_right (sub_nonpos.mpr hu.2.le), zero_mul, sub_zero]

set_option maxHeartbeats 800000 in
private theorem ordered_moment (m : ℕ) (hm : 2 ≤ m) (R l k : ℝ)
    (hk : k ≤ l) (hr : exp l ≤ R) :
    layer m R (clippedPair (exp l) (exp k)) = pairMoment m l k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  cases d with
  | zero =>
    norm_num [layer, clippedPair, pairMoment, max_eq_right (neg_nonpos.mpr (exp_pos l).le),
      exp_add]
  | succ d =>
    rw [show 2 + d.succ = d+3 by omega]
    unfold layer pairMoment
    rw [if_neg (by omega), Nat.add_sub_cancel, clipped_integral d _ _ _
        (exp_pos l).le (exp_le_exp.mpr hk) hr,
        show ((↑(d+3 : ℕ) : ℝ)-1) = ↑(d+2 : ℕ) by push_cast; ring,
        exp_add, exp_nat_mul, exp_nat_mul]
    push_cast
    rw [show exp l ^ (d+3) = exp l ^ (d+1) * exp l * exp l by rw [pow_succ, pow_succ],
        show exp l ^ (d+2) = exp l ^ (d+1) * exp l by rw [pow_succ]]
    field_simp
    ring

theorem pair_integral (m : ℕ) (hm : 2 ≤ m) (R l k : ℝ) (hl : exp l ≤ R) (hk : exp k ≤ R) :
    layer m R (clippedPair (exp l) (exp k)) = pairMoment m (max l k) (min l k) := by
  rcases le_total k l with h|h
  · rw [max_eq_left h, min_eq_right h]
    exact ordered_moment m hm R l k h hl
  · rw [max_eq_right h, min_eq_left h,
        show clippedPair (exp l) (exp k) = clippedPair (exp k) (exp l) by
          funext u; unfold clippedPair; ring]
    exact ordered_moment m hm R k l h hk

#print axioms pair_integral
end
end RefinedBMVShift
