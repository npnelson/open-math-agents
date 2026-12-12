import ForwardProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic

/-! A right second derivative including its precise value at equality. -/
namespace RefinedBMVShift
open Set Filter
open scoped Topology
noncomputable section

def stepSize (n : ℕ) : ℝ := 1/(n+1:ℝ)
theorem step_pos (n : ℕ) : 0 < stepSize n := by unfold stepSize; positivity
theorem step_lim : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def sqLow (c u b : ℝ) := (max (u-c*b) 0)^2 / c

private theorem delta_formula {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (u b : ℝ) :
    delta2 h (sqLow c u) b =
      ((max (u-c*b-2*(c*h)) 0)^2 - 2*(max (u-c*b-c*h) 0)^2 +
        (max (u-c*b) 0)^2)/(c*h^2) := by
  unfold delta2 fwd sqLow
  rw [show u-c*(b+h+h) = u-c*b-2*(c*h) by ring, show u-c*(b+h)=u-c*b-c*h by ring]
  field_simp
  ring

private theorem ramp_bounds {t : ℝ} (ht : 0 < t) (q : ℝ) :
    0 ≤ (max (q-2*t) 0)^2 - 2*(max (q-t) 0)^2 + (max q 0)^2 ∧
    (max (q-2*t) 0)^2 - 2*(max (q-t) 0)^2 + (max q 0)^2 ≤ 2*t^2 := by
  rcases le_total q 0 with h|h
  · rw [max_eq_right h, max_eq_right (by linarith : q-2*t ≤ 0),
        max_eq_right (by linarith : q-t ≤ 0)]
    constructor <;> nlinarith
  rw [max_eq_left h]
  rcases le_total q t with h₁|h₁
  · rw [max_eq_right (by linarith : q-2*t ≤ 0), max_eq_right (by linarith : q-t ≤ 0)]
    constructor <;> nlinarith
  rw [max_eq_left (sub_nonneg.mpr h₁)]
  rcases le_total q (2*t) with h₂|h₂
  · rw [max_eq_right (sub_nonpos.mpr h₂)]
    constructor <;> nlinarith [sq_nonneg (q-2*t), mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  rw [max_eq_left (sub_nonneg.mpr h₂)]
  constructor <;> nlinarith

theorem delta_bound {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (u b : ℝ) :
    ‖delta2 h (sqLow c u) b‖ ≤ 2*c := by
  obtain ⟨h₁,h₂⟩ := ramp_bounds (mul_pos hc hh) (u-c*b)
  rw [delta_formula hc hh, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h₁ (by positivity))]
  exact (div_le_iff₀ (by positivity : 0 < c*h^2)).mpr (by linarith)

theorem delta_limit {c : ℝ} (hc : 0 < c) (u b : ℝ) :
    Tendsto (fun n => delta2 (stepSize n) (sqLow c u) b) atTop
      (𝓝 (if c*b < u then 2*c else 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases hu : c*b < u
  · have he : ∀ᶠ n in atTop, stepSize n < (u-c*b)/(2*c) :=
      step_lim.eventually (gt_mem_nhds (div_pos (sub_pos.mpr hu) (by positivity)))
    filter_upwards [he] with n hn
    have hh := step_pos n
    have hx := (lt_div_iff₀ (by positivity : 0 < 2*c)).mp hn
    rw [delta_formula hc hh, if_pos hu, max_eq_left (sub_nonneg.mpr hu.le),
      max_eq_left (by nlinarith : 0 ≤ u-c*b-2*(c*stepSize n)),
      max_eq_left (by nlinarith : 0 ≤ u-c*b-c*stepSize n)]
    field_simp
    ring
  · filter_upwards with n
    have hh := step_pos n
    rw [delta_formula hc hh, if_neg hu, max_eq_right (sub_nonpos.mpr (le_of_not_gt hu)),
      max_eq_right (by nlinarith : u-c*b-2*(c*stepSize n) ≤ 0),
      max_eq_right (by nlinarith : u-c*b-c*stepSize n ≤ 0)]
    simp

#print axioms delta_limit
#print axioms delta_bound
end
end RefinedBMVShift
