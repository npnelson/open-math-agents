import Mathlib.Analysis.SpecificLimits.Basic

/-! An explicit finite grid, with a denominator and radius both equal to n.
The two natural coordinates implement a signed numerator. -/
namespace RefinedBMVShift
open Filter Topology
noncomputable section

abbrev Digit (n : ℕ) := Fin (n^2+1) × Fin (n^2+1)

def gridVal (n : ℕ) (w : Digit n) : ℝ :=
  ((w.1.val : ℝ) - w.2.val) / n

def truncDigit (n : ℕ) (x : ℝ) : Fin (n^2+1) :=
  ⟨min (n^2) ⌊x * (n:ℝ)⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

def roundDigit (n : ℕ) (x : ℝ) : Digit n :=
  (truncDigit n (max x 0), truncDigit n (max (-x) 0))

theorem trunc_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => ((truncDigit n x).val : ℝ)/n) atTop (𝓝 x) := by
  refine ((tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
  have he : ⌊x*(n:ℝ)⌋₊ ≤ n^2 := by
    have h : x*(n:ℝ) ≤ ((n^2 : ℕ) : ℝ) := by
      push_cast
      rw [sq]
      exact mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)
    exact Nat.floor_le_of_le h
  simp [truncDigit, min_eq_right he]

theorem grid_limit (x : ℝ) :
    Tendsto (fun n => gridVal n (roundDigit n x)) atTop (𝓝 x) := by
  have h := (trunc_limit (le_max_right x 0)).sub (trunc_limit (le_max_right (-x) 0))
  have he : max x 0 - max (-x) 0 = x := by
    rcases le_total x 0 with h'|h'
    · rw [max_eq_right h', max_eq_left (neg_nonneg.mpr h')]; ring
    · rw [max_eq_left h', max_eq_right (neg_nonpos.mpr h')]; ring
  rw [he] at h
  simpa only [gridVal, roundDigit, sub_div] using h

theorem mesh_limit {ι : Type} (p : ι → ℝ) :
    Tendsto (fun n => fun i => gridVal n (roundDigit n (p i))) atTop (𝓝 p) :=
  tendsto_pi_nhds.mpr (fun i => grid_limit (p i))

#print axioms mesh_limit
end
end RefinedBMVShift
