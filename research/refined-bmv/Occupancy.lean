import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/- The analytic and sign step of the spectral occupancy argument. -/
namespace SpectralOccupancy
open Finset

/-- A linear lower support for exp at the mean of the log weights. -/
theorem mean_exp {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) (a : ℝ)
    (ha : ∑ i, f i = Fintype.card Ω * a) :
    (Fintype.card Ω : ℝ) * Real.exp a ≤ ∑ i, Real.exp (f i) := by
  have hi (i : Ω) : (f i - a + 1) * Real.exp a ≤ Real.exp (f i) := by
    calc
      _ ≤ Real.exp (f i - a) * Real.exp a :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos a).le
      _ = _ := by rw [← Real.exp_add, sub_add_cancel]
  have ht := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [← sum_mul, sum_add_distrib, sum_sub_distrib, ha] at ht
  simpa [sum_const, nsmul_eq_mul] using ht

/-- Signed path weights are allowed. Only their sums in the same class matter. -/
theorem comparison {Ω Γ Λ : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Γ]
    [Fintype Λ] [DecidableEq Λ] (key : Γ → Λ) (weight : Γ → ℝ)
    (logs : Λ → Ω → ℝ) (center : Λ → ℝ)
    (means : ∀ c, ∑ j, logs c j = Fintype.card Ω * center c)
    (coeff : ∀ c, 0 ≤ ∑ i ∈ univ.filter (fun i => key i = c), weight i) :
    (Fintype.card Ω : ℝ) * ∑ i, weight i * Real.exp (center (key i)) ≤
      ∑ i, weight i * ∑ j, Real.exp (logs (key i) j) := by
  have aux (g : Λ → ℝ) :
      ∑ i, weight i * g (key i) =
        ∑ c, (∑ i ∈ univ.filter (fun i => key i = c), weight i) * g c := by
    rw [← sum_fiberwise (s := univ) key]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [aux (fun c => Real.exp (center c)), aux (fun c => ∑ j, Real.exp (logs c j)), mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mean_exp _ _ (means c)) (coeff c)

#print axioms mean_exp
#print axioms comparison
end SpectralOccupancy
