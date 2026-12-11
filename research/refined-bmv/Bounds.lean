import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/- Supporting lemmas only. This file does not assert the refined BMV conjecture. -/

namespace OneSmallGenerator

open Matrix

/-- Moving the second commutator to the other arc in the trace Hessian. -/
theorem arc_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L U V : Matrix ι ι ℂ) :
    trace ((L * (L * U - U * L) - (L * U - U * L) * L) * V) =
      -trace ((L * U - U * L) * (L * V - V * L)) := by
  generalize (L * U - U * L) = W
  rw [sub_mul, trace_sub, mul_sub, trace_sub, mul_assoc L W V, trace_mul_comm L,
    mul_assoc W V L, mul_assoc W L V]
  abel

/-- k = j + 3. The frequency factor σ and the commutator energy are external. -/
noncomputable def envelope (r : ℝ) (j : ℕ) : ℝ :=
  80 * ((j : ℝ) + 3)^5 * (j + 2) * r^(j + 1) / (Nat.factorial (j + 3) : ℝ)

theorem ratio (r : ℝ) (hr : 0 ≤ r) (j : ℕ) :
    envelope r (j + 1) ≤ (2 * r) * envelope r j := by
  have h : ((j : ℝ) + 4)^4 ≤ 2 * ((j : ℝ) + 3)^4 * (j + 2) := by
    have hp : 0 ≤ 2 * (j : ℝ)^5 + 27 * (j : ℝ)^4 + 140 * (j : ℝ)^3 +
        336 * (j : ℝ)^2 + 338 * (j : ℝ) + 68 := by positivity
    linarith only [hp]
  have hf : 0 < (Nat.factorial (j + 3) : ℝ) := by positivity
  unfold envelope
  rw [show j + 1 + 3 = j + 3 + 1 by omega, Nat.factorial_succ, pow_succ r (j + 1)]
  push_cast
  field_simp
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ r ^ (j + 1) * r * ((j : ℝ) + 3) *
      ((j : ℝ) + 4) by positivity)
  linarith only [hh]

theorem tail (r : ℝ) (hr : 0 ≤ r) (hs : r ≤ 1 / 100000) :
    Summable (envelope r) ∧ ∑' j, envelope r j ≤ 1 / 15 := by
  have h0 (j : ℕ) : 0 ≤ envelope r j := by unfold envelope; positivity
  have h1 : 2 * r < 1 := by linarith
  have h2 : 0 ≤ 2 * r := by positivity
  have bound (j : ℕ) : envelope r j ≤ (2 * r)^j * (6480 * r) := by
    induction j with
    | zero => norm_num [envelope, Nat.factorial_succ]; linarith
    | succ j ih =>
      exact (ratio r hr j).trans ((mul_le_mul_of_nonneg_left ih h2).trans_eq
        (by rw [pow_succ]; ring))
  have g := (hasSum_geometric_of_lt_one h2 h1).mul_right (6480 * r)
  have s := Summable.of_nonneg_of_le h0 bound g.summable
  refine ⟨s, (s.tsum_le_tsum bound g.summable).trans ?_⟩
  rw [g.tsum_eq, inv_mul_eq_div]
  apply (div_le_iff₀ (by linarith : 0 < 1 - 2 * r)).mpr
  linarith

#print axioms arc_identity
#print axioms ratio
#print axioms tail

end OneSmallGenerator
