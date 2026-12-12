import SeriesFixed
import WordMean
import Mathlib.Tactic.LinearCombination

/-! Solve for a column with j-th component one, by iteration modulo
successive powers of X. The scalar correction is the j-th row of B times
that column. -/
namespace RefinedBMVShift
open PowerSeries Finset Matrix OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B : CMatrix d}

def rowSeries (B : CMatrix d) (v : Fin d → PowerSeries ℂ) (i : Fin d) :=
  ∑ k, C (B i k) * v k

def pencilSeries (a : Fin d → ℝ) (B : CMatrix d) : Matrix (Fin d) (Fin d) (PowerSeries ℂ) :=
  diagonal (fun i => C (a i : ℂ)) + (X : PowerSeries ℂ) • B.map (C : ℂ →+* PowerSeries ℂ)

theorem series_vector (hi : Function.Injective a) (B : CMatrix d) (j : Fin d) :
    ∃ (v : Fin d → PowerSeries ℂ) (μ : PowerSeries ℂ),
      (∀ i, constantCoeff (v i) = if i = j then 1 else 0) ∧
      constantCoeff μ = (a j : ℂ) ∧ ∀ i, (pencilSeries a B *ᵥ v) i = v i*μ := by
  let F (v : Fin d → PowerSeries ℂ) (i : Fin d) :=
    (if i = j then 1 else 0) + X*(C ((a j - a i : ℂ)⁻¹) *
      (rowSeries B v i - v i * rowSeries B v j))
  have hF : ∃ x, F x = x := by
    apply fixed_series
    intro n x y h i
    have hr (k) : agrees n (rowSeries B x k) (rowSeries B y k) :=
      agrees.sum fun l => agrees.mul (fun _ _ => rfl) (h l)
    exact agrees.step _ (agrees.mul (fun _ _ => rfl) ((hr i).sub ((h i).mul (hr j))))
  obtain ⟨v,hv⟩ := hF
  refine ⟨v,C (a j : ℂ) + X*rowSeries B v j,?_,by simp,?_⟩
  · intro i
    rw [← congrFun hv i]
    by_cases h : i = j <;> simp [F,h]
  intro i
  have e := congrFun hv i
  change (if i = j then 1 else 0) + X*(C ((a j - a i : ℂ)⁻¹) *
    (rowSeries B v i - v i * rowSeries B v j)) = v i at e
  rw [pencilSeries, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply,
    mulVec_diagonal]
  change C (a i : ℂ) * v i + X*rowSeries B v i = _
  by_cases hij : i = j
  · subst i
    simp at e
    rw [← e]
    ring
  · have hn : (a j - a i : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi.ne (Ne.symm hij))
    rw [if_neg hij, zero_add] at e
    have hh := congrArg (fun y => C (a j - a i : ℂ) * y) e
    rw [mul_left_comm, ← mul_assoc (C _), ← map_mul, mul_inv_cancel₀ hn, map_one,
      one_mul, map_sub] at hh
    linear_combination hh

#print axioms series_vector
end
end RefinedBMVShift
