import CutReversion

namespace RefinedBMVShift
open PowerSeries
noncomputable section

theorem make_reciprocal (u : PowerSeries ℝ) (hu : constantCoeff u ≠ 0) :
    ∃ h g : PowerSeries ℝ, h*g = 1 ∧ subst (X*h) u = h ∧
      constantCoeff h = constantCoeff u ∧ constantCoeff g = (constantCoeff u)⁻¹ := by
  let P := X*u⁻¹
  have hp : constantCoeff P = 0 := by simp [P]
  have h1 : IsUnit (coeff 1 P) := by simp [P,coeff_succ_X_mul,hu]
  let Q := P.substInvOfIsUnit h1
  have hs : HasSubst Q := HasSubst.substInvOfIsUnit P h1
  let h : PowerSeries ℝ := subst Q u
  let g : PowerSeries ℝ := subst Q u⁻¹
  have he : h*g = 1 := by
    unfold h g
    rw [← subst_mul hs, PowerSeries.mul_inv_cancel u hu]
    simpa using (subst_C (a := Q) (1 : ℝ))
  have hQ : Q*g = X := by
    have hq := subst_substInvOfIsUnit_right P hp h1
    change subst Q (X*u⁻¹) = _ at hq
    rwa [subst_mul hs, subst_X hs] at hq
  have e : X*h = Q := by
    calc
      _ = Q*(h*g) := by rw [← hQ]; ring
      _ = Q := by rw [he, mul_one]
  have hh : constantCoeff h = constantCoeff u := by
    have eq := congrArg (coeff 1) e
    change coeff (0+1) (X*h) = coeff 1 Q at eq
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff] at eq
    rw [eq]
    simp [Q, coeff_one_substInvOfIsUnit, P, coeff_succ_X_mul]
  refine ⟨h,g,he,by rw [e],hh,?_⟩
  have h₁ := congrArg constantCoeff he
  rw [map_mul,map_one,hh] at h₁
  exact (inv_eq_of_mul_eq_one_right h₁).symm

#print axioms make_reciprocal
end
end RefinedBMVShift
