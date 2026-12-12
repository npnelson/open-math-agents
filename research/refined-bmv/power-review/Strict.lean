import Series

/-! Strictness of every finite bound. A positive power of a product of
positive definite matrices is Hermitian only when its factors commute. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace Finset
open scoped ComplexOrder
noncomputable section
variable {d : ℕ} {H K : CMatrix d} {n m : ℕ}

theorem positive_power_commute {C P : CMatrix d} (hc : C.PosDef) (hm : 0 < m)
    (h : Commute (C^m) P) : Commute C P := by
  let U := hc.1.eigenvectorUnitary
  let a := hc.1.eigenvalues
  have he : C = synth U a := by
    have hz := hc.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hz
    exact hz
  have hp (j : ℕ) : C^j = synth U (fun i => (a i)^j) := by
    induction j with
    | zero => simp [synth_const]
    | succ j ih =>
      rw [pow_succ, ih, he, synth_mul]
      simp only [pow_succ]
  rw [hp] at h
  rw [he]
  exact synth_transfer U h (fun i j hij => (pow_left_inj₀ (hc.eigenvalues_pos i).le
    (hc.eigenvalues_pos j).le hm.ne').mp hij)

theorem reverse_power {E Q : CMatrix d} (he : E.PosDef) (hq : Q.PosDef)
    (hm : 0 < m) (h : ((E*E)*Q)^m = (Q*(E*E))^m) : Commute (E*E) Q := by
  let C := E * Q * E
  have hc : C.PosDef := by
    simpa only [he.1.eq] using hq.conjTranspose_mul_mul_same
      (mulVec_injective_iff_isUnit.mpr he.isUnit)
  have hl : C^m * E = E * (Q*(E*E))^m := by
    unfold C
    rw [Matrix.mul_assoc, mul_pow_mul, Matrix.mul_assoc Q]
  have hr : E * C^m = ((E*E)*Q)^m * E := by
    unfold C
    rw [← mul_pow_mul E, ← Matrix.mul_assoc E E Q]
  have hcp : Commute (C^m) (E*E) := by
    change C^m * (E*E) = E * E * C^m
    rw [← Matrix.mul_assoc, hl, Matrix.mul_assoc E E, hr, h, Matrix.mul_assoc]
  have hb := (positive_power_commute hc hm hcp).symm.eq
  change E*E * (E*Q*E) = E*Q*E * (E*E) at hb
  apply he.isUnit.mul_left_cancel
  apply he.isUnit.mul_right_cancel
  simp only [Matrix.mul_assoc] at hb ⊢
  exact hb

theorem reversal_zero_iff (hH : H.IsHermitian) (hK : K.IsHermitian) (hm : 0 < m) :
    reversal H K m = 0 ↔ Commute H K := by
  let t := (m:ℝ)⁻¹ / 2
  let P := exp (t • H)
  let Q := exp (t • K)
  let E := exp ((t/2) • H)
  have ht : t ≠ 0 := by unfold t; positivity
  have hp : Pᴴ = P := (hH.smul (show IsSelfAdjoint t from rfl)).exp
  have hq : Qᴴ = Q := (hK.smul (show IsSelfAdjoint t from rfl)).exp
  have he : E * E = P := by
    unfold E P
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul,
      show t/2 + t/2 = t by ring]
  change hsSquare (((Q*P)^m)ᴴ - (Q*P)^m) / 2 = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left (by norm_num : (2:ℝ) ≠ 0), hsSquare_zero, sub_eq_zero,
    conjTranspose_pow, conjTranspose_mul, hp, hq]
  constructor
  · intro h
    have hh : Commute P Q := by
      rw [← he] at h ⊢
      exact reverse_power (exp_positive (hH.smul (show IsSelfAdjoint (t/2) from rfl)))
        (exp_positive (hK.smul (show IsSelfAdjoint t from rfl))) hm h
    exact (exp_transfer hK ht (exp_transfer hH ht hh).symm).symm
  · intro h
    have hh : Commute P Q := ((h.smul_left t).smul_right t).exp_left.exp_right
    rw [hh.eq]

theorem dyadic_strict (hH : H.IsHermitian) (hK : K.IsHermitian) (hm : 0 < m)
    (h : ¬ Commute H K) : slice H K (2*m) < slice H K m := by
  have hp := lt_of_le_of_ne (reversal_nonneg H K m)
    (fun he => h ((reversal_zero_iff hH hK hm).mp he.symm))
  rw [← sub_pos, dyadic_step]
  exact add_pos_of_pos_of_nonneg hp (remainder_nonneg hH hK m)

end
end RefinedBMVShift
#print axioms RefinedBMVShift.reversal_zero_iff
#print axioms RefinedBMVShift.dyadic_strict
