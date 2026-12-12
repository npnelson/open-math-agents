import RefinedBMV

/-! The remaining equality case, with one occurrence of each letter,
from a symmetric product at half scale. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace Finset
noncomputable section
variable {d : ℕ} {H K : CMatrix d}

open scoped ComplexOrder

private theorem cyclic_four (A B C D : CMatrix d) :
    (A * (B * (C * D))).trace = (B * (C * (D * A))).trace := by
  rw [trace_mul_comm A]
  simp only [Matrix.mul_assoc]

theorem pair_rigid {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : (A^2*B^2).trace.re ≤ ((A*B)^2).trace.re) : Commute A B := by
  let M := A*B-B*A
  have he : (Mᴴ*M).trace.re = 2*((A^2*B^2).trace.re - ((A*B)^2).trace.re) := by
    unfold M
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,ha.eq,hb.eq,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub]
    simp only [pow_two,Matrix.mul_assoc,Complex.sub_re,cyclic_four B A A B,
      cyclic_four B A B A,← cyclic_four A A B B]
    ring
  have hx := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self M).trace_nonneg
  have hz : (Mᴴ*M).trace = 0 := by
    apply Complex.ext
    · rw [Complex.zero_re,he]
      linarith [hx.1]
    · exact hx.2.symm
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp hz)

theorem one_rigid (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h : averageTrace 1 1 (exp H) (exp K) ≤ (exp (H+K)).trace.re) :
    Commute (exp ((1/2:ℝ) • H)) (exp ((1/2:ℝ) • K)) := by
  let A := (1/2:ℝ) • H
  let B := (1/2:ℝ) • K
  have ha : A.IsHermitian := hH.smul (by exact IsSelfAdjoint.all _)
  have hb : B.IsHermitian := hK.smul (by exact IsSelfAdjoint.all _)
  have half (X : CMatrix d) : (2:ℕ) • ((1/2:ℝ) • X) = X := by
    rw [two_smul,← add_smul]
    norm_num
  have mul (X : CMatrix d) : (exp ((1/2:ℝ) • X))^2 = exp X := by
    rw [pow_two,← Matrix.exp_add_of_commute _ _ (Commute.refl _),← two_smul ℕ,half]
  apply pair_rigid ha.exp hb.exp
  rw [single_pair] at h
  have hh := exponential_le_product ha hb 2 2 Nat.zero_lt_two
  rw [show (2:ℕ) • A = H from half _,show (2:ℕ) • B = K from half _] at hh
  have ht : testProduct A B 2 2 = ((exp A*exp B)^2).trace.re := by
    let E := exp ((1/2:ℝ) • A)
    have he : E*E = exp A := by rw [← pow_two]; exact mul A
    have hp : testProduct A B 2 2 = ((E * exp B * E)^2).trace.re := by
      norm_num [testProduct,E]
    have hc : ((E * exp B * E)^2).trace = (E*E*exp B*(E*E)*exp B).trace := by
      rw [pow_two,← Matrix.mul_assoc _ (E * exp B) E,trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    rw [hp,hc,he,pow_two,Matrix.mul_assoc (exp A * exp B)]
  exact (show ((exp A)^2*(exp B)^2).trace.re ≤ (exp (H+K)).trace.re by
    unfold A B; rw [mul,mul]; exact h).trans (hh.trans_eq ht)

#print axioms one_rigid
end
end RefinedBMVShift
