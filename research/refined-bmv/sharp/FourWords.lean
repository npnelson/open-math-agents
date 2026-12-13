import FourBridge

/-! Evaluate the means with one and two copies of the first letter. -/
namespace SharpBMV.Four
open Matrix RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ}
open NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem one (A B : CMatrix d) :
    averageTrace 1 4 A B = (A*B^4).trace.re := by
  have h := trace_blocks A B 1 3
  have h₀ := recurrence (m:=4) (by decide) 0
  norm_num [show mass 4 0 = 1 by simp [mass,gaps_zero]] at h₀
  have rBABBB : (B*(A*(B*(B*(B))))).trace = (A*(B*(B*(B*(B))))).trace := by
    rw [trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  have rBBABB : (B*(B*(A*(B*(B))))).trace = (A*(B*(B*(B*(B))))).trace := by
    rw [trace_mul_comm B]
    simp only [Matrix.mul_assoc]
    exact rBABBB
  have rBBBAB : (B*(B*(B*(A*(B))))).trace = (A*(B*(B*(B*(B))))).trace := by
    rw [trace_mul_comm B]
    simp only [Matrix.mul_assoc]
    exact rBBABB
  change (blocks A B 1 4).trace.re = mass 4 1 * averageTrace 1 4 A B at h
  rw [step_blocks A B 0 3,step_blocks A B 0 2,step_blocks A B 0 1,step_blocks A B 0 0] at h
  simp only [zero_first,zero_last,Matrix.mul_zero,add_zero,Matrix.mul_add,trace_add,
    Complex.add_re,pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc,rBABBB,rBBABB,rBBBAB] at h ⊢
  rw [h₀] at h
  linarith

private theorem two_aux {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : 0 ≤ (((A*B-B*A)ᴴ*B*(A*B-B*A))*B).trace.re) :
    2*(A^2*B^4).trace.re + 3*((A*B^2)^2).trace.re ≤ 5*averageTrace 2 4 A B := by
  have hm := trace_blocks A B 2 3
  have h₀ := recurrence (m:=4) (by decide) 0
  have h₁ := recurrence (m:=4) (by decide) 1
  norm_num [show mass 4 0 = 1 by simp [mass,gaps_zero]] at h₀ h₁
  have hh : mass 4 2 = 10 := by linarith
  have rBAABBB : (B*(A*(A*(B*(B*(B)))))).trace = (A*(A*(B*(B*(B*(B)))))).trace := by
    rw [trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  have rBBAABB : (B*(B*(A*(A*(B*(B)))))).trace = (A*(A*(B*(B*(B*(B)))))).trace := by
    rw [trace_mul_comm B]
    simp only [Matrix.mul_assoc]
    exact rBAABBB
  have rBBBAAB : (B*(B*(B*(A*(A*(B)))))).trace = (A*(A*(B*(B*(B*(B)))))).trace := by
    rw [trace_mul_comm B]
    simp only [Matrix.mul_assoc]
    exact rBBAABB
  have rBABBAB : (B*(A*(B*(B*(A*(B)))))).trace = (A*(B*(B*(A*(B*(B)))))).trace := by
    rw [trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  have rBABABB : (B*(A*(B*(A*(B*(B)))))).trace = (A*(B*(A*(B*(B*(B)))))).trace := by
    rw [trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  have rBBABAB : (B*(B*(A*(B*(A*(B)))))).trace = (A*(B*(A*(B*(B*(B)))))).trace := by
    rw [trace_mul_comm B]
    simp only [Matrix.mul_assoc]
    exact rBABABB
  have rBBBABA : (B*(B*(B*(A*(B*(A)))))).trace = (A*(B*(A*(B*(B*(B)))))).trace := by
    rw [trace_mul_comm B]
    simp only [Matrix.mul_assoc]
    exact rBBABAB
  have rABBBAB : (A*(B*(B*(B*(A*(B)))))).trace = (A*(B*(A*(B*(B*(B)))))).trace := by
    rw [trace_mul_comm A]
    simp only [Matrix.mul_assoc]
    exact rBBBABA
  change (blocks A B 2 4).trace.re = mass 4 2 * averageTrace 2 4 A B at hm
  rw [hh,step_blocks A B 1 3, step_blocks A B 1 2,step_blocks A B 1 1,step_blocks A B 1 0,
    step_blocks A B 0 3,step_blocks A B 0 2,step_blocks A B 0 1,step_blocks A B 0 0] at hm
  simp only [zero_first,zero_last,Matrix.mul_zero,add_zero,Matrix.mul_add,trace_add,
    Complex.add_re,pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc,conjTranspose_sub,
    conjTranspose_mul,ha.eq,hb.eq,Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re,
    rBAABBB,rBBAABB,rBBBAAB,rBABBAB,rBABABB,rBBABAB,rABBBAB] at hm h ⊢
  linarith only [hm,h]

theorem two {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    2*((exp H)^2*(exp K)^4).trace.re + 3*((exp H*(exp K)^2)^2).trace.re ≤
      5*averageTrace 2 4 (exp H) (exp K) := by
  let S := exp ((1/2:ℝ) • K)
  have hs : Sᴴ = S := (hK.smul (show IsSelfAdjoint (1/2:ℝ) from rfl)).exp
  have he : S*S = exp K := by
    unfold S
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,
      show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  apply two_aux hH.exp hK.exp
  let Z := exp H*exp K-exp K*exp H
  have h := (Complex.nonneg_iff.mp (((exp_positive hK).posSemidef.conjTranspose_mul_mul_same Z
    ).conjTranspose_mul_mul_same S).trace_nonneg).1
  rw [hs,← Matrix.trace_mul_cycle,Matrix.mul_assoc _ S S,he] at h
  exact h

theorem small {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian)
    {n : ℕ} (hn : 0 < n) (hl : n < 3) :
    testProduct H K n 4 + sharpCoeff n 4 * commutatorGap H K n 4 ≤
      averageTrace n 4 (exp H) (exp K) := by
  have hi := blend hH hK n
  have hb := bridge hH hK n
  interval_cases n
  · rw [one]
    norm_num [sharpCoeff] at hi hb ⊢
    linarith only [hi,hb]
  · have ht := two hH hK
    have hh : exp ((2:ℝ) • H) = (exp H)^2 := by
      rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
      norm_num
    norm_num [sharpCoeff,middle,hh] at hi hb ⊢
    linarith only [hi,hb,ht]

#print axioms small
end
end SharpBMV.Four
