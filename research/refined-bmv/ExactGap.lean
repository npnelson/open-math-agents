import SmallCounts

/-! Sharpness at two copies of both letters, without a planar assumption. -/

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace
noncomputable section
variable {d : ℕ}

private theorem rot (X Y Z W : CMatrix d) :
    (X * (Y * (Z * W))).trace = (Y * (Z * (W * X))).trace := by
  rw [trace_mul_comm X]
  simp only [Matrix.mul_assoc]

private theorem two_pairs (A B : CMatrix d) :
    averageTrace 2 2 A B =
      (4 * (A * (A * (B * B))).trace.re + 2 * (A * (B * (A * B))).trace.re) / 6 := by
  have h : (Finset.univ : Finset (Fin (2+2))).powersetCard 2 =
      {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} := by decide
  unfold averageTrace
  rw [h]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  simp (disch := decide) only [word, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, if_pos, if_neg, mul_one, rot B A B A, rot B B A A,
    rot B A A B, ← rot A A B B]
  norm_num [Nat.choose]
  ring

/-- The Gram trace here is exactly the squared Hilbert–Schmidt norm. -/
theorem exact_gap {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    averageTrace 2 2 A B = ((A*B)^2).trace.re +
      ((A*B-B*A)ᴴ * (A*B-B*A)).trace.re / 3 := by
  rw [two_pairs, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, ha.eq, hb.eq,
    sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub]
  simp only [pow_two, Matrix.mul_assoc, Complex.sub_re, rot B A B A,
    rot B A A B, ← rot A A B B]
  ring

theorem exact_gap_exp {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    averageTrace 2 2 (exp H) (exp K) = testProduct H K 2 2 +
      ((exp H*exp K-exp K*exp H)ᴴ * (exp H*exp K-exp K*exp H)).trace.re / 3 := by
  rw [exact_gap hH.exp hK.exp]
  congr 1
  let E := exp ((1/2:ℝ) • H)
  have he : E*E = exp H := by
    unfold E
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  have hp : testProduct H K 2 2 = ((E * exp K * E)^2).trace.re := by
    norm_num [testProduct, E]
  have ht : ((E * exp K * E)^2).trace = (E*E*exp K*(E*E)*exp K).trace := by
    rw [pow_two, ← Matrix.mul_assoc _ (E * exp K) E, trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [hp, ht, he, pow_two, Matrix.mul_assoc (exp H * exp K)]

#print axioms exact_gap_exp
end
end RefinedBMVShift
