import TriplePolar

/-! Recover both three-letter statements from the same trace estimate. -/
namespace SharpBMV.Triple
open Matrix NormedSpace RefinedBMVShift
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ}

theorem mean_one (A B : CMatrix d) :
    averageTrace 1 3 A B = (A*B^3).trace.re := by
  have h := trace_blocks A B 1 2
  have ht : mass 3 1 = 3 := by
    have h₀ := recurrence (m:=3) (by decide) 0
    norm_num [show mass 3 0 = 1 by simp [mass,gaps_zero]] at h₀
    exact h₀
  have hx : (B*(A*(B*B))).trace = (A*(B*(B*B))).trace := by
    rw [trace_mul_comm B]; simp only [Matrix.mul_assoc]
  have hy : (B*(B*(A*B))).trace = (A*(B*(B*B))).trace := by
    rw [trace_mul_comm B]; simp only [Matrix.mul_assoc]; exact hx
  change (blocks A B (0+1) (2+1)).trace.re = mass 3 1 * averageTrace 1 3 A B at h
  rw [ht,step_blocks,step_blocks A B 0 1,step_blocks A B 0 0] at h
  simp only [zero_first,zero_last,Matrix.mul_zero,add_zero,Matrix.mul_add,trace_add,
    Complex.add_re,pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc,hy,hx] at h ⊢
  linarith

theorem mean_two (A B : CMatrix d) :
    2*averageTrace 2 3 A B = (A^2*B^3).trace.re + ((A*B)^2*B).trace.re := by
  have h := trace_blocks A B 2 2
  have h₀ := recurrence (m:=3) (by decide) 0
  have h₁ := recurrence (m:=3) (by decide) 1
  norm_num [show mass 3 0 = 1 by simp [mass,gaps_zero]] at h₀ h₁
  have ht : mass 3 2 = 6 := by linarith
  have hP : (B*(A*(A*(B*B)))).trace = (A*(A*(B*(B*B)))).trace := by
    rw [trace_mul_comm B]; simp only [Matrix.mul_assoc]
  have hP' : (B*(B*(A*(A*B)))).trace = (A*(A*(B*(B*B)))).trace := by
    rw [trace_mul_comm B]; simp only [Matrix.mul_assoc]; exact hP
  have hQ : (A*(B*(B*(A*B)))).trace = (A*(B*(A*(B*B)))).trace := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm (A*B*B)]
    simp only [Matrix.mul_assoc]
  have hQ' : (B*(A*(B*(A*B)))).trace = (A*(B*(A*(B*B)))).trace := by
    rw [trace_mul_comm B]; simp only [Matrix.mul_assoc]
  change (blocks A B 2 3).trace.re = mass 3 2 * averageTrace 2 3 A B at h
  rw [ht,step_blocks A B 1 2,step_blocks A B 0 2,step_blocks A B 1 1,
    step_blocks A B 1 0,step_blocks A B 0 1,step_blocks A B 0 0] at h
  simp only [zero_first,zero_last,Matrix.mul_zero,add_zero,Matrix.mul_add,trace_add,
    Complex.add_re,pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc,hP,hP',hQ,hQ'] at h ⊢
  linarith

theorem common {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian) (n : ℕ) :
    2*omitted H (exp K) ((n:ℝ)/2) 2 ≤
      (exp ((n:ℝ) • H)*(exp K)^3).trace.re + testProduct H K n 3 := by
  let c := (n:ℝ)/(2*3:ℝ)
  let a := exp (c • H)
  let b := exp ((-c) • H)
  have hp : a.IsHermitian := (hH.smul (show IsSelfAdjoint c from rfl)).exp
  have hq : b.IsHermitian := (hH.smul (show IsSelfAdjoint (-c) from rfl)).exp
  have hc : Commute ((-c) • H) (c • H) := (Commute.refl H).smul_left (-c) |>.smul_right c
  have ha : b*a=1 := by
    unfold b a
    rw [← Matrix.exp_add_of_commute _ _ hc,← add_smul,neg_add_cancel,zero_smul,exp_zero]
  have ha' : a*b=1 := by
    unfold b a
    rw [← Matrix.exp_add_of_commute _ _ hc.symm,← add_smul,add_neg_cancel,zero_smul,exp_zero]
  have hx : a^3=exp (((n:ℝ)/2) • H) := by
    unfold a
    rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    congr 2
    unfold c
    push_cast
    ring
  have hh : (a^3)^2=exp ((n:ℝ) • H) := by
    rw [hx,← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    congr 2
    push_cast
    ring
  have hr := residual hp hq ha ha' (exp_positive hK).posSemidef
  rw [hh,hx] at hr
  unfold testProduct omitted
  push_cast
  exact hr


/-- The best coefficient in every dimension jointly for a smaller count
of one or two and larger count three. -/
theorem sharp_three {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian)
    {n : ℕ} (hn : 0 < n) (hl : n < 3) :
    testProduct H K n 3 + sharpCoeff n 3 * commutatorGap H K n 3 ≤
      averageTrace n 3 (exp H) (exp K) := by
  have ht := common hH hK n
  have hs := omitted_bound (m:=3) (by decide) hH hK n
  norm_num [sharpCoeff] at hs ht ⊢
  interval_cases n
  · rw [mean_one]
    norm_num at ht hs ⊢
    linarith only [hs,ht]
  · have hh : exp ((2:ℝ) • H) = (exp H)^2 := by
      rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
      norm_num
    have hm := mean_two (exp H) (exp K)
    norm_num [omitted] at ht hs ⊢
    rw [hh] at ht
    linarith only [hs,ht,hm]

def Universal (n m : ℕ) (c : ℝ) :=
  ∀ {δ : ℕ} (H K : CMatrix δ), H.IsHermitian → K.IsHermitian →
    testProduct H K n m + c * commutatorGap H K n m ≤ averageTrace n m (exp H) (exp K)

theorem optimal_three {n : ℕ} (hn : 0 < n) (hl : n < 3) :
    IsGreatest {c : ℝ | Universal n 3 c} (sharpCoeff n 3) := by
  refine ⟨fun _ _ hH hK => sharp_three hH hK hn hl, ?_⟩
  intro c hc
  exact upper hn (by decide : 2 ≤ 3) (fun H K => hc H K)

#check sharp_three
#check optimal_three
#print axioms sharp_three
#print axioms optimal_three
end
end SharpBMV.Triple
