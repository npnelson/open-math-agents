import FourWords
import FourSum

/-! Sharp uniform constants in the three unequal cases with larger count four. -/
namespace SharpBMV.Four
open Matrix RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ}
open NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem balance {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    middle H K 3 ≤ omitted K (exp H) 2 2 := by
  let a := exp ((1/2:ℝ) • H)
  let B := (exp K)^2
  have ha : a.IsHermitian := (hH.smul (show IsSelfAdjoint (1/2:ℝ) from rfl)).exp
  have hb : B.IsHermitian := hK.exp.pow 2
  have h₂ : a^2 = exp H := by unfold a; rw [along]; norm_num
  have h₃ : a^3 = exp ((((3:ℕ):ℝ)/2) • H) := by unfold a; rw [along]; push_cast; ring_nf
  have hB : exp ((2:ℝ) • K) = B := by
    unfold B
    rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  let Z := a*B*a^2
  have he : (Z*Z).trace = ((a^3*B)^2).trace := by
    rw [← pow_two]
    unfold Z
    rw [trace_swap_pow (a*B),← Matrix.mul_assoc,← pow_succ]
  have hf : hsSquare Z = ((B*a^2)^2*a^2).trace.re := by
    unfold hsSquare Z
    rw [conjTranspose_mul,conjTranspose_mul,(ha.pow 2).eq,hb.eq,ha.eq]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (a^2)]
    simp only [pow_two,Matrix.mul_assoc]
  have h := Triple.real_square Z
  rw [he,hf,h₃,h₂] at h
  unfold middle omitted
  rw [hB]
  exact h

theorem three {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    testProduct H K 3 4 + commutatorGap H K 3 4 ≤ averageTrace 3 4 (exp H) (exp K) := by
  rw [exchange]
  exact (bridge hH hK 3).trans ((balance hH hK).trans (reversed hK hH))

theorem sharp_four_lt {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian)
    {n : ℕ} (hn : 0 < n) (hl : n < 4) :
    testProduct H K n 4 + sharpCoeff n 4 * commutatorGap H K n 4 ≤
      averageTrace n 4 (exp H) (exp K) := by
  by_cases he : n = 3
  · subst n
    rw [show sharpCoeff 3 4 = 1 by norm_num [sharpCoeff],one_mul]
    exact three hH hK
  exact small hH hK hn (by omega)

theorem optimal_four_lt {n : ℕ} (hn : 0 < n) (hl : n < 4) :
    IsGreatest {c : ℝ | Triple.Universal n 4 c} (sharpCoeff n 4) := by
  refine ⟨fun _ _ hH hK => sharp_four_lt hH hK hn hl, ?_⟩
  intro c hc
  exact upper hn (by decide : 2 ≤ 4) (fun H K => hc H K)

#check sharp_four_lt
#check optimal_four_lt
#print axioms sharp_four_lt
#print axioms optimal_four_lt
end
end SharpBMV.Four
