import EqualFinal
import EqualMargins

/-! A symmetric improvement with two additional commutator squares. -/
namespace SharpBMV.EqualFour
open Matrix RefinedBMVShift Finset Filter
open OMA.Physics.refined_bmv_general_lower_bound
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
variable {I : Type} [Fintype I] {d : ℕ}

open NormedSpace

/-- Squared commutator with the weight on both sides. -/
def extra (A B : CMatrix d) :=
  let U := exp ((1/2:ℝ) • B)
  hsSquare (U*((exp A)^2*exp B - exp B*(exp A)^2)*U)

private theorem extra_aux {U X Y : CMatrix d} (hu : U.IsHermitian)
    (hx : X.IsHermitian) (hy : Y.IsHermitian) (h : U*U = Y) :
    hsSquare (U*(X*Y-Y*X)*U) =
      2*((X*Y*X*Y^3).trace.re - ((X*Y^2)^2).trace.re) := by
  let Z := U*(X*Y)*U
  have hz : Zᴴ = U*(Y*X)*U := by
    unfold Z
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,hu.eq,hx.eq,hy.eq]
    simp only [Matrix.mul_assoc]
  have h₀ : hsSquare Zᴴ = hsSquare Z := by
    rw [hsSquare,hsSquare,conjTranspose_conjTranspose,trace_mul_comm]
  have h₁ : hsSquare Z = (X*Y*X*Y^3).trace.re := by
    rw [hsSquare,hz]
    unfold Z
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm U]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U U,h]
    rw [trace_mul_comm Y]
    simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc]
  have h₂ : (Z*Z).trace = ((X*Y^2)^2).trace := by
    rw [← pow_two]
    unfold Z
    rw [Four.sandwich,pow_two U,h,trace_swap_pow Y,pow_two Y,Matrix.mul_assoc]
  rw [Matrix.mul_sub,Matrix.sub_mul,show U*(Y*X)*U=Zᴴ from hz.symm]
  change hsSquare (Z-Zᴴ) = _
  rw [hs_sub,h₀,h₁,← conjTranspose_mul,trace_conjTranspose,h₂,Complex.star_def,Complex.conj_re]
  ring

private theorem middle_eq (A B : CMatrix d) :
    Four.middle A B 4 = (((exp A)^2*(exp B)^2)^2).trace.re := by
  have h₂ : exp ((2:ℝ) • A) = (exp A)^2 := by
    rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  norm_num [Four.middle,h₂]

theorem extra_eq {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    extra A B = 2*(mixed A B - Four.middle A B 4) := by
  let U := exp ((1/2:ℝ) • B)
  have hu : U.IsHermitian := (hb.smul (show IsSelfAdjoint (1/2:ℝ) from rfl)).exp
  have h : U*U = exp B := by
    unfold U
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,
      show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  rw [middle_eq]
  exact extra_aux hu (ha.exp.pow 2) hb.exp h

theorem refined_comparison {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    6*Four.middle A B 4 + testProduct A B 4 4 + 2*(extra A B + extra B A) ≤
      7*averageTrace 4 4 (exp A) (exp B) := by
  have he : Four.middle B A 4 = Four.middle A B 4 := by
    rw [middle_eq,middle_eq,trace_swap_pow]
  rw [extra_eq ha hb,extra_eq hb ha,he]
  linarith only [stronger ha hb]

theorem improved_four {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    testProduct A B 4 4 + 6/7 * commutatorGap A B 4 4 +
      2/7*(extra A B + extra B A) ≤ averageTrace 4 4 (exp A) (exp B) := by
  linarith only [refined_comparison ha hb, Four.bridge ha hb 4]

#check improved_four
#print axioms improved_four
end
end SharpBMV.EqualFour
