import PowerClosure
import Mathlib.Analysis.Matrix.Order

/-! The stronger gap in the original basis. The positive square root of the
m-th power gives the half power at odd as well as even counts. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace
open scoped ComplexOrder MatrixOrder
noncomputable section
variable {d : ℕ} {H K : CMatrix d}

def hsSquare (X : CMatrix d) : ℝ := (Xᴴ * X).trace.re

theorem hsSquare_nonneg (X : CMatrix d) : 0 ≤ hsSquare X :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).1

theorem hsSquare_zero (X : CMatrix d) : hsSquare X = 0 ↔ X = 0 := by
  constructor
  · intro h
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    exact Complex.ext h (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).2.symm
  · rintro rfl
    simp [hsSquare]

private theorem hs_invariant (V : Rotation d) (X : CMatrix d) :
    hsSquare ((Unitary.conjStarAlgAut ℂ (CMatrix d) V).symm X) = hsSquare X := by
  let g := (Unitary.conjStarAlgAut ℂ (CMatrix d) V).symm
  have hv : (V : CMatrix d) * star (V : CMatrix d) = 1 := V.property.2
  have hg (Y : CMatrix d) : g Y = star (V : CMatrix d) * Y * V := rfl
  change (star (g X) * g X).trace.re = (star X * X).trace.re
  rw [← map_star, ← map_mul, hg, trace_mul_cycle, hv, Matrix.one_mul]

theorem diagonal_hs (U : Rotation d) (a v : Fin d → ℝ) :
    hsSquare (diagR a * synth U v - synth U v * diagR a) =
      energy (U : CMatrix d) a v := by
  let M := diagR a * synth U v - synth U v * diagR a
  have he (i j) : M i j = ((a i-a j:ℝ):ℂ) * component (U : CMatrix d) v i j := by
    unfold M diagR
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, synth_apply, Complex.ofReal_sub]
    ring
  change (Mᴴ * M).trace.re = _
  unfold energy entryForm
  rw [trace, Complex.re_sum, Finset.sum_comm (f := fun i j =>
    (a i - a j)^2 * Complex.normSq (component (U : CMatrix d) v i j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [diag_apply, mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjTranspose_apply, he]
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
  ring

def centeredProduct (H K : CMatrix d) (r : ℝ) :=
  exp ((r/2) • H) * exp K * exp ((r/2) • H)

def commutatorGap (H K : CMatrix d) (n m : ℕ) : ℝ :=
  let r := (n:ℝ)/((m:ℝ)-1)
  let D := exp ((-r/2) • H)
  let Y := CFC.sqrt ((centeredProduct H K r)^m)
  hsSquare (D * Y - Y * D)

private theorem synth_sq (U : Rotation d) (y : Fin d → ℝ) (m : ℕ) :
    synth U (halfPowers m y) * synth U (halfPowers m y) =
      (synth U (fun i => Real.exp (y i)))^m := by
  have hh (k : ℕ) : (synth U (fun i => Real.exp (y i)))^k =
      synth U (fun i => Real.exp (k*y i)) := by
    induction k with
    | zero => simp [synth_const]
    | succ k ih =>
      rw [pow_succ, ih, synth_mul]
      simp [add_mul, Real.exp_add]
  rw [synth_mul, hh]
  simp [halfPowers, ← Real.exp_add]

theorem energy_in_original_basis (n m : ℕ) (F : Frame H K (offset n m)) :
    commutatorGap H K n m =
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) := by
  let g := (Unitary.conjStarAlgAut ℂ (CMatrix d) F.V).symm
  let r := (n:ℝ)/((m:ℝ)-1)
  let D := exp ((-r/2) • H)
  let E := exp ((r/2) • H)
  let Y := synth F.U (halfPowers m F.y)
  have hr : 1 + offset n m = r := by unfold r offset; ring
  have hd : g D = diagR (roots (offset n m) F.x) := by
    change star (F.V : CMatrix d) * exp ((-r/2) • H) * F.V = _
    rw [F.basis]
    unfold roots rootT
    rw [hr]
    congr 1
    funext i
    congr 1
    ring
  have hde : D * E = 1 := by
    unfold D E
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl H).smul_left _ |>.smul_right _),
      ← add_smul, show -r/2 + r/2 = 0 by ring, zero_smul, NormedSpace.exp_zero]
  have he := congrArg g hde
  rw [map_mul, map_one] at he
  have hp : g (exp K) = g D * synth F.U (fun i => Real.exp (F.y i)) * g D := by
    rw [hd]
    exact F.product
  have hc : g (centeredProduct H K r) = synth F.U (fun i => Real.exp (F.y i)) := by
    change g (E * exp K * E) = _
    rw [map_mul, map_mul, hp, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_eq_one_comm.mp he, Matrix.one_mul, Matrix.mul_assoc, he, Matrix.mul_one]
  have hy : Y.PosSemidef := by
    have hh := synth_psd F.U (halfPowers m F.y) (fun _ => 0)
      (fun i => (Real.exp_pos _).le)
    simpa only [synth_const,zero_smul,sub_zero] using hh
  have hroot : CFC.sqrt ((centeredProduct H K r)^m) = g.symm Y := by
    apply CFC.sqrt_unique
    · apply g.injective
      change g (g.symm Y * g.symm Y) = g ((centeredProduct H K r)^m)
      rw [map_mul, g.apply_symm_apply, map_pow, hc]
      exact synth_sq _ _ _
    · exact (hy.mul_mul_conjTranspose_same (F.V : CMatrix d)).nonneg
  change hsSquare (D * CFC.sqrt ((centeredProduct H K r)^m) -
    CFC.sqrt ((centeredProduct H K r)^m) * D) = _
  rw [hroot, ← hs_invariant F.V]
  change hsSquare (g (D * g.symm Y - g.symm Y * D)) = _
  rw [map_sub, map_mul, map_mul, g.apply_symm_apply, hd]
  exact diagonal_hs _ _ _

theorem quantitative_matrix {n m : ℕ} (hn : 0 < n) (hl : n ≤ m) (hm : 2 ≤ m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) :
    testProduct H K n m + gap n m * commutatorGap H K n m ≤
      averageTrace n m (exp H) (exp K) := by
  obtain ⟨F⟩ := frame_exists H K hH hK (offset n m)
  rw [energy_in_original_basis n m F]
  exact quantitative_of_powers (power_pinching d) hn hl hm hH hK F

#check quantitative_matrix
#print axioms quantitative_matrix
end
end RefinedBMVShift
