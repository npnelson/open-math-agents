import SegmentSigns
import OrthogonalHinge

/-! Conjugation of real diagonal matrices and transport of their diagonal moments. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable (U : Rotation d) (a b : Fin d → ℝ)

theorem synth_herm : (synth U a).IsHermitian := by
  have hh : star (fun i => (a i : ℂ)) = (fun i => (a i : ℂ)) := by ext i; simp
  simp [IsHermitian, synth, diagR, star_eq_conjTranspose, Matrix.mul_assoc, hh]

theorem synth_add : synth U (fun i => a i + b i) = synth U a + synth U b := by
  simp [synth, diagR, ← diagonal_add, ← Matrix.mul_add, ← Matrix.add_mul]

theorem synth_mul : synth U a * synth U b = synth U (fun i => a i * b i) := by
  have hu : star (U : CMatrix d) * (U : CMatrix d) = 1 := U.property.1
  unfold synth diagR
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (star _), ← Matrix.mul_assoc (star _), hu,
    Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (U : CMatrix d), diagonal_mul_diagonal]
  simp

theorem synth_const (r : ℝ) : synth U (fun _ => r) = r • (1 : CMatrix d) := by
  have he : diagR (fun _ : Fin d => r) = r • (1 : CMatrix d) := by
    ext i j
    by_cases e : i = j <;> simp [diagR, e]
  rw [synth, he, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    show (U : CMatrix d)*star (U : CMatrix d) = 1 from U.property.2]

def rotDiag (U : Rotation d) (a : Fin d → ℝ) (i : Fin d) := (synth U a i i).re

theorem rotDiag_sum (i : Fin d) :
    rotDiag U a i = ∑ j, Complex.normSq ((U : CMatrix d) i j) * a j := by
  simp only [rotDiag, synth_apply, component, proj, Complex.re_sum]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem rotDiag_one (i : Fin d) : (∑ j, Complex.normSq ((U : CMatrix d) i j)) = 1 := by
  simpa [rotDiag, synth_const] using (rotDiag_sum U (fun _ => 1) i).symm

theorem rotDiag_shift (t : ℝ) (i : Fin d) :
    rotDiag U (fun j => a j - t) i = rotDiag U a i - t := by
  simp only [rotDiag_sum, mul_sub, sum_sub_distrib, ← sum_mul, rotDiag_one, one_mul]

theorem rotDiag_dual :
    (∑ i, b i * ((synth (star U) a ^ 2) i i).re) =
      ∑ i, a i ^ 2 * rotDiag U b i := by
  rw [sq, synth_mul]
  change (∑ i, b i * rotDiag (star U) (fun j => a j*a j) i) = _
  simp only [rotDiag_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  change b j * (Complex.normSq (star (U : CMatrix d) j i) * (a i*a i)) = _
  simp only [star_eq_conjTranspose, conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
  ring

#print axioms rotDiag_dual
end
end RefinedBMVShift
