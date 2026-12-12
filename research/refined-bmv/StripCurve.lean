import StripAnalytic

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix
noncomputable section
variable {d : ℕ}

def curve (U : Rotation d) (x : Fin d → ℝ) (z : ℂ) : CMatrix d :=
  (U : CMatrix d) * diagonal (fun i => lineExp 0 (x i) z) * star (U : CMatrix d)

theorem good_curve (U : Rotation d) (x : Fin d → ℝ) : GoodMatrix (curve U x) := by
  have hd : GoodMatrix (fun z => diagonal fun i => lineExp 0 (x i) z) := by
    intro i j
    by_cases h : i = j
    · subst j
      simp only [diagonal_apply_eq]
      exact good_exp _ _
    · simp only [diagonal_apply_ne _ h]
      exact good_const _
  exact ((good_matrix_const (U : CMatrix d)).mul hd).mul (good_matrix_const _)

theorem curve_real (U : Rotation d) (x : Fin d → ℝ) (r : ℝ) :
    curve U x (r : ℂ) = synth U (fun i => Real.exp (r*x i)) := by
  simp only [curve, synth, diagR, lineExp, Complex.ofReal_zero, zero_add,
    Complex.ofReal_exp, Complex.ofReal_mul]

theorem curve_add (U : Rotation d) (x : Fin d → ℝ) (z w : ℂ) :
    curve U x (z+w) = curve U x z * curve U x w := by
  let g := Unitary.conjStarAlgAut ℂ (CMatrix d) U
  have he (u : ℂ) : curve U x u = g (diagonal fun i => lineExp 0 (x i) u) := rfl
  rw [he, he, he, ← map_mul, diagonal_mul_diagonal]
  simp only [lineExp, Complex.ofReal_zero, zero_add, add_mul, Complex.exp_add]

theorem curve_zero (U : Rotation d) (x : Fin d → ℝ) : curve U x 0 = 1 := by
  simp only [curve, lineExp, zero_mul, Complex.ofReal_zero, zero_add, Complex.exp_zero,
    diagonal_one, Matrix.mul_one]
  exact U.property.2

theorem curve_unit (U : Rotation d) (x : Fin d → ℝ) (z : ℂ) : IsUnit (curve U x z) := by
  exact ⟨⟨curve U x z, curve U x (-z),
    by rw [← curve_add, add_neg_cancel, curve_zero],
    by rw [← curve_add, neg_add_cancel, curve_zero]⟩,rfl⟩

theorem curve_imag (U : Rotation d) (x : Fin d → ℝ) (z : ℂ) (hz : z.re = 0) :
    curve U x z ∈ unitary (CMatrix d) := by
  apply (curve_unit U x z).mem_unitary_of_star_mul_self
  let g := Unitary.conjStarAlgAut ℂ (CMatrix d) U
  let v := fun i => lineExp 0 (x i) z
  have he : curve U x z = g (diagonal v) := rfl
  have hv (i) : star (v i) * v i = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp [v, line_norm, hz]
  have hd : star (diagonal v) = diagonal (fun i => star (v i)) := by
    ext i j
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  rw [he, ← map_star, ← map_mul, hd, diagonal_mul_diagonal]
  simp only [hv, diagonal_one, map_one]

theorem curve_self (U : Rotation d) (x : Fin d → ℝ) (r : ℝ) :
    star (curve U x (r:ℂ)) = curve U x (r:ℂ) := by
  rw [curve_real]
  change star ((U : CMatrix d) * scales (fun i => r*x i) * star (U : CMatrix d)) = _
  rw [star_mul, star_mul, star_star, scales_star, ← Matrix.mul_assoc]
  rfl

def lineProduct (U V : Rotation d) (x y : Fin d → ℝ) (z : ℂ) :=
  curve V (fun i => y i/2) z * curve U x z

theorem line_trace (U V : Rotation d) (x y : Fin d → ℝ) (r : ℝ) (n : ℕ) :
    let X := synth U (fun i => Real.exp (r*x i))
    let Y := synth V (fun i => Real.exp (r*y i))
    let A := lineProduct U V x y (r:ℂ)
    ((X * Y * X)^n).trace.re = ((star A * A)^n).trace.re := by
  let b := fun i => y i / 2
  have he : curve V b (r:ℂ) * curve V b (r:ℂ) = synth V (fun i => Real.exp (r*y i)) := by
    rw [← curve_add, ← Complex.ofReal_add, curve_real]
    congr 1
    funext i
    congr 1
    unfold b
    ring
  dsimp only [lineProduct]
  rw [star_mul, curve_self, curve_self, Matrix.mul_assoc (curve U _ _),
      ← Matrix.mul_assoc (curve V _ _), he, curve_real, Matrix.mul_assoc]

#print axioms line_trace
#print axioms curve_imag
end
end RefinedBMVShift
