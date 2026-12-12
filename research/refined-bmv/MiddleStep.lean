import TraceStep

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace
noncomputable section
variable {d : ℕ}

private theorem diag_path (v : Fin d → ℝ) :
    SpectralPath (fun t => diagR (fun i => Real.exp (t * v i))) := by
  refine ⟨1, v, fun t => ?_⟩
  simp [synth]

private theorem trace_square (X Z : CMatrix d) :
    ((X * Z * X)^2).trace = ((X * X * Z)^2).trace := by
  rw [pow_two, pow_two, ← Matrix.mul_assoc _ (X * Z) X, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

private theorem change_basis (V : Rotation d) (A B : CMatrix d) (m : ℕ) :
    ((A * B * A)^m).trace =
    (((star (V : CMatrix d) * A * (V : CMatrix d)) *
      (star (V : CMatrix d) * B * (V : CMatrix d)) *
      (star (V : CMatrix d) * A * (V : CMatrix d)))^m).trace := by
  let g := Unitary.conjStarAlgAut ℂ (CMatrix d) (star V)
  have he (M : CMatrix d) : g M = star (V : CMatrix d) * M * (V : CMatrix d) :=
    Unitary.conjStarAlgAut_star_apply _ _
  rw [← he, ← he, ← map_mul, ← map_mul, ← map_pow, he, Matrix.trace_mul_cycle,
    show (V : CMatrix d) * star (V : CMatrix d) = 1 from V.property.2, Matrix.one_mul]

def offset (n m : ℕ) : ℝ := (n:ℝ)/((m:ℝ)-1)-1

private theorem scale_diag (n m : ℕ) (hm : 2 ≤ m) (x : Fin d → ℝ) :
    let p := offset n m
    diagR (fun i => Real.exp (((n:ℝ)/(2*m:ℝ))*x i)) * diagR (roots p x) =
      diagR (fun i => Real.exp ((2/(m:ℝ)) * (-(1+p)*x i/4))) := by
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ : (0:ℝ) < m := by linarith
  have h₂ : (0:ℝ) < (m:ℝ)-1 := by linarith
  dsimp only [diagR, roots, rootT, offset]
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  field_simp
  ring

private theorem sandwich (A T Z : CMatrix d) (h : A*T = T*A) :
    A * (T * Z * T) * A = (A*T) * Z * (A*T) := by
  calc
    _ = (A*T) * Z * (T*A) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]

set_option maxHeartbeats 650000 in
theorem product_le_middle (alt : ALT d) {H K : CMatrix d} (n m : ℕ) (hm : 2 ≤ m)
    (F : Frame H K (offset n m)) :
    testProduct H K n m ≤ middle (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) := by
  let p := offset n m
  let x := fun i => -(1+p)*F.x i/4
  let y := fun i => (m:ℝ)*F.y i/2
  let X := fun t : ℝ => diagR (fun i => Real.exp (t*x i))
  let Y := fun t : ℝ => synth F.U (fun i => Real.exp (t*y i))
  let z := 2/(m:ℝ)
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  have hz : (m:ℝ)*z = (↑(2:ℕ) : ℝ) := by unfold z; push_cast; field_simp
  have h := alt X Y (diag_path x) ⟨F.U,y,fun _ => rfl⟩ m 2 z (by decide) hm hz
  have hy : Y z = synth F.U (fun i => Real.exp (F.y i)) := by
    unfold Y z y
    congr 1
    funext i
    congr 1
    field_simp
  have hx : X 1 * X 1 = diagR (roots p F.x) := by
    unfold X x diagR
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    unfold roots rootT
    congr 2
    ring
  have h₁ : Y 1 = synth F.U (halfPowers m F.y) := by
    simp only [Y, one_mul]
    rfl
  rw [trace_square, hx, h₁, hy] at h
  let E := exp (((n:ℝ)/(2*m:ℝ)) • H)
  change ((E * exp K * E)^m).trace.re ≤ _
  rw [change_basis F.V E (exp K) m]
  unfold E
  rw [F.basis, F.product, middle_trace F.U]
  have hc (a b : Fin d → ℝ) : diagR a * diagR b = diagR b * diagR a := by
    unfold diagR
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  rw [sandwich _ _ _ (hc _ _), scale_diag n m hm]
  exact h

#print axioms product_le_middle
end
end RefinedBMVShift
