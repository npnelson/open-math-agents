import SingularTrace

/-! Trace duality at the edges of a strip, using just doubly stochastic
coefficients and the exponential tangent inequality. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Real
open scoped ComplexConjugate
noncomputable section
variable {d : ℕ}

private theorem row_norm (U : Rotation d) (i : Fin d) :
    ∑ j, ‖(U : CMatrix d) i j‖^2 = 1 := by
  have hu : (U : CMatrix d) * (U : CMatrix d)ᴴ = 1 := U.property.2
  have h := congrArg (fun M : CMatrix d => (M i i).re) hu
  simpa only [mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq, one_apply_eq, Complex.one_re] using h

private theorem col_norm (U : Rotation d) (i : Fin d) :
    ∑ j, ‖(U : CMatrix d) j i‖^2 = 1 := by
  have h := row_norm (star U) i
  change (∑ j, ‖(U : CMatrix d)ᴴ i j‖^2) = 1 at h
  simpa only [conjTranspose_apply, Complex.star_def, Complex.norm_conj] using h

private theorem diagonal_norm (U : Rotation d) (i : Fin d) :
    ‖(U : CMatrix d) i i‖ ≤ 1 := by
  have h := Finset.single_le_sum
    (f := fun j => ‖(U : CMatrix d) i j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [row_norm] at h
  nlinarith [sq_nonneg (‖(U : CMatrix d) i i‖ - 1)]

def pairing (w : Fin d → ℂ) (A : CMatrix d) := ∑ i, w i * A i i

theorem left_edge (w : Fin d → ℂ) (A : CMatrix d) (h : A ∈ unitary (CMatrix d)) :
    ‖pairing w A‖ ≤ ∑ i, ‖w i‖ := by
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (diagonal_norm ⟨A,h⟩ i)

private def mix (U V : Rotation d) (i j : Fin d) :=
  (‖(U : CMatrix d) i j‖^2 + ‖(V : CMatrix d) j i‖^2)/2

private theorem mix_sum (U V : Rotation d) (a b : Fin d → ℝ) :
    (∑ i, ∑ j, (a i+b j)*mix U V i j) = (∑ i, a i) + ∑ j, b j := by
  have hr (i) : (∑ j, mix U V i j) = 1 := by
    unfold mix
    rw [← Finset.sum_div, Finset.sum_add_distrib, row_norm, col_norm]
    norm_num
  have hc (j) : (∑ i, mix U V i j) = 1 := by
    unfold mix
    rw [← Finset.sum_div, Finset.sum_add_distrib, col_norm, row_norm]
    norm_num
  simp only [add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => b j * mix U V i j)]
  simp only [← Finset.mul_sum, hc, hr, mul_one]

theorem edge_bound (w : Fin d → ℂ) (U V : Rotation d) (t a b : Fin d → ℝ)
    (h : ∀ i j, ‖w i‖ * exp (t j) ≤ a i+b j) :
    ‖pairing w ((U : CMatrix d)*scales t*(V : CMatrix d))‖ ≤ (∑ i, a i) + ∑ j, b j := by
  rw [← mix_sum U V]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [mul_apply, Finset.mul_sum]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro j _
  unfold scales diagR
  rw [mul_diagonal, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  have hh : 0 ≤ mix U V i j := by unfold mix; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i j) hh)
  have hs : ‖(U : CMatrix d) i j‖*‖(V : CMatrix d) j i‖ ≤ mix U V i j := by
    unfold mix
    linarith only [sq_nonneg (‖(U : CMatrix d) i j‖-‖(V : CMatrix d) j i‖)]
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ ‖w i‖ * exp (t j) by positivity)]

private theorem young_exp (q m a b : ℝ) (hq : 1 ≤ q) :
    exp ((2*m-m/q)*a) * exp b ≤
      (1-1/(2*q))*exp (2*m*a) + (1/(2*q))*exp (2*q*b) := by
  have hp : 0 < q := by linarith
  let c := (2*m-m/q)*a+b
  have he : (2*q-1)*(2*m*a-c)+(2*q*b-c) = 0 := by
    unfold c
    field_simp
    ring
  rw [← exp_add]
  apply le_of_mul_le_mul_left _ (show 0 < 2*q by positivity)
  rw [show 2*q * ((1-1/(2*q))*exp (2*m*a) + 1/(2*q)*exp (2*q*b)) =
      (2*q-1)*exp (2*m*a) + exp (2*q*b) by field_simp]
  change 2*q*exp c ≤ _
  linarith only [mul_le_mul_of_nonneg_left (tangent (2*m*a) c) (show 0 ≤ 2*q-1 by linarith),
    tangent (2*q*b) c, congrArg (fun u => exp c * u) he]

theorem right_edge (q m : ℝ) (hq : 1 ≤ q) (s t : Fin d → ℝ)
    (w : Fin d → ℂ) (hw : ∀ i, ‖w i‖ = exp ((2*m-m/q)*s i)) (U V : Rotation d) :
    ‖pairing w ((U : CMatrix d)*scales t*(V : CMatrix d))‖ ≤
      (1-1/(2*q))*mass m s + (1/(2*q))*mass q t := by
  unfold mass
  rw [Finset.mul_sum, Finset.mul_sum]
  apply edge_bound
  intro i j
  rw [hw]
  exact young_exp _ _ _ _ hq

#print axioms right_edge
end
end RefinedBMVShift
