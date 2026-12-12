import SegmentHinge

/-! Matrix form of the mixed square. The cross term vanishes globally
because each pair of corresponding rows and columns is orthogonal. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix
noncomputable section
variable {d : ℕ}

private theorem row_inner_zero {H L : CMatrix d} (h : H * Lᴴ = 0) (i : Fin d) :
    (∑ j, innerR (H i j) (L i j)) = 0 := by
  have e := congrArg (fun M : CMatrix d => (M i i).re) h
  simp only [mul_apply, conjTranspose_apply, Complex.star_def, Complex.re_sum,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
    Matrix.zero_apply, Complex.zero_re] at e
  exact e

private theorem col_inner_zero {H L : CMatrix d} (h : Hᴴ * L = 0) (j : Fin d) :
    (∑ i, innerR (H i j) (L i j)) = 0 := by
  have e := congrArg (fun M : CMatrix d => (M j j).re) h
  simp only [mul_apply, conjTranspose_apply, Complex.star_def, Complex.re_sum,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add,
    Matrix.zero_apply, Complex.zero_re] at e
  exact e

theorem orthogonal_hinge (x : Fin d → ℝ) (H L : CMatrix d)
    (hr : H * Lᴴ = 0) (hc : Hᴴ * L = 0) :
    (∑ i, ∑ j, (x i+x j)/2 * Complex.normSq (H i j)) ≤
      ∑ i, ∑ j, segHinge (x i) (x j) * Complex.normSq ((H+L) i j) := by
  have h₁ : (∑ i, ∑ j, max (x i) 0 * innerR (H i j) (L i j)) = 0 := by
    simp_rw [← Finset.mul_sum, row_inner_zero hr, mul_zero, Finset.sum_const_zero]
  have h₂ : (∑ i, ∑ j, max (x j) 0 * innerR (H i j) (L i j)) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, col_inner_zero hc, mul_zero, Finset.sum_const_zero]
  have h : 0 ≤ ∑ i, ∑ j, segResidual (x i) (x j) (H i j) (L i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => segResidual_nonneg _ _ _ _
  simp only [segResidual, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, h₁, h₂, zero_add, sub_zero] at h
  simp only [Matrix.add_apply]
  exact sub_nonneg.mp h

theorem orthogonal_hinge_hermitian (x : Fin d → ℝ) {H L : CMatrix d}
    (hH : H.IsHermitian) (hL : L.IsHermitian) (hp : H*L = 0) :
    (∑ i, x i * ((H^2) i i).re) ≤
      ∑ i, ∑ j, segHinge (x i) (x j) * Complex.normSq ((H+L) i j) := by
  have hsq (i : Fin d) : ((H^2) i i).re = ∑ j, Complex.normSq (H i j) := by
    rw [sq, show H*H = H*Hᴴ by rw [hH.eq]]
    simp only [mul_apply, conjTranspose_apply, Complex.star_def, Complex.re_sum,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add, Complex.normSq_apply]
  have hs (i j : Fin d) : Complex.normSq (H j i) = Complex.normSq (H i j) := by
    rw [show H j i = star (H i j) from (congrArg (fun M : CMatrix d => M j i) hH.eq).symm]
    simp
  apply le_of_eq_of_le _ (orthogonal_hinge x H L (by rw [hL.eq, hp]) (by rw [hH.eq, hp]))
  have he : (∑ i, ∑ j, x j * Complex.normSq (H i j)) =
      ∑ i, ∑ j, x i * Complex.normSq (H i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs i j]
  simp_rw [hsq, Finset.mul_sum, show ∀ i j, (x i+x j)/2 * Complex.normSq (H i j) =
    (x i * Complex.normSq (H i j) + x j * Complex.normSq (H i j))/2 from fun _ _ => by ring]
  simp only [← Finset.sum_div, Finset.sum_add_distrib, he]
  ring

#print axioms orthogonal_hinge_hermitian
end
end RefinedBMVShift
