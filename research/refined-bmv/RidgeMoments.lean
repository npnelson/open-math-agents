import WordMoments
import BernsteinPositive

/-! Compute every ridge moment from words with at least two copies
of the second letter. No restriction on the diagonal multiplicities. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset
noncomputable section
variable {d : ℕ}

private theorem spectral_powers {A : CMatrix d} (h : A.IsHermitian) (n : ℕ) :
    (A^n).trace.re = ∑ i, h.eigenvalues i ^ n := by
  let U := h.eigenvectorUnitary
  let g := Unitary.conjStarAlgAut ℂ (CMatrix d) U
  have ht (B : CMatrix d) : (g B).trace = B.trace := by
    rw [show g B = (U : CMatrix d) * B * star (U : CMatrix d) from
      Unitary.conjStarAlgAut_apply _ _, Matrix.trace_mul_cycle,
      show star (U : CMatrix d) * (U : CMatrix d) = 1 from U.property.1, Matrix.one_mul]
  have he : A = g (diagR h.eigenvalues) := h.spectral_theorem
  conv_lhs => rw [he, ← map_pow, ht]
  simp [diagR, diagonal_pow, trace_diagonal, Complex.re_sum, ← Complex.ofReal_pow]

theorem ridge_loss (a : Fin d → ℝ) (B : CMatrix d) (s : ℝ) (n : ℕ) :
    ((s • diagR a + B)^n).trace.re - (∑ i, (s*a i+(B i i).re)^n) =
    ∑ j ∈ range (n+1), s^j*(n.choose j:ℝ)*wordLoss a B j (n-j) := by
  have he : ((s • diagR a + B)^n).trace.re = wordDual (diagR a) B (lineMon (s,n)) :=
    (wordDual_projects (diagR a) B s n).symm
  have ha (i : Fin d) : (s*a i+(B i i).re)^n =
      (∑ j ∈ range (n+1), s^j*(n.choose j:ℝ)*(a i^j*(B i i).re^(n-j))) := by
    rw [add_pow]
    exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
  rw [he, ridge_expansion, map_sum]
  simp_rw [ha]
  rw [Finset.sum_comm (s := univ), ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun j _ => by
    rw [map_smul, smul_eq_mul, wordDual_mon, wordLoss, mul_sub, Finset.mul_sum]

theorem normalized_loss (a : Fin d → ℝ) (B : CMatrix d) (s : ℝ) (n : ℕ) :
    ((s • diagR a + B)^(n+2)).trace.re - (∑ i, (s*a i+(B i i).re)^(n+2)) =
    ((n:ℝ)+2)*((n:ℝ)+1)*momentFunctional (mixedMoment a B) (lineMon (s,n)) := by
  rw [ridge_loss, ridge_expansion, map_sum, Finset.mul_sum, Finset.sum_range_succ,
    Finset.sum_range_succ, Nat.sub_self, loss_zero, mul_zero, add_zero,
    show n+2-(n+1)=1 by omega, loss_one, mul_zero, add_zero]
  apply sum_congr rfl
  intro j hj
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  have hc : (n.choose j:ℝ)*((n:ℝ)+1) = ((n+1).choose j:ℝ)*(((n-j:ℕ):ℝ)+1) := by
    exact_mod_cast (show n.choose j*(n+1) = (n+1).choose j*(n-j+1) by
      rw [Nat.choose_mul_succ_eq, show n+1-j=n-j+1 by omega])
  have hd : ((n+1).choose j:ℝ)*((n:ℝ)+2) = ((n+2).choose j:ℝ)*(((n-j:ℕ):ℝ)+2) := by
    exact_mod_cast (show (n+1).choose j*(n+2) = (n+2).choose j*(n-j+2) by
      rw [Nat.choose_mul_succ_eq (n+1), show n+1+1-j=n-j+2 by omega])
  rw [map_smul, smul_eq_mul, momentFunctional_mon, mixedMoment, show n+2-j=n-j+2 by omega]
  have he : ((n+2).choose j:ℝ)*(((n-j:ℕ):ℝ)+2)*(((n-j:ℕ):ℝ)+1) =
      (n.choose j:ℝ)*((n:ℝ)+1)*((n:ℝ)+2) := by rw [← hd, hc]; ring
  field_simp
  linear_combination s^j*wordLoss a B j (n-j+2)*he

theorem spectral_moments (a : Fin d → ℝ) (B : CMatrix d)
    (h : ∀ s : ℝ, (s • diagR a + B).IsHermitian) (s : ℝ) (n : ℕ) :
    momentFunctional (mixedMoment a B) (lineMon (s,n)) =
      traceMoment (fun t => (h t).eigenvalues) (fun t i => t*a i+(B i i).re) (s,n) := by
  have he := normalized_loss a B s n
  rw [spectral_powers (h s)] at he
  simp only [traceMoment]
  rw [eq_div_iff (by positivity), mul_comm]
  exact he.symm

#print axioms spectral_moments
end
end RefinedBMVShift
