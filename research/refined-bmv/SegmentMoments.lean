import PencilMoments
import Mathlib.Algebra.Ring.GeomSum

/-! The gap sum is a uniform integral along a segment, also at repeated
eigenvalues. The second letter here can be any Hermitian matrix. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Real Set
noncomputable section
variable {d : ℕ}

def linePt (a b t : ℝ) := a + t*(b-a)

theorem integral_gap (a b : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*(∫ t in (0:ℝ)..1, linePt a b t ^ n) =
      ∑ k ∈ Finset.range (n+1), b^k*a^(n-k) := by
  by_cases h : a = b
  · subst b
    have hh := geom_sum₂_self a (n+1)
    simpa [linePt] using hh.symm
  have hf (t : ℝ) : HasDerivAt (linePt a b) (b-a) t := by
    have ht := ((hasDerivAt_id' t).mul_const (b-a)).const_add a
    rw [one_mul] at ht
    exact ht
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt (fun x => linePt a b x ^ (n+1))
      ((((n:ℝ)+1)*(b-a))*linePt a b t ^ n) t := by
    refine ((hf t).pow (n+1)).congr_deriv ?_
    rw [Nat.add_sub_cancel, Nat.cast_succ]
    ring
  have hc : Continuous (linePt a b) := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hc.pow (n+1)).continuousOn hd
    ((continuous_const.mul (hc.pow n)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul, mul_right_comm, Pi.pow_apply, Pi.pow_apply,
    show linePt a b 1=b by simp [linePt], show linePt a b 0=a by simp [linePt]] at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm h))
  simpa only [Nat.add_sub_cancel] using he.trans (geom_sum₂_mul b a (n+1)).symm

def segEval (a : Fin d → ℝ) (B : CMatrix d) (f : ℝ → ℝ) :=
  ∑ i, ∑ j, Complex.normSq (B i j) * ∫ t in (0:ℝ)..1, f (linePt (a i) (a j) t)

private theorem entry_gap (a : Fin d → ℝ) (B : CMatrix d) (hb : B.IsHermitian)
    (n k : ℕ) :
    ((diagR a)^(n-k)*B*(diagR a)^k*B).trace.re =
    ∑ i, ∑ j, Complex.normSq (B i j) * (a j ^ k * a i ^ (n-k)) := by
  unfold diagR
  rw [trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply, mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs : B j i = star (B i j) := (hb.apply j i).symm
  rw [diagonal_pow, diagonal_pow, mul_diagonal, diagonal_mul, hs]
  simp only [Pi.pow_apply, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply]
  ring

theorem segment_moments {a : Fin d → ℝ} {B : CMatrix d} {W : Functional}
    (hb : B.IsHermitian) (hw : powerLines W (diagR a) B) (n : ℕ) :
    W (fun z => z.1^n*z.2^2) = segEval a B (fun x => x^n) := by
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
  rw [second_projection hw, trace_sum, Complex.re_sum, segEval]
  simp_rw [entry_gap a B hb n]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm, integral_gap, Finset.mul_sum]

theorem zero_moments {a : Fin d → ℝ} {B : CMatrix d} {W : Functional}
    (hw : powerLines W (diagR a) B) (n : ℕ) :
    W (fun z => z.1^n) = ∑ i, (a i)^n := by
  simpa [diagR, diagonal_pow, trace_diagonal, Complex.re_sum, ← Complex.ofReal_pow]
    using hw 1 0 n

#print axioms segment_moments
end
end RefinedBMVShift
