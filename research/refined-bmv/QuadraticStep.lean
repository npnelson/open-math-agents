import SpectralFrame
import SegmentKernel
import WordProjection

/-! Recover Q from three scalar tests, including (2) for a^r b². -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Real Matrix
noncomputable section
variable {d : ℕ}

def factor (p a : ℝ) := exp ((1+p)*log a)
def threshold (p : ℝ) : Tests := fun z => factor p z.1 * z.2
def squareTest (p u : ℝ) : Tests := fun z => (threshold p z-u)^2 / factor p z.1

def secondEntry (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) (i j : Fin d) :=
  ((roots p x i * roots p x j : ℝ) : ℂ) * component (U : CMatrix d) V i j

structure QuadraticRule (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) (W : Functional) : Prop where
  zero : W (fun z => 1/factor p z.1) = ∑ i, roots p x i ^ 2
  first : W (fun z => z.2) = ∑ i, (secondEntry U p x V i i).re
  second : W (fun z => factor p z.1 * z.2^2) =
    ∑ i, ∑ j, Complex.normSq (secondEntry U p x V i j) *
      ∫ t in (0:ℝ)..1, (exp (x i)+t*(exp (x j)-exp (x i)))^(1+p)

private theorem translate (U : Rotation d) (V : Fin d → ℝ) (i j : Fin d) (u : ℝ) :
    component (U : CMatrix d) (fun k => V k-u) i j =
      component (U : CMatrix d) V i j - if i = j then (u:ℂ) else 0 := by
  have he : (∑ k, proj (U : CMatrix d) i j k) = if i = j then 1 else 0 := by
    have hu : (U : CMatrix d) * (U : CMatrix d)ᴴ = 1 := U.property.2
    simpa only [mul_apply, proj, conjTranspose_apply, Complex.star_def, one_apply] using
      congrArg (fun A : CMatrix d => A i j) hu
  unfold component
  simp only [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, he,
    ite_mul, one_mul, zero_mul]

theorem quadratic_test (U : Rotation d) (p : ℝ) (hp : -1 < p) (x V : Fin d → ℝ)
    (W : Functional) (h : QuadraticRule U p x V W) (u : ℝ) :
    W (squareTest p u) = entryForm (U : CMatrix d) (L p x) (fun i => V i-u) := by
  have he : squareTest p u = (fun z : ℝ × ℝ => factor p z.1 * z.2^2) -
      (2*u) • (fun z : ℝ × ℝ => z.2) + (u^2) • (fun z : ℝ × ℝ => 1/factor p z.1) := by
    funext z
    have hf : 0 < factor p z.1 := exp_pos _
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, squareTest, threshold]
    field_simp
    ring
  have h₂ : W (fun z => factor p z.1 * z.2^2) = entryForm (U : CMatrix d) (L p x) V := by
    rw [h.second]
    unfold entryForm
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [segment_kernel p hp]
    unfold secondEntry
    rw [map_mul, Complex.normSq_ofReal]
    ring
  rw [he, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    h₂, h.first, h.zero]
  unfold entryForm
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let z := component (U : CMatrix d) V
  have hv (j) : L p x i j * Complex.normSq
      (component (U : CMatrix d) (fun i => V i-u) i j) =
      L p x i j * Complex.normSq (z i j) +
      if i = j then u^2*roots p x i^2-2*u*(secondEntry U p x V i i).re else 0 := by
    rw [translate]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl, L_diag _ hp]
      simp only [z, secondEntry, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re]
      ring
    · rw [if_neg hij, if_neg hij, sub_zero, add_zero]
  simp_rw [hv, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  unfold z
  ring

#print axioms quadratic_test
end
end RefinedBMVShift
