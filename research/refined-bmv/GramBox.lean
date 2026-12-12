import GramChart

/-! A single box computed from the parameters by polynomials. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

open scoped ComplexOrder

theorem gram_box {a : Fin d → ℝ} {B : CMatrix d} (ha : ∀ i, 0 < a i) (hb : B.PosDef) :
    ∃ p : Params d, firstDiag p = a ∧ secondGram p = B ∧
      0 < leftEnd p ∧ leftEnd p < rightEnd p ∧
      (∀ i, a i ∈ Icc (leftEnd p) (rightEnd p)) ∧
      (∀ i, hb.1.eigenvalues i ∈ Icc (leftEnd p) (rightEnd p)) ∧
      (∀ i, (B i i).re ∈ Icc (leftEnd p) (rightEnd p)) := by
  obtain ⟨p,hl,hp,hq,hla,hly⟩ := gram_chart ha hb
  let U : Rotation d := hb.1.eigenvectorUnitary
  let y := hb.1.eigenvalues
  have he : synth U y = B := by
    have hh := hb.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hh
    exact hh.symm
  have ht : B.trace.re = ∑ i, y i := by
    simpa only [Complex.re_sum, Complex.ofReal_re, RCLike.ofReal_eq_complex_ofReal] using
      congrArg Complex.re hb.1.trace_eq_sum_eigenvalues
  have hr : rightEnd p = 1 + leftEnd p + (∑ i, a i) + ∑ i, y i := by
    rw [rightEnd, hp, hq, ht]
  have hsa := fun i (_ : i ∈ (univ : Finset (Fin d))) => (ha i).le
  have hsy : ∀ i ∈ Finset.univ, 0 ≤ y i := fun i _ => (hb.eigenvalues_pos i).le
  have hpa := sum_nonneg hsa
  have hpy := sum_nonneg hsy
  have hY (i : Fin d) : y i ∈ Icc (leftEnd p) (rightEnd p) :=
    ⟨hly i,by linarith [single_le_sum hsy (mem_univ i)]⟩
  refine ⟨p,hp,hq,hl,by linarith,fun i => ⟨hla i,by linarith [single_le_sum hsa (mem_univ i)]⟩,
    hY,?_⟩
  intro i
  rw [← he]
  change rotDiag U y i ∈ _
  rw [rotDiag_sum]
  constructor
  · calc
      _ = ∑ j, Complex.normSq ((U : CMatrix d) i j) * leftEnd p := by
        rw [← sum_mul, rotDiag_one, one_mul]
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hY j).1 (Complex.normSq_nonneg _)
  · calc
      _ ≤ ∑ j, Complex.normSq ((U : CMatrix d) i j) * rightEnd p :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hY j).2 (Complex.normSq_nonneg _)
      _ = _ := by rw [← sum_mul, rotDiag_one, one_mul]

#print axioms gram_box
end
end RefinedBMVShift
