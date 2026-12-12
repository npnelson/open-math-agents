import BoxDifferences
import RidgeMoments

/-! The only open hypothesis of these bounds is now an explicit family
of four-index finite differences of real word averages. It has no unknown
functional, spectral slope, or measure. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix MeasureTheory Set
open scoped ComplexOrder
noncomputable section
variable {d : ℕ}

/-- Use the actual diagonal entries of B, including in repeated first eigenspaces. -/
def CountableSigns (d : ℕ) : Prop :=
  ∀ (a : Fin d → ℝ) (B : CMatrix d), (∀ i, 0 < a i) → B.PosDef →
    ∃ l R : ℝ, 0 < l ∧ l < R ∧ (∀ i, a i ∈ Icc l R) ∧
      (∀ i, (B i i).re ∈ Icc l R) ∧ wordSigns (mixedMoment a B) l R

private theorem word_diag_positive {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) : (diagR v).PosDef :=
  posDef_diagonal_iff.mpr fun i => Complex.pos_iff.mpr ⟨hv i,rfl⟩

private theorem word_second_positive (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ)
    (hv : ∀ i, 0 < V i) : (secondMatrix U p x V).PosDef := by
  have hu : IsUnit (U : CMatrix d) := Unitary.isUnit_coe
  have hd : (diagR (roots p x)).PosDef := word_diag_positive (fun i => Real.exp_pos _)
  have hz : (synth U V).PosDef := by
    rw [synth, star_eq_conjTranspose]
    exact (word_diag_positive hv).mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.mpr hu)
  have hh := hz.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hd.isUnit)
  rwa [hd.1.eq] at hh

theorem lines_trace (a : Fin d → ℝ) (B : CMatrix d) (s : ℝ)
    (h : (s • diagR a + B).IsHermitian) :
    ∑ i, h.eigenvalues i = ∑ i, (s*a i+(B i i).re) := by
  have he := congrArg Complex.re h.trace_eq_sum_eigenvalues
  simpa only [Matrix.trace, Complex.re_sum, Matrix.diag_apply, Matrix.add_apply,
    Matrix.smul_apply, Complex.add_re, Complex.smul_re, smul_eq_mul, diagR,
    Matrix.diagonal_apply_eq, Complex.ofReal_re, RCLike.ofReal_eq_complex_ofReal] using he.symm

theorem algebraic_of_countable (h : CountableSigns d) : AlgebraicProjections d := by
  intro U p x V hv
  let a := fun i => Real.exp (x i)
  let B := secondMatrix U p x V
  obtain ⟨l,R,hl,hr,ha,hb,hs⟩ := h a B (fun i => Real.exp_pos _) (word_second_positive U p x V hv)
  refine ⟨l,R,(fun i => (B i i).re),hl,ha,hb,?_,?_⟩
  · intro s
    exact lines_trace a B s (local_hermitian U p x V s)
  · exact positive_of_signs hr ((wordSigns_iff _ _ _).mp hs)
      (fun s n => spectral_moments a B (local_hermitian U p x V) s n)

theorem smooth_of_countable (h : CountableSigns d) : SmoothProjections d :=
  algebraic_iff.mp (algebraic_of_countable h)

open NormedSpace in
theorem quantitative_of_countable (rep : CountableSigns d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) := by
  exact quantitative_of_smooth (smooth_of_countable rep) hn h hm F

theorem general_of_countable (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (geom : CountableSigns d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_smooth d n m hd hn hm H K hH hK (smooth_of_countable geom)

#check general_of_countable
#print axioms quantitative_of_countable
#print axioms general_of_countable
end
end RefinedBMVShift
