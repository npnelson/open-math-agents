import PencilOrder

/-! Every ordered pencil entry dominates a positive affine function of the
slope. A single index supplies nonemptiness even if the ambient dimension
has not been assumed positive in a separate hypothesis. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix
open scoped ComplexOrder
noncomputable section
variable {d : ℕ}

private theorem real_diag_positive {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) : (diagR v).PosDef :=
  posDef_diagonal_iff.mpr fun i => Complex.pos_iff.mpr ⟨hv i,rfl⟩

private theorem second_positive (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ)
    (hv : ∀ i, 0 < V i) : (secondMatrix U p x V).PosDef := by
  have hu : IsUnit (U : CMatrix d) := Unitary.isUnit_coe
  have hd : (diagR (roots p x)).PosDef := real_diag_positive (fun i => Real.exp_pos _)
  have hz : (synth U V).PosDef := by
    rw [synth, star_eq_conjTranspose]
    exact (real_diag_positive hv).mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.mpr hu)
  have hh := hz.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hd.isUnit)
  rwa [hd.1.eq] at hh

private theorem matrix_floor {A : CMatrix d} (ha : A.PosDef) (i : Fin d) :
    ∃ c : ℝ, 0 < c ∧ (A - c • (1 : CMatrix d)).PosSemidef := by
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ ha.1.eigenvalues
    ⟨i,Finset.mem_univ _⟩
  let c := ha.1.eigenvalues k
  let U : Rotation d := ha.1.eigenvectorUnitary
  have hd : (diagR ha.1.eigenvalues - c • (1 : CMatrix d)).PosSemidef := by
    have he : c • (1 : CMatrix d) = diagR (fun _ => c) := by
      ext i j
      by_cases h : i = j <;> simp [diagR, h, Complex.real_smul]
    rw [he, diagR, diagR, diagonal_sub]
    apply posSemidef_diagonal_iff.mpr
    intro j
    rw [← Complex.ofReal_sub]
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hk j (Finset.mem_univ _)),rfl⟩
  refine ⟨c,ha.eigenvalues_pos k,?_⟩
  have he : (U : CMatrix d) * diagR ha.1.eigenvalues * (U : CMatrix d)ᴴ = A := by
    have hh := ha.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hh
    exact hh.symm
  have hh := hd.mul_mul_conjTranspose_same (U : CMatrix d)
  rw [Matrix.mul_sub, Matrix.sub_mul, he, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    show (U : CMatrix d) * (U : CMatrix d)ᴴ = 1 from U.property.2] at hh
  exact hh

private theorem scalar_order {A : CMatrix d} (ha : A.IsHermitian) (c : ℝ)
    (h : (A - c • (1 : CMatrix d)).PosSemidef) (i : Fin d) : c ≤ ha.eigenvalues i := by
  have hh : (c • (1 : CMatrix d)).IsHermitian :=
    isHermitian_one.smul (show IsSelfAdjoint c from rfl)
  have he := hh.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hh.eigenvectorUnitary.property.1] at he
  have hz := congrArg (fun A : CMatrix d => (A i i).re) he
  have hci : c = hh.eigenvalues i := by
    simpa [Complex.real_smul, RCLike.ofReal_eq_complex_ofReal] using hz
  exact hci.le.trans (eigen_mono hh ha h i)

theorem pencil_floor (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) (hv : ∀ i, 0 < V i)
    (i : Fin d) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s : ℝ, 0 < s → s*a+b ≤ orderedPencil U p x V s i := by
  have hp : (firstMatrix x).PosDef := real_diag_positive (fun _ => Real.exp_pos _)
  obtain ⟨a,ha,h₁⟩ := matrix_floor hp i
  obtain ⟨b,hb,h₂⟩ := matrix_floor (second_positive U p x V hv) i
  refine ⟨a,b,ha,hb,fun s hs => ?_⟩
  apply scalar_order
  have hh := (h₁.smul hs.le).add h₂
  rw [smul_sub, smul_smul, sub_add_sub_comm, ← add_smul] at hh
  exact hh

#print axioms pencil_floor
end
end RefinedBMVShift
