import ProjectedQuadratic

/-! Eigenvalue monotonicity for a Hermitian pencil. For index k, impose
vanishing of the lower coordinates in one eigenbasis and the higher
coordinates in the other. The square map with a missing row has a kernel. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix
open scoped ComplexOrder
noncomputable section
variable {d : ℕ}

private theorem common_vector (U V : CMatrix d) {m : ℕ} (idx : Fin d → Fin m) (k : Fin d) :
    ∃ v : Fin d → ℂ, v ≠ 0 ∧
      (∀ i, idx k < idx i → (U *ᵥ v) i = 0) ∧
      (∀ i, idx i < idx k → (V *ᵥ v) i = 0) := by
  let M : CMatrix d := fun i j =>
    if idx k < idx i then U i j else if idx i < idx k then V i j else 0
  have hk (v : Fin d → ℂ) : (M.mulVecLin v) k = 0 := by
    change (M *ᵥ v) k = 0
    simp [mulVec, dotProduct, M]
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    intro he
    have hs := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp he)
    obtain ⟨v,hv⟩ := hs (fun _ => 1)
    have hh := hk v
    rw [hv] at hh
    exact one_ne_zero hh
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  replace hv := LinearMap.mem_ker.mp hv
  change M *ᵥ v = 0 at hv
  refine ⟨v,hn,?_,?_⟩
  · intro i hi
    simpa [mulVec, dotProduct, M, hi] using congrFun hv i
  · intro i hi
    simpa [mulVec, dotProduct, M, hi, not_lt.mpr hi.le] using congrFun hv i

private theorem eval_form (U : Rotation d) (e : Fin d → ℝ) (v : Fin d → ℂ) :
    (star v ⬝ᵥ (synth U e *ᵥ v)).re =
      ∑ i, e i * Complex.normSq (((U : CMatrix d)ᴴ *ᵥ v) i) := by
  let w := (U : CMatrix d)ᴴ *ᵥ v
  have he : star w = star v ᵥ* (U : CMatrix d) := by
    unfold w
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [synth, star_eq_conjTranspose, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← he]
  change (star w ⬝ᵥ (diagR e *ᵥ w)).re = ∑ i, e i * Complex.normSq (w i)
  rw [dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diagR, mulVec_diagonal, Pi.star_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private theorem mass_form (U : Rotation d) (v : Fin d → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, Complex.normSq (((U : CMatrix d)ᴴ *ᵥ v) i) := by
  have hi : synth U (fun _ => 1) = 1 := by
    unfold synth diagR
    simp only [Complex.ofReal_one, diagonal_one, Matrix.mul_one]
    exact U.property.2
  have h := eval_form U (fun _ => 1) v
  simpa only [hi, one_mulVec, one_mul] using h

theorem eigen_mono {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : (B-A).PosSemidef) (k : Fin d) : ha.eigenvalues k ≤ hb.eigenvalues k := by
  let U : Rotation d := ha.eigenvectorUnitary
  let V : Rotation d := hb.eigenvectorUnitary
  let idx : Fin d → Fin (Fintype.card (Fin d)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  obtain ⟨v,hv,hU,hV⟩ := common_vector (U : CMatrix d)ᴴ (V : CMatrix d)ᴴ idx k
  have hpos : 0 < (star v ⬝ᵥ v).re :=
    (Complex.pos_iff.mp (Matrix.dotProduct_star_self_pos_iff.mpr hv)).1
  have hA : A = synth U ha.eigenvalues := by
    have he := ha.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at he
    exact he
  have hB : B = synth V hb.eigenvalues := by
    have he := hb.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at he
    exact he
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ (star v ⬝ᵥ (A *ᵥ v)).re := by
      conv_rhs => rw [hA, eval_form]
      rw [mass_form U, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rcases le_or_gt (idx i) (idx k) with hi|hi
      · exact mul_le_mul_of_nonneg_right (ha.eigenvalues₀_antitone hi) (Complex.normSq_nonneg _)
      · simp only [hU i hi, map_zero, mul_zero, le_refl]
    _ ≤ (star v ⬝ᵥ (B *ᵥ v)).re := by
      have hh := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1
      rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at hh
      exact sub_nonneg.mp hh
    _ ≤ _ := by
      conv_lhs => rw [hB, eval_form]
      rw [mass_form V, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rcases le_or_gt (idx k) (idx i) with hi|hi
      · exact mul_le_mul_of_nonneg_right (hb.eigenvalues₀_antitone hi) (Complex.normSq_nonneg _)
      · simp only [hV i hi, map_zero, mul_zero, le_refl]

def localPencil (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) (s : ℝ) :=
  s • firstMatrix x + secondMatrix U p x V

theorem local_hermitian (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) (s : ℝ) :
    (localPencil U p x V s).IsHermitian := by
  have hr (y : Fin d → ℝ) : (diagR y).IsHermitian := by simp [IsHermitian, diagR]
  have ha : (firstMatrix x).IsHermitian := hr _
  exact (ha.smul (show IsSelfAdjoint s from rfl)).add (second_hermitian U p x V)

def orderedPencil (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) (s : ℝ) :=
  (local_hermitian U p x V s).eigenvalues

theorem pencil_order (U : Rotation d) (p : ℝ) (x V W : Fin d → ℝ) (hv : V ≤ W)
    (s : ℝ) (i : Fin d) : orderedPencil U p x V s i ≤ orderedPencil U p x W s i := by
  apply eigen_mono
  have hd : (diagR W - diagR V).PosSemidef := by
    unfold diagR
    rw [diagonal_sub]
    apply posSemidef_diagonal_iff.mpr
    intro j
    rw [← Complex.ofReal_sub]
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hv j),rfl⟩
  have hs := (hd.mul_mul_conjTranspose_same (U : CMatrix d)).mul_mul_conjTranspose_same
    (diagR (roots p x))
  have he : (diagR (roots p x))ᴴ = diagR (roots p x) := by simp [diagR]
  rw [he] at hs
  unfold localPencil secondMatrix synth
  rw [add_sub_add_left_eq_sub]
  simpa only [Matrix.mul_sub, Matrix.sub_mul, star_eq_conjTranspose] using hs

theorem slope_order (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) (i : Fin d) :
    Monotone (fun s => orderedPencil U p x V s i) := by
  intro s t h
  apply eigen_mono
  unfold localPencil
  rw [add_sub_add_right_eq_sub, ← sub_smul]
  have ha : (firstMatrix x).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro j
    exact Complex.nonneg_iff.mpr ⟨(Real.exp_pos _).le,rfl⟩
  exact ha.smul (sub_nonneg.mpr h)

#print axioms slope_order
#print axioms eigen_mono
#print axioms pencil_order
end
end RefinedBMVShift
