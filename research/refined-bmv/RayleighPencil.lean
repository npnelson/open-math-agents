import AffineSpectrum
import AlgebraicSigns

/-! The Rayleigh quotient gives separation in the open half-plane and
real spectrum on both exterior real rays, with no simplicity hypothesis. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
open OMA.Physics.refined_bmv_general_lower_bound Matrix
open scoped ComplexOrder
variable {d : ℕ} {r : ℂ → Fin d → ℂ} {E B D : CMatrix d} {l R : ℝ}

theorem quotientRoots.equation (hr : quotientRoots E B r) (hi : D * E = 1)
    (z : ℂ) (i : Fin d) :
    ∃ x : Fin d → ℂ, x ≠ 0 ∧ z*(star x ⬝ᵥ x) - (star x ⬝ᵥ B *ᵥ x) =
      r z i * (star x ⬝ᵥ D *ᵥ x) := by
  have h := (hr.root z i).eq_zero
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at h
  obtain ⟨x,hx,he⟩ := h
  refine ⟨x,hx,?_⟩
  have he' : Matrix.scalar (Fin d) (r z i) = r z i • (1 : CMatrix d) := by
    ext k j
    by_cases e : k = j <;> simp [e, Matrix.scalar_apply]
  rw [he', sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at he
  have hx' := congrArg (fun v => D *ᵥ v) he.symm
  rw [mulVec_smul, mulVec_mulVec, quotientMatrix, Matrix.mul_sub, Matrix.mul_smul,
    ← Matrix.mul_assoc D, hi, Matrix.one_mul, sub_mulVec, smul_mulVec, one_mulVec] at hx'
  have ht := congrArg (fun v => star x ⬝ᵥ v) hx'
  simpa only [dotProduct_sub, dotProduct_smul, smul_eq_mul] using ht

theorem quotientRoots.family (hr : quotientRoots E B r) (hi : D * E = 1)
    (hd : D.IsHermitian) (hb : B.IsHermitian)
    (hl : (B - l • (1 : CMatrix d)).PosSemidef)
    (hu : (R • (1 : CMatrix d) - B).PosSemidef) :
    SpectralFamily r l R := by
  have he (z : ℂ) (i : Fin d) : ∃ (a b c : ℝ), 0 < a ∧ l*a ≤ b ∧ b ≤ R*a ∧
      z.im * a = (r z i).im*c ∧ z.re * a - b = (r z i).re*c := by
    obtain ⟨x,hx,h⟩ := hr.equation hi z i
    obtain ⟨hp,h0⟩ := Complex.pos_iff.mp (Matrix.dotProduct_star_self_pos_iff.mpr hx)
    have hB : (star x ⬝ᵥ B *ᵥ x).im = 0 := hb.im_star_dotProduct_mulVec_self x
    have hD : (star x ⬝ᵥ D *ᵥ x).im = 0 := hd.im_star_dotProduct_mulVec_self x
    refine ⟨(star x ⬝ᵥ x).re,(star x ⬝ᵥ B *ᵥ x).re,(star x ⬝ᵥ D *ᵥ x).re,hp,?_,?_,?_,?_⟩
    · have h1 := (Complex.nonneg_iff.mp (hl.dotProduct_mulVec_nonneg x)).1
      simpa only [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
        Complex.sub_re,Complex.smul_re,smul_eq_mul,sub_nonneg] using h1
    · have h1 := (Complex.nonneg_iff.mp (hu.dotProduct_mulVec_nonneg x)).1
      simpa only [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
        Complex.sub_re,Complex.smul_re,smul_eq_mul,sub_nonneg] using h1
    · simpa [Complex.mul_im, ← h0, hB, hD] using congrArg Complex.im h
    · simpa [Complex.mul_re, ← h0, hD] using congrArg Complex.re h
  refine ⟨hr.vieta,hr.bounded,?_,?_⟩
  · intro z hz i hi'
    obtain ⟨a,b,c,ha,_,_,him,_⟩ := he z i
    rw [hi',zero_mul] at him
    exact (mul_pos hz ha).ne him.symm
  · intro z hz hx i
    obtain ⟨a,b,c,ha,hl',hu',him,hre⟩ := he z i
    by_contra hn
    rw [hz,zero_mul] at him
    rw [((mul_eq_zero.mp him.symm).resolve_left hn),mul_zero] at hre
    apply hx
    exact ⟨le_of_mul_le_mul_right (by linarith only [hl',hre]) ha,
      le_of_mul_le_mul_right (by linarith only [hu',hre]) ha⟩

#print axioms quotientRoots.family
end
end RefinedBMVShift
