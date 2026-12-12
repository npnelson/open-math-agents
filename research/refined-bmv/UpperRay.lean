import ScaledProduct
import AlgebraicCut

/-! Inside the open upper half-plane and far from the origin, the
imaginary part of an eigenvalue and the real part of its scaled value
have the same sign. This also covers arbitrarily tangential approaches. -/
namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}
open Bornology Finset
variable {r : ℂ → Fin d → ℂ}

open scoped ComplexOrder

theorem upper_ray (hb : B.PosDef) {D : CMatrix d} (hi : D * E = 1) (hd : D.IsHermitian)
    (hr : quotientRoots E B r) :
    ∀ᶠ z in cobounded ℂ, 0 < z.im → ∀ i, 0 < (r z i).im ↔ 0 < (scaled r i z).re := by
  obtain ⟨p,_,_,hl,hR,_,hy,_⟩ := gram_box (a := (fun _ => 1)) (fun _ => one_pos) hb
  let R := rightEnd p
  let U : Rotation d := hb.1.eigenvectorUnitary
  have hu : (R • (1 : CMatrix d) - B).PosSemidef := by
    have he : synth U hb.1.eigenvalues = B := by
      have hh := hb.1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hh
      exact hh.symm
    have ht := synth_psd U (fun _ => R) hb.1.eigenvalues (fun i => (hy i).2)
    rwa [he,synth_const] at ht
  have ht : Tendsto (fun z : ℂ => (z⁻¹).re * R) (cobounded ℂ) (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Complex.continuous_re.tendsto 0).comp tendsto_inv₀_cobounded).mul_const R
  filter_upwards [far_ne,ht.eventually (gt_mem_nhds one_pos)] with z hn hR'
  intro hz i
  obtain ⟨x,hx,h⟩ := hr.equation hi z i
  obtain ⟨hp,h0⟩ := Complex.pos_iff.mp (Matrix.dotProduct_star_self_pos_iff.mpr hx)
  have hB : (star x ⬝ᵥ B *ᵥ x).im = 0 := hb.1.im_star_dotProduct_mulVec_self x
  have hD : (star x ⬝ᵥ D *ᵥ x).im = 0 := hd.im_star_dotProduct_mulVec_self x
  have h1 := (Complex.nonneg_iff.mp (hu.dotProduct_mulVec_nonneg x)).1
  have h2 : (star x ⬝ᵥ B *ᵥ x).re ≤ R*(star x ⬝ᵥ x).re := by
    simpa only [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      Complex.sub_re,Complex.smul_re,smul_eq_mul,sub_nonneg] using h1
  have h3 := (Complex.nonneg_iff.mp (hb.posSemidef.dotProduct_mulVec_nonneg x)).1
  have him : 0 < (r z i).im*(star x ⬝ᵥ D *ᵥ x).re := by
    have hm := congrArg Complex.im h
    simp [Complex.mul_im, ← h0, hB, hD] at hm
    exact hm ▸ mul_pos hz hp
  have hre : 0 < (scaled r i z).re*(star x ⬝ᵥ D *ᵥ x).re := by
    have he := congrArg (fun y => (z⁻¹*y).re) h
    simp only [mul_sub,inv_mul_cancel_left₀ hn,← mul_assoc z⁻¹ (r z i),Complex.sub_re] at he
    change _ = (scaled r i z * _).re at he
    rw [Complex.mul_re (scaled r i z),hD,mul_zero,sub_zero,Complex.mul_re,hB,mul_zero,sub_zero] at he
    rw [← he,sub_pos]
    rcases le_total 0 (z⁻¹).re with hle|hle
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 hle) ?_
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left hp hR'
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hle h3) hp
  rcases mul_pos_iff.mp him with h|h <;> rcases mul_pos_iff.mp hre with e|e <;>
    constructor <;> intro <;> linarith

#print axioms upper_ray
end
end RefinedBMVShift
