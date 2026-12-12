import Optimal

/-! Three-letter trace inequalities used in the unrestricted comparison. -/
namespace SharpBMV.Triple
open Matrix NormedSpace RefinedBMVShift
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ}

theorem real_square (X : CMatrix d) :
    ((X*X).trace.re) ≤ hsSquare X := by
  have h := hsSquare_nonneg (Xᴴ-X)
  rw [hs_sub,conjTranspose_conjTranspose] at h
  have hx : hsSquare Xᴴ = hsSquare X := by
    rw [hsSquare,hsSquare,conjTranspose_conjTranspose,trace_mul_comm]
  linarith

theorem reflect_six (Z : CMatrix d) :
    (Z^6).trace.re ≤ ((Zᴴ * Z)^3).trace.re := by
  rw [show Z^6=Z^3*Z^3 from pow_add _ 3 3]
  exact (real_square _).trans (Reflection.power_hs Z 3)

theorem cross {X Y : CMatrix d} (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    ((X*Y)^2).trace.re ≤ (X^2*Y^2).trace.re := by
  have h := real_square (X*Y)
  have he : hsSquare (X*Y) = (X^2*Y^2).trace.re := by
    rw [hsSquare,conjTranspose_mul,hx.eq,hy.eq,Matrix.mul_assoc,trace_mul_comm Y,
      pow_two,pow_two]
    simp only [Matrix.mul_assoc]
  rw [he,← pow_two] at h
  exact h

theorem young {U V : CMatrix d} (hu : U.PosSemidef) (hv : V.PosSemidef) :
    3 * (U * V^2).trace.re ≤ (U^3).trace.re + 2 * (V^3).trace.re := by
  have ha := (Complex.nonneg_iff.mp (hu.conjTranspose_mul_mul_same (U-V)).trace_nonneg).1
  have hb := (Complex.nonneg_iff.mp (hv.conjTranspose_mul_mul_same (U-V)).trace_nonneg).1
  have h₁ : (V*U*U).trace = (U*U*V).trace := by rw [← Matrix.trace_mul_cycle]
  have h₂ : (V*U*V).trace = (U*V*V).trace := by rw [← Matrix.trace_mul_cycle]
  have h₃ : (U*V*U).trace = (U*U*V).trace := by rw [Matrix.trace_mul_cycle]
  have h₄ : (V*V*U).trace = (U*V*V).trace := by rw [Matrix.trace_mul_cycle]
  simp only [conjTranspose_sub,hu.isHermitian.eq,hv.isHermitian.eq,Matrix.sub_mul,
    Matrix.mul_sub,trace_sub,Complex.sub_re,h₁,h₂,h₃,h₄] at ha hb
  simp only [pow_succ,pow_zero,Matrix.one_mul,← Matrix.mul_assoc]
  linarith

theorem mixed_bound {H N Z : CMatrix d} (hH : H.IsHermitian)
    (hN : Zᴴ*Z=N) (hs : (H^6).trace=(Z^6).trace) :
    ((H*N)^2).trace.re ≤ (N^3).trace.re := by
  have hn : N.PosSemidef := hN ▸ posSemidef_conjTranspose_mul_self Z
  have hp : (H^2).PosSemidef := by
    simpa only [hH.eq,pow_two] using posSemidef_conjTranspose_mul_self H
  have h := young hp hn
  rw [← pow_mul,show 2*3=6 from rfl,hs] at h
  have ht := reflect_six Z
  rw [hN] at ht
  exact (cross hH hn.isHermitian).trans (by linarith)

theorem square_nonneg {D M : CMatrix d} (hd : D.IsHermitian) (hm : M.PosSemidef) :
    0 ≤ ((D*M)^2).trace.re := by
  let S := CFC.sqrt M
  have hs : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hs2 : S*S = M := CFC.sqrt_mul_sqrt_self M hm.nonneg
  have h := hsSquare_nonneg (S*D*S)
  have ht : (S*D*S)ᴴ=S*D*S := by
    rw [conjTranspose_mul,conjTranspose_mul,hs.eq,hd.eq,Matrix.mul_assoc]
  rw [hsSquare,ht,← pow_two,Matrix.mul_assoc S D S,trace_swap_pow S,Matrix.mul_assoc,hs2] at h
  exact h

theorem polar_bound {K M B : CMatrix d} (hk : K.IsHermitian)
    (hm : M.PosSemidef) (hb : B.IsHermitian) :
    2*(K*M*B*M).trace.re ≤ (K^2*M^2).trace.re + ((M*B)^2).trace.re := by
  have h := square_nonneg (show (K-B).IsHermitian from hk.sub hb) hm
  have he : (B*M*(K*M)).trace = (K*M*B*M).trace := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc]
  rw [Matrix.sub_mul,pow_two,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub,he,
    ← pow_two,← pow_two,trace_swap_pow B,← Matrix.mul_assoc] at h
  simp only [Complex.sub_re] at h
  linarith only [h,cross hk hm.isHermitian]

#print axioms polar_bound
#print axioms mixed_bound
end
end SharpBMV.Triple
