import FourStrip

/-! At four copies the balanced two-block trace dominates the full energy. -/
namespace SharpBMV.Four
open Matrix RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ}
open NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def middle (H K : CMatrix d) (n : ℕ) :=
  ((exp (((n:ℝ)/2) • H)*(exp K)^2)^2).trace.re

theorem along (H : CMatrix d) (x : ℝ) (k : ℕ) :
    (exp (x • H))^k = exp (((k:ℝ)*x) • H) := by
  rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]

theorem sandwich (A B : CMatrix d) (k : ℕ) :
    ((A*B*A)^k).trace = ((A^2*B)^k).trace := by
  rw [trace_swap_pow (A*B), ← Matrix.mul_assoc,pow_two]

theorem blend {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian) (n : ℕ) :
    3 * middle H K n ≤ testProduct H K n 4 + 2 * (exp ((n:ℝ) • H)*(exp K)^4).trace.re := by
  obtain ⟨U,x,hx⟩ := hermitian_path (hH.smul (show IsSelfAdjoint ((n:ℝ)/2) from rfl))
  obtain ⟨V,y,hy⟩ := hermitian_path (hK.smul (show IsSelfAdjoint (4:ℝ) from rfl))
  have h := interpolation U V x y
  dsimp only at h
  rw [← line_trace,← line_trace,← line_trace,← hx,← hy,← hx,← hy,← hx,← hy,
    sandwich _ _ 2,sandwich _ _ 1,pow_one] at h
  simp only [smul_smul,along] at h
  have hB (m : ℕ) : (exp K)^m = exp ((m:ℝ) • K) := by
    rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
  unfold middle testProduct
  rw [hB,hB]
  norm_num at h ⊢
  ring_nf at h ⊢
  exact h

private theorem algebra {a B : CMatrix d} (ha : a.IsHermitian) (hb : B.IsHermitian) :
    let V := B*a^4*B
    ((a^4*B)^3*B).trace.re + hsSquare (V*a^2-a^2*V)/2 ≤ ((a^6*B^2)^2).trace.re := by
  let V := B*a^4*B
  let Z := a^3*B^2*a^3
  let N := a*V*a
  have hv : V.IsHermitian := by
    unfold V IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,hb.eq,(ha.pow 4).eq,Matrix.mul_assoc]
  have hz : Z.IsHermitian := by
    unfold Z IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,(hb.pow 2).eq,(ha.pow 3).eq,Matrix.mul_assoc]
  have hn : N.IsHermitian := by
    unfold N IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,hv.eq,ha.eq]
    simp only [Matrix.mul_assoc]
  have ht : hsSquare Z = ((a^6*B^2)^2).trace.re := by
    rw [hsSquare,hz.eq,← pow_two]
    unfold Z
    rw [sandwich,← pow_mul]
  have hc : (Z*N).trace = ((a^4*B)^3*B).trace := by
    unfold Z N
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (a^3)]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm (B^2)]
    simp only [V,pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc]
  have hq : hsSquare (a^2*V) = ((a^4*B)^3*B).trace.re := by
    rw [hsSquare,conjTranspose_mul,hv.eq,(ha.pow 2).eq,Matrix.mul_assoc,trace_mul_comm V]
    conv_rhs =>
      rw [pow_succ' _ 2,Matrix.mul_assoc,trace_mul_comm (a^4*B)]
    simp only [V,pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc]
  have hq' : hsSquare (V*a^2) = hsSquare (a^2*V) := by
    rw [hsSquare,hsSquare,conjTranspose_mul,hv.eq,(ha.pow 2).eq,conjTranspose_mul,hv.eq,(ha.pow 2).eq,trace_mul_comm]
  have hl : ((V*a^2)ᴴ*(a^2*V)).trace.re = hsSquare N := by
    rw [conjTranspose_mul,hv.eq,(ha.pow 2).eq,← pow_two,hsSquare,hn.eq,← pow_two]
    unfold N
    rw [sandwich]
  have h := hsSquare_nonneg (Z-N)
  rw [hs_sub,hz.eq,hc,ht] at h
  change _ + hsSquare (V*a^2-a^2*V)/2 ≤ _
  rw [hs_sub,hq',hq,hl]
  linarith only [h]

theorem bridge {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian) (n : ℕ) :
    testProduct H K n 4 + commutatorGap H K n 4 ≤ middle H K n := by
  let r := (n:ℝ)/3
  let a := exp ((r/4) • H)
  let b := exp ((-r/2) • H)
  let B := exp K
  have ha : a.IsHermitian := (hH.smul (show IsSelfAdjoint (r/4) from rfl)).exp
  have hb : B.IsHermitian := hK.exp
  have h₄ : a^4 = exp (r • H) := by unfold a; rw [along]; push_cast; ring_nf
  have h₆ : a^6 = exp (((n:ℝ)/2) • H) := by unfold a r; rw [along]; push_cast; ring_nf
  have h₂ : a^2 = exp ((r/2) • H) := by unfold a; rw [along]; push_cast; ring_nf
  have hc : Commute ((-r/2) • H) ((r/2) • H) :=
    (Commute.refl H).smul_left (-r/2) |>.smul_right (r/2)
  have hi : b*a^2 = 1 := by
    unfold b
    rw [h₂,← Matrix.exp_add_of_commute _ _ hc,← add_smul,show -r/2+r/2=0 by ring,
      zero_smul,exp_zero]
  have hi' := mul_eq_one_comm.mp hi
  let C := centeredProduct H K r
  have he : C = a^2*B*a^2 := by rw [h₂]; rfl
  have hh : C.IsHermitian := by
    rw [he]
    unfold IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,(ha.pow 2).eq,hb.eq,Matrix.mul_assoc]
  have hs : CFC.sqrt (C^4) = C^2 := by
    apply CFC.sqrt_unique
    · exact (pow_add C 2 2).symm
    · simpa only [hh.eq,pow_two] using (posSemidef_conjTranspose_mul_self C).nonneg
  have hgap : commutatorGap H K n 4 = hsSquare (B*a^4*B*a^2-a^2*(B*a^4*B)) := by
    unfold commutatorGap
    norm_num
    change hsSquare (b*CFC.sqrt (C^4)-CFC.sqrt (C^4)*b) = _
    have hh' : C^2 = a^2*(B*a^4*B)*a^2 := by
      rw [pow_two C,he,show a^4=a^2*a^2 from pow_add a 2 2]
      simp only [Matrix.mul_assoc]
    rw [hs,hh',← Matrix.mul_assoc b,← Matrix.mul_assoc b,hi,Matrix.one_mul,
      Matrix.mul_assoc _ (a^2) b,hi',Matrix.mul_one]
  have h := algebra ha hb
  dsimp only at h
  rw [← hgap,h₄,h₆] at h
  have hp := omitted_bound (m:=4) (by decide) hH hK n
  norm_num [omitted] at hp
  unfold middle
  unfold B r at h
  linarith only [hp,h]

end
end SharpBMV.Four
