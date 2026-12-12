import TriangleScalar

/-! A real Gram matrix for the three products through each fixed label. -/
namespace SharpBMV.Triangle
open Matrix NormedSpace RefinedBMVShift Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ}

def tri (X Y Z : CMatrix d) := (X*Y*Z).trace.re

theorem rot (X Y Z : CMatrix d) : tri X Y Z = tri Z X Y := by
  unfold tri
  rw [trace_mul_cycle]

theorem flip {X Y Z : CMatrix d} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (hz : Z.IsHermitian) : tri X Y Z = tri X Z Y := by
  have h := congrArg Complex.re (trace_conjTranspose (X*Y*Z))
  rw [conjTranspose_mul,conjTranspose_mul,hx.eq,hy.eq,hz.eq,← Matrix.mul_assoc,trace_mul_cycle] at h
  simpa [tri] using h.symm

theorem twice {X Y : CMatrix d} (hx : X.PosSemidef) (hy : Y.IsHermitian) :
    0 ≤ tri X Y Y := by
  have h := (Complex.nonneg_iff.mp (hx.conjTranspose_mul_mul_same Y).trace_nonneg).1
  rw [hy.eq,← trace_mul_cycle] at h
  exact h

private theorem gram_real {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : ∀ a b : ℝ, 0 ≤ a^2*r-2*a*b*t+b^2*s) : t^2 ≤ r*s := by
  rcases hr.eq_or_lt with he|hp
  · have hl := h (s+1) t
    rw [← he] at hl ⊢
    nlinarith only [hl,mul_nonneg hs (sq_nonneg t)]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [h t r]

theorem gram {X Y Z : CMatrix d} (hx : X.PosSemidef)
    (hy : Y.IsHermitian) (hz : Z.IsHermitian) :
    (tri X Y Z)^2 ≤ tri X Y Y * tri X Z Z := by
  apply gram_real (twice hx hy) (twice hx hz)
  intro a b
  have hh : (a • Y - b • Z).IsHermitian :=
    (hy.smul (show IsSelfAdjoint a from rfl)).sub (hz.smul (show IsSelfAdjoint b from rfl))
  have he := twice hx hh
  have ht := flip hx.isHermitian hy hz
  unfold tri at he ht ⊢
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,trace_sub,
    Matrix.trace_smul,Complex.real_smul,Complex.sub_re,Complex.re_ofReal_mul,← ht] at he
  linarith only [he]

theorem triple_cost {X Y Z : CMatrix d} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hz : Z.PosSemidef) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ F a b b * tri X Y Y + F a c c * tri X Z Z +
        F b a a * tri Y X X + F b c c * tri Y Z Z +
        F c a a * tri Z X X + F c b b * tri Z Y Y + 2*F a b c * tri X Y Z := by
  refine combine ha hb hc (twice hx hy.isHermitian) (twice hx hz.isHermitian)
    (twice hy hx.isHermitian) (twice hy hz.isHermitian)
    (twice hz hx.isHermitian) (twice hz hy.isHermitian)
    (gram hx hy.isHermitian hz.isHermitian) ?_ ?_
  · rw [rot X Y Z,rot Z X Y,flip hy.isHermitian hz.isHermitian hx.isHermitian]
    exact gram hy hx.isHermitian hz.isHermitian
  · rw [rot X Y Z]
    exact gram hz hx.isHermitian hy.isHermitian

#print axioms triple_cost
end
end SharpBMV.Triangle
