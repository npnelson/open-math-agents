import TripleTrace

/-! Dimension-free form of the common three-letter residual. -/
namespace SharpBMV.Triple
open Matrix NormedSpace RefinedBMVShift
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ}

private theorem reduce_left {X J B M : CMatrix d}
    (hm : M*M = X*B*X) (hj : J*X=1) (hj' : X*J=1) :
    let K := M*(J*J)*M
    (K^2*M^2).trace=(X^2*B^3).trace ∧
    (K*M*B*M).trace=((X*B)^2*B).trace := by
  let K := M*(J*J)*M
  have he : M*K*M = X*(B*B)*X := by
    calc
      _ = (M*M*J)*(J*(M*M)) := by unfold K; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hm,Matrix.mul_assoc X B X,← Matrix.mul_assoc J X,hj,Matrix.one_mul,
        ← Matrix.mul_assoc X B X,Matrix.mul_assoc (X*B) X J,hj',Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
  have hjb : J*(M*M)*J = B := by
    rw [hm,← Matrix.mul_assoc J,← Matrix.mul_assoc J,hj,Matrix.one_mul,Matrix.mul_assoc,hj',Matrix.mul_one]
  constructor
  · change (K^2*M^2).trace = _
    calc
      _ = (J*(M*M)*J * (J*(M*M)*(M*M)*J)).trace := by
        unfold K
        simp only [pow_two,Matrix.mul_assoc]
        rw [trace_mul_comm M]
        simp only [Matrix.mul_assoc]
        rw [trace_mul_comm J]
        simp only [Matrix.mul_assoc]
      _ = (B * (B*X*X*B)).trace := by
        rw [hjb,hm,← Matrix.mul_assoc J,← Matrix.mul_assoc J,hj,Matrix.one_mul]
        simp only [Matrix.mul_assoc,hj',Matrix.mul_one]
      _ = _ := by
        rw [← Matrix.mul_assoc B (B*X*X) B,Matrix.trace_mul_cycle]
        simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc]
        rw [← Matrix.mul_assoc B B,← Matrix.mul_assoc (B*B) B,trace_mul_comm (B*B*B)]
        simp only [Matrix.mul_assoc]
  · change (K*M*B*M).trace = _
    rw [trace_mul_cycle,← Matrix.mul_assoc,he,pow_two]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm X]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm B]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm B]
    simp only [Matrix.mul_assoc]

private theorem reduce_right {a b B M : CMatrix d}
    (hm : M*M = a^3*B*a^3) (hM : M.IsHermitian) (hb : b.IsHermitian)
    (ha : b*a=1) (ha' : a*b=1) :
    ((M*B)^2).trace.re ≤ ((a*B*a)^3).trace.re := by
  let H := b*M*b
  let Z := M*b^2
  have hH : H.IsHermitian := by
    unfold H IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,hb.eq,hM.eq,Matrix.mul_assoc]
  have hsim : (H^6).trace=(Z^6).trace := by
    unfold H Z
    rw [Matrix.mul_assoc,trace_swap_pow b,Matrix.mul_assoc,pow_two]
  have hZ : Zᴴ*Z=a*B*a := by
    unfold Z
    rw [conjTranspose_mul,hM.eq,(hb.pow 2).eq,← Matrix.mul_assoc,Matrix.mul_assoc _ M M,hm]
    have hp : b^2*a^3=a := by
      have hc : Commute b a := ha.trans ha'.symm
      rw [pow_succ a 2,← Matrix.mul_assoc,← hc.mul_pow,ha,one_pow,Matrix.one_mul]
    have hq : a^3*b^2=a := by
      rw [pow_two,pow_succ' a 2,pow_two,Matrix.mul_assoc,Matrix.mul_assoc a a,← Matrix.mul_assoc a b,ha',Matrix.one_mul,ha',Matrix.mul_one]
    rw [← Matrix.mul_assoc (b^2),← Matrix.mul_assoc (b^2),hp,Matrix.mul_assoc,hq]
  have he : H*(a*B*a)=b*(M*B*a) := by
    unfold H
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (b*M) b a,ha,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have h := mixed_bound hH hZ hsim
  rw [he,trace_swap_pow b,Matrix.mul_assoc (M*B),ha',Matrix.mul_one] at h
  exact h

theorem residual {a b B : CMatrix d}
    (hp : a.IsHermitian) (hq : b.IsHermitian)
    (ha : b*a=1) (ha' : a*b=1) (hB : B.PosSemidef) :
    2*((a^3*B)^2*B).trace.re ≤ ((a^3)^2*B^3).trace.re + ((a*B*a)^3).trace.re := by
  let X := a^3
  let J := b^3
  let M := CFC.sqrt (X*B*X)
  have hx : X.IsHermitian := hp.pow 3
  have hj : J.IsHermitian := hq.pow 3
  have hm : M.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hm2 : M*M=X*B*X := CFC.sqrt_mul_sqrt_self _ (by
    simpa only [hx.eq] using (hB.conjTranspose_mul_mul_same X).nonneg)
  have hu : Commute b a := ha.trans ha'.symm
  have hjx : J*X=1 := by rw [show J*X=b^3*a^3 from rfl,← hu.mul_pow,ha,one_pow]
  have hxj : X*J=1 := by rw [show X*J=a^3*b^3 from rfl,← hu.symm.mul_pow,ha',one_pow]
  let K := M*(J*J)*M
  have hk : K.IsHermitian := by
    unfold K IsHermitian
    simp only [conjTranspose_mul,hm.isHermitian.eq,hj.eq,Matrix.mul_assoc]
  have ht := polar_bound hk hm hB.isHermitian
  obtain ⟨h₁,h₂⟩ := reduce_left hm2 hjx hxj
  change (K^2*M^2).trace=_ at h₁
  change (K*M*B*M).trace=_ at h₂
  rw [h₁,h₂] at ht
  exact ht.trans (add_le_add le_rfl (reduce_right hm2 hm.isHermitian hq ha ha'))

#print axioms residual
end
end SharpBMV.Triple
