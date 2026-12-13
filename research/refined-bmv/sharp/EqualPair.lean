import FourFinal

/-! Two positive pairings of the signed four-cycle trace. -/
namespace SharpBMV.EqualFour
open Matrix RefinedBMVShift Finset Filter
open OMA.Physics.refined_bmv_general_lower_bound
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
variable {I : Type} [Fintype I] {d : ℕ}

def tau (X Y Z W : CMatrix d) := (X*Y*Z*W).trace.re

def total (P : I → CMatrix d) (g : I → I → I → I → ℝ) :=
  ∑ i, ∑ j, ∑ k, ∑ l, tau (P i) (P j) (P k) (P l) * g i j k l

theorem rotate (P : I → CMatrix d) (g : I → I → I → I → ℝ) :
    total P (fun i j k l => g j k l i) = total P g := by
  have he (A B C D : CMatrix d) : tau A B C D = tau B C D A := by
    unfold tau
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm A]
    simp only [Matrix.mul_assoc]
  unfold total
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [he]

private theorem sandwich_nonneg {X Y Z : CMatrix d} (hx : X.PosSemidef)
    (hy : Y.IsHermitian) (hz : Z.PosSemidef) : 0 ≤ tau X Y Z Y := by
  let S := CFC.sqrt X
  have hs : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hs2 : S*S=X := CFC.sqrt_mul_sqrt_self X hx.nonneg
  have h := (Complex.nonneg_iff.mp (((hz.conjTranspose_mul_mul_same Y
    ).conjTranspose_mul_mul_same S).trace_nonneg)).1
  rw [hs.eq,hy.eq,trace_mul_cycle,hs2] at h
  unfold tau
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

theorem opposite {P : I → CMatrix d} (hp : ∀ i, (P i).PosSemidef)
    (m : I → I → ℝ) (hm : ∀ i k, 0 ≤ m i k) (f : I → I → I → ℝ) :
    0 ≤ total P (fun i j k l => m i k * (f i k j * f i k l)) := by
  unfold total
  refine sum_nonneg fun i _ => ?_
  rw [sum_comm]
  refine sum_nonneg fun k _ => ?_
  let Y := ∑ j, f i k j • P j
  have hy : Y.IsHermitian := by
    unfold Y IsHermitian
    rw [conjTranspose_sum]
    exact sum_congr rfl fun j _ =>
      ((hp j).isHermitian.smul (show IsSelfAdjoint (f i k j) from rfl)).eq
  have h := mul_nonneg (hm i k) (sandwich_nonneg (hp i) hy (hp k))
  unfold tau Y at h
  have he : P i * (∑ j, f i k j • P j) = ∑ j, P i * (f i k j • P j) := by rw [Matrix.mul_sum]
  rw [he, Matrix.sum_mul, Matrix.sum_mul, trace_sum, Complex.re_sum, mul_sum] at h
  refine h.trans_eq (sum_congr rfl ?_)
  intro j _
  rw [Matrix.mul_sum,trace_sum,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro l _
  simp only [tau,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul]
  ring

theorem adjacent {P : I → CMatrix d} (hp : ∀ i, (P i).PosSemidef) (f : I → I → ℝ) :
    0 ≤ total P (fun i j k l => f i j * f l k) := by
  let Z := ∑ i, ∑ j, f i j • (P i*P j)
  have h := hsSquare_nonneg Zᴴ
  rw [hsSquare,conjTranspose_conjTranspose] at h
  have hz : Zᴴ = ∑ k, ∑ l, f l k • (P k * P l) := by
    unfold Z
    rw [conjTranspose_sum,sum_comm (f:=fun k l => f l k • (P k * P l))]
    apply sum_congr rfl
    intro i _
    rw [conjTranspose_sum]
    apply sum_congr rfl
    intro j _
    simp only [conjTranspose_smul,star_trivial,conjTranspose_mul,(hp i).isHermitian.eq,
      (hp j).isHermitian.eq]
  rw [hz] at h
  unfold Z at h
  simp only [Matrix.sum_mul] at h
  simp only [Matrix.mul_sum,trace_sum,Complex.re_sum] at h
  unfold total
  refine h.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_)
  simp only [tau,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_assoc,
    Complex.real_smul,Complex.re_ofReal_mul]
  ring

theorem sum_four (g : I → I → I → I → ℝ) :
    ∑ f : Fin 4 → I, g (f 0) (f 1) (f 2) (f 3) =
    ∑ i, ∑ j, ∑ k, ∑ l, g i j k l := by
  let e : (I × I × I × I) ≃ (Fin 4 → I) :=
    { toFun := fun p => ![p.1,p.2.1,p.2.2.1,p.2.2.2]
      invFun := fun g => (g 0,g 1,g 2,g 3)
      left_inv := by intro p; rfl
      right_inv := by intro g; funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type]
  rfl

end
end SharpBMV.EqualFour
