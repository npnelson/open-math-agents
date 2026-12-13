import EqualMonotone
import EqualGaps

/-! Reassemble the four-cycle terms, retaining both nonnegative corrections. -/
namespace SharpBMV.EqualFour
open Matrix RefinedBMVShift Finset Filter
open OMA.Physics.refined_bmv_general_lower_bound
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
variable {I : Type} [Fintype I] {d : ℕ}

def balanced (P : I → CMatrix d) (x : I → ℝ) :=
  total P (fun i _ k _ => (x i)^2*(x k)^2)

def ordered (P : I → CMatrix d) (x : I → ℝ) :=
  total P (fun i j k l => x i*x j*x k*x l)

def meanSum (P : I → CMatrix d) (x : I → ℝ) :=
  total P (fun i j k l => complete (x i) (x j) (x k) (x l))

private theorem split (a b c e : ℝ) :
    complete a b c e =
      rem a b c e + 5*a*c*(a-c)^2 + 5*b*e*(b-e)^2 +
      5*((a^2-b^2)*(e^2-c^2)) + 5*((b^2-c^2)*(a^2-e^2)) +
      15*(a^2*c^2) + 15*(b^2*e^2) + 5*(a*b*c*e) := by
  unfold complete rem
  ring

private theorem linear (P : I → CMatrix d) (f g : I → I → I → I → ℝ) :
    total P (fun i j k l => f i j k l + g i j k l) = total P f + total P g := by
  simp only [total,mul_add,sum_add_distrib]

private theorem scale (P : I → CMatrix d) (r : ℝ) (g : I → I → I → I → ℝ) :
    total P (fun i j k l => r * g i j k l) = r * total P g := by
  simp only [total,mul_left_comm (tau _ _ _ _) r,← mul_sum]

theorem collect (P : I → CMatrix d) (x : I → ℝ) :
    meanSum P x =
      total P (fun i j k l => rem (x i) (x j) (x k) (x l)) +
      2*margin P x + 10*diff P x + 30*balanced P x + 5*ordered P x := by
  have ha := rotate P (fun i _ k _ => 5*x i*x k*(x i-x k)^2)
  have hb := rotate P (fun i j k l => (x i^2-x j^2)*(x l^2-x k^2))
  have hc := rotate P (fun i _ k _ => (x i)^2*(x k)^2)
  unfold meanSum margin diff balanced ordered
  simp_rw [split]
  rw [linear,linear,linear,linear,linear,linear,linear,ha,
    scale P 5 (fun i j k l => (x i^2-x j^2)*(x l^2-x k^2)),
    scale P 5 (fun i j k l => (x j^2-x k^2)*(x i^2-x l^2)),hb,
    scale P 15 (fun i _ k _ => x i^2*x k^2),
    scale P 15 (fun _ j _ l => x j^2*x l^2),hc,scale P 5]
  ring

theorem estimate {P : I → CMatrix d} (hp : ∀ i, (P i).PosSemidef)
    {x : I → ℝ} (hx : ∀ i, 0 < x i) :
    30*balanced P x + 5*ordered P x ≤ meanSum P x := by
  rw [collect]
  linarith only [remainder_nonneg hp hx, margin_nonneg hp hx, diff_nonneg hp x]

end
end SharpBMV.EqualFour
