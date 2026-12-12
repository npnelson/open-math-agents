import AffinePencil
import HingeDensity

/-! Exact coefficient comparison for the two marked positions after swapping A and B. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable (U : Rotation d) (y a : Fin d → ℝ) (u v : ℝ)

def quadAt (M : MomentArray) (u v : ℝ) (k : ℕ) :=
  u^2*M 2 k + (2*u*v)*M 1 k + v^2*M 0 k

theorem loss_quad (k : ℕ) :
    hingeLoss U y (fun i => u*a i+v) (fun x => x^k) =
      quadAt (wordLoss a (synth U y)) u v k := by
  have he := segment_moments (synth_herm _ _) (affine_power U y a u v) k
  change wordDual (diagR a) (synth U y) (fun z => z.2^k * (u*z.1+v)^2) = _ at he
  have hp : (fun z : ℝ × ℝ => z.2^k * (u*z.1+v)^2) =
      u^2 • mon 2 k + (2*u*v) • mon 1 k + v^2 • mon 0 k := by
    funext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mon]
    ring
  rw [hp, map_add, map_add, map_smul, map_smul, map_smul, wordDual_mon, wordDual_mon,
    wordDual_mon, smul_eq_mul, smul_eq_mul, smul_eq_mul] at he
  rw [hingeLoss, ← he, quadAt, wordLoss, wordLoss, wordLoss, mul_sub, mul_sub, mul_sub,
    sub_add_sub_comm, sub_add_sub_comm]
  congr 1
  simp only [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold rotDiag
  ring

theorem loss_affine_zero :
    hingeLoss U y (fun i => u*a i+v) (fun x => x^0) = 0 ∧
    hingeLoss U y (fun i => u*a i+v) (fun x => x^1) = 0 := by
  simp only [loss_quad, quadAt, loss_zero, loss_one, mul_zero, add_zero, and_self]

#print axioms loss_quad
end
end RefinedBMVShift
