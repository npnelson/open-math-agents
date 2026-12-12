import SquareWords
import DensityIntegral

/-! Taylor subtraction kills the first two terms of the signed word loss. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable {l R : ℝ} {U : Rotation d} {y : Fin d → ℝ}

theorem loss_linear (hy : ∀ i, y i ∈ Icc l R) (hb : ∀ i, rotDiag U y i ∈ Icc l R)
    (c : Fin d → ℝ) {f g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) (u v : ℝ)
    (hf : ∀ x ∈ Icc l R, f x = u*g x + v*h x) :
    hingeLoss U y c f = u * hingeLoss U y c g + v * hingeLoss U y c h := by
  unfold hingeLoss
  rw [mul_sub, mul_sub, sub_add_sub_comm]
  congr 1
  · simp only [segEval, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_left_comm u, mul_left_comm v, ← mul_add]
    congr 1
    have hi : Continuous (fun t => u*g (linePt (y i) (y j) t)) := by unfold linePt; fun_prop
    have hj : Continuous (fun t => v*h (linePt (y i) (y j) t)) := by unfold linePt; fun_prop
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hf _ (line_inside hy i j ht)
  · simp only [Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hf _ (hb i)]
    ring

theorem density_moment (hl : l ≤ R) (hy : ∀ i, y i ∈ Icc l R)
    (hb : ∀ i, rotDiag U y i ∈ Icc l R) (a : Fin d → ℝ) (u v : ℝ) (k : ℕ) :
    (∫ t in l..R, t^k * sqDensity U y (fun i => u*a i+v) t) =
      quadAt (mixedMoment a (synth U y)) u v k := by
  let p := ((k:ℝ)+2)*l^(k+1)
  let D := ((k:ℝ)+1)*((k:ℝ)+2)
  let F := fun x => l^(k+2)+(x-l)*p
  let c := fun i => u*a i+v
  have hF : hingeLoss U y c F = 0 := by
    rw [loss_linear hy hb c (g := fun x => x^0) (h := fun x => x^1) (by fun_prop)
      (by fun_prop) (l^(k+2)-l*p) p (by intros; unfold F; ring)]
    rw [(loss_affine_zero U y a u v).1, (loss_affine_zero U y a u v).2]
    ring
  rw [lift_eq U y _ hl (by fun_prop), loss_linear hy hb c (g := fun x => x^(k+2))
    (h := F) (by fun_prop) (by unfold F; fun_prop) (1/D) (-1/D) (by
      intro x hx
      rw [liftHinge_pow hx]
      unfold D F p
      ring), hF, loss_quad]
  unfold quadAt mixedMoment D
  ring

#print axioms density_moment
end
end RefinedBMVShift
