import HingeIntegral

/-! Integration through the two finite sums of the density. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable {l R : ℝ} {f : ℝ → ℝ}
variable (U : Rotation d) (y c : Fin d → ℝ)

theorem seg_cont (y : Fin d → ℝ) (C : CMatrix d) :
    Continuous (fun t => segEval y C (fun v => max (v-t) 0)) := by
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
    continuous_const.mul (cont_segment (y i) (y j))))

theorem density_cont : Continuous (sqDensity U y c) := by
  unfold sqDensity hingeLoss
  exact (seg_cont _ _).sub (continuous_finsetSum _ fun i _ => by fun_prop)

theorem lift_sum {ι : Type} [Fintype ι] (hf : Continuous f)
    {g : ι → ℝ → ℝ} (hg : ∀ i, Continuous (g i)) :
    (∫ t in l..R, f t * ∑ i, g i t) = ∑ i, ∫ t in l..R, f t * g i t := by
  simp only [Finset.mul_sum]
  exact intervalIntegral.integral_finsetSum (fun i _ => (hf.mul (hg i)).intervalIntegrable _ _)

theorem lift_eq (h : l ≤ R) (hf : Continuous f) :
    (∫ t in l..R, f t * sqDensity U y c t) = hingeLoss U y c (liftHinge l R f) := by
  let C := synth (star U) c
  let S := fun i j (t : ℝ) => Complex.normSq (C i j) *
    ∫ w in (0:ℝ)..1, max (linePt (y i) (y j) w-t) 0
  let D := fun i (t : ℝ) => c i^2 * max (rotDiag U y i-t) 0
  have hs (i j : Fin d) : Continuous (S i j) :=
    continuous_const.mul (cont_segment _ _)
  have hs' (i : Fin d) : Continuous (fun t => ∑ j, S i j t) :=
    continuous_finsetSum _ fun j _ => hs i j
  have hd (i : Fin d) : Continuous (D i) := by unfold D; fun_prop
  change (∫ t in l..R, f t * ((∑ i, ∑ j, S i j t) - ∑ i, D i t)) = _
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun t => f t * ∑ i, ∑ j, S i j t) from hf.mul (seg_cont y C)).intervalIntegrable _ _)
    ((show Continuous (fun t => f t * ∑ i, D i t) from hf.mul (continuous_finsetSum _ fun i _ => hd i)).intervalIntegrable _ _),
    lift_sum hf hs', lift_sum hf hd, hingeLoss]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [lift_sum hf (hs i)]
    refine sum_congr rfl fun j _ => ?_
    simp only [S, mul_left_comm (f _) (Complex.normSq _), intervalIntegral.integral_const_mul,
      lift_segment h hf, C]
  · refine sum_congr rfl fun i _ => ?_
    simp only [D, mul_left_comm (f _) (c i^2), intervalIntegral.integral_const_mul, liftHinge]

#print axioms lift_eq
end
end RefinedBMVShift
