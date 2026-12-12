import RotateDiagonal

/-! Pointwise lower bound for every real diagonal multiplier, including
multipliers that change sign, in an arbitrary eigenbasis of B. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable (U : Rotation d) (y c : Fin d → ℝ)

def hingeLoss (U : Rotation d) (y c : Fin d → ℝ) (F : ℝ → ℝ) :=
  segEval y (synth (star U) c) F - ∑ i, c i^2 * F (rotDiag U y i)

def sqDensity (U : Rotation d) (y c : Fin d → ℝ) (t : ℝ) :=
  hingeLoss U y c (fun v => max (v-t) 0)

theorem shifted_hinge (C : CMatrix d) (t : ℝ) :
    segEval y C (fun v => max (v-t) 0) =
    ∑ i, ∑ j, segHinge (y i-t) (y j-t) * Complex.normSq (C i j) := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm, segHinge]
  congr 1
  apply intervalIntegral.integral_congr
  intro w _
  dsimp only [linePt]
  congr 1
  ring

theorem sqDensity_nonneg (t : ℝ) : 0 ≤ sqDensity U y c t := by
  let h := fun i => if t < rotDiag U y i then c i else 0
  let n := fun i => c i - h i
  have hn : synth (star U) h * synth (star U) n = 0 := by
    rw [synth_mul, show (fun i => h i*n i) = (fun _ => (0:ℝ)) by
      funext i; unfold n h; split <;> simp, synth_const, zero_smul]
  have he := orthogonal_hinge_hermitian (fun i => y i-t) (synth_herm _ h) (synth_herm _ n) hn
  rw [← synth_add, show (fun i => h i+n i) = c by funext i; simp [n],
    rotDiag_dual] at he
  unfold sqDensity hingeLoss
  rw [shifted_hinge]
  apply sub_nonneg.mpr
  refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) he
  dsimp only [h]
  rw [rotDiag_shift]
  split
  · rename_i hi
    rw [max_eq_left (sub_nonneg.mpr hi.le)]
  · rename_i hi
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]
    ring

#print axioms sqDensity_nonneg
end
end RefinedBMVShift
