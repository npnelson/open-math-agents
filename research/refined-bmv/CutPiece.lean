import MarkedPencil
import CutTransfer

/-! Exact integration of all truncated powers from a finite table of
principal parts. The value at a spectral level will play no role. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section

open MeasureTheory Finset
variable {d : ℕ} {R : ℝ}

def cutPiece (a : ℝ) (c : ℕ → ℝ) (k : ℕ) (t : ℝ) :=
  (Ioc 0 a).indicator
    (fun x => ∑ r ∈ range (k+1), c r * ((k.choose r:ℝ)*(a-x)^(k-r))) t

def cutTable (a : Fin d → ℝ) (c : ℕ → Fin d → ℕ → ℝ) (t : ℝ) (k : ℕ) :=
  (∑ i, cutPiece (a i) (c k i) k t)/((k:ℝ)+2)

theorem integrate_piece {a : ℝ} (ha : 0 < a) (hb : a ≤ R) (c : ℕ → ℝ) (j k : ℕ) :
    Integrable (fun t => t^j * cutPiece a c k t) (volume.restrict (Ioc 0 R)) ∧
    (∫ t in Ioc (0:ℝ) R, t^j * cutPiece a c k t) = cutIntegral a c j k := by
  let f := fun r : ℕ => fun t : ℝ => c r * ((k.choose r:ℝ)*(t^j*(a-t)^(k-r)))
  let s := fun t : ℝ => ∑ r ∈ range (k+1), f r t
  have hf (r : ℕ) : Continuous (f r) := by unfold f; fun_prop
  have hs : Continuous s := continuous_finsetSum _ (fun r _ => hf r)
  have he : (fun t => t^j * cutPiece a c k t) = (Ioc 0 a).indicator s := by
    funext t
    unfold cutPiece
    by_cases h : t ∈ Ioc 0 a
    · rw [indicator_of_mem h, indicator_of_mem h, Finset.mul_sum]
      exact sum_congr rfl fun r _ => by unfold f; ring
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  rw [he]
  refine ⟨(hs.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable.indicator
    measurableSet_Ioc,?_⟩
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hb),
    ← intervalIntegral.integral_of_le ha.le]
  unfold s
  rw [intervalIntegral.integral_finsetSum (fun r _ => (hf r).intervalIntegrable _ _)]
  refine sum_congr rfl fun r _ => ?_
  simp only [f,intervalIntegral.integral_const_mul]

theorem integrate_table {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i ≤ R)
    (c : ℕ → Fin d → ℕ → ℝ) (j k : ℕ) :
    Integrable (fun t => t^j * cutTable a c t k) (volume.restrict (Ioc 0 R)) ∧
    (∫ t in Ioc (0:ℝ) R, t^j * cutTable a c t k) =
      (∑ i, cutIntegral (a i) (c k i) j k)/((k:ℝ)+2) := by
  have he (i : Fin d) := integrate_piece (ha i) (hb i) (c k i) j k
  simp only [cutTable, ← mul_div_assoc, Finset.mul_sum]
  refine ⟨(integrable_finsetSum _ fun i _ => (he i).1).div_const _,?_⟩
  rw [integral_div, integral_finsetSum _ (fun i _ => (he i).1)]
  exact congrArg (fun x : ℝ => x/((k:ℝ)+2)) (sum_congr rfl fun i _ => (he i).2)

#print axioms integrate_table
end
end RefinedBMVShift
