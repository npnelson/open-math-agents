import CutBeta
import WordMoments

/-! Reconstruct a word moment from the principal parts of the trace
resolvent. Only the coefficient at infinity is required as input. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

def cutIntegral (a : ℝ) (c : ℕ → ℝ) (j k : ℕ) :=
  ∑ r ∈ range (k+1), c r * ((k.choose r:ℝ) * ∫ t in (0:ℝ)..a, t^j * (a-t)^(k-r))

def poleSum (a : ℝ) (c : ℕ → ℝ) (j k : ℕ) :=
  ∑ r ∈ range (k+2), c r * (((j+k+1).choose r:ℝ)*a^(j+k+1-r))

theorem endpoint_term {a : ℝ} (ha : 0 < a) (c : ℕ → ℝ) (j k : ℕ) :
    ((j+k+1).choose (k+1):ℝ) * (((k:ℝ)+1)*cutIntegral a c j k + a^j*c (k+1)) =
    poleSum a c j k := by
  rw [poleSum, sum_range_succ, show j+k+1-(k+1) = j by omega, mul_add, cutIntegral,
    ← mul_assoc, Finset.mul_sum]
  congr 1
  · refine sum_congr rfl fun r hr => ?_
    rw [mul_left_comm, cut_pole ha j k r (Nat.le_of_lt_succ (mem_range.mp hr))]
  · ring

/-- A repeated pole can be split over the corresponding indices. Its
highest coefficient produces precisely the block correction. -/
theorem reconstruct_cut {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (B : CMatrix d)
    (c : Fin d → ℕ → ℝ) (j k : ℕ)
    (h : (∑ i, poleSum (a i) (c i) j k) =
      ((j+k+1).choose (k+1):ℝ)*averageTrace j (k+2) (diagR a) B) :
    mixedMoment a B j k =
      (∑ i, cutIntegral (a i) (c i) j k)/((k:ℝ)+2) +
      (∑ i, a i^j*(c i (k+1)-(B i i).re^(k+2)))/(((k:ℝ)+1)*((k:ℝ)+2)) := by
  have hp : (0:ℝ) < (j+k+1).choose (k+1) := by
    exact_mod_cast Nat.choose_pos (by omega : k+1 ≤ j+k+1)
  simp_rw [← endpoint_term (ha _) _ j k] at h
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum] at h
  have he := mul_left_cancel₀ hp.ne' h
  rw [mixedMoment, wordLoss, ← he]
  simp only [mul_sub, sum_sub_distrib]
  field_simp
  ring

#print axioms reconstruct_cut
end
end RefinedBMVShift
