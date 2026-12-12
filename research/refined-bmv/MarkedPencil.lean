import CutReconstruction

/-! Package the only input to cut reconstruction as equality of a
coefficient of a marked pencil. No cyclic word counting is assumed. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

open Polynomial

theorem marked_coeff (A B : CMatrix d) (N : ℕ) (p : ℝ[X])
    (he : ∀ t : ℝ, p.eval t = ((A + t • B)^N * B).trace.re)
    (i : ℕ) (hi : i ≤ N) :
    p.coeff i = (N.choose i : ℝ) * averageTrace (N-i) (i+1) A B := by
  let a := fun k => (N.choose k : ℝ) * averageTrace (N-k) (k+1) A B
  have hp : p = ∑ k ∈ range (N+1), C (a k)*X^k := by
    apply Polynomial.funext
    intro t
    have hf : (fun z : ℝ × ℝ => (z.1+t*z.2)^N*z.2) =
        ∑ k ∈ range (N+1), ((N.choose k:ℝ)*t^k) • mon (N-k) (k+1) := by
      funext z
      rw [add_comm, add_pow, Finset.sum_mul, Finset.sum_apply]
      refine sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, mon, mul_pow]
      ring
    rw [he, ← first_projection (wordDual_power A B), hf, map_sum]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, wordDual_mon, smul_eq_mul]
    unfold a
    ring
  rw [hp, finsetSum_coeff]
  change _ = a i
  simp [Nat.lt_succ_of_le hi]

theorem marked_reconstruction {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (B : CMatrix d)
    (c : Fin d → ℕ → ℝ) (j k : ℕ) (p : ℝ[X])
    (he : ∀ t : ℝ, p.eval t = ((diagR a + t • B)^(j+k+1) * B).trace.re)
    (h : (∑ i, poleSum (a i) (c i) j k) = p.coeff (k+1)) :
    mixedMoment a B j k =
      (∑ i, cutIntegral (a i) (c i) j k)/((k:ℝ)+2) +
      (∑ i, a i^j*(c i (k+1)-(B i i).re^(k+2)))/(((k:ℝ)+1)*((k:ℝ)+2)) := by
  apply reconstruct_cut ha B
  rw [h, marked_coeff _ _ _ _ he _ (by omega), show j+k+1-(k+1) = j by omega]

#print axioms marked_reconstruction
end
end RefinedBMVShift
