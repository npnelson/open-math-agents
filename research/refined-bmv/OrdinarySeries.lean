import FirstSlope

/-! Traces of ordinary powers as formal series determine the whole word
array. All variables in the spectral input refer to one pencil. -/
namespace RefinedBMVShift
open PowerSeries Finset OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {L : Fin d → PowerSeries ℝ} {a : Fin d → ℝ} {B : CMatrix d}

def ordinarySeries (A B : CMatrix d) (L : Fin d → PowerSeries ℝ) :=
  ∀ n : ℕ, ∃ p : Polynomial ℝ, (∀ s : ℝ, p.eval s = ((A+s • B)^n).trace.re) ∧
    (∑ i, L i^n) = (p : PowerSeries ℝ)

open Polynomial in
theorem ordinary_coeff (A B : CMatrix d) (n m : ℕ) (p : Polynomial ℝ)
    (hp : ∀ s : ℝ, p.eval s = ((A+s • B)^n).trace.re) :
    p.coeff m = (n.choose m:ℝ)*averageTrace (n-m) m A B := by
  let v := fun i => (n.choose i:ℝ)*averageTrace (n-i) i A B
  have h : p = ∑ i ∈ range (n+1), Polynomial.C (v i) * Polynomial.X^i := by
    apply Polynomial.funext
    intro s
    have he : (fun z : ℝ × ℝ => (1*z.1+s*z.2)^n) =
        ∑ i ∈ range (n+1), ((n.choose i:ℝ)*s^i) • mon (n-i) i := by
      funext z
      rw [one_mul, add_comm, add_pow, Finset.sum_apply]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, mon, mul_pow]
      ring
    rw [hp, ← one_smul ℝ A, ← wordDual_power A B, he, map_sum]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, wordDual_mon, smul_eq_mul]
    unfold v
    ring
  rw [h, finsetSum_coeff]
  change _ = v m
  by_cases hm : m ≤ n
  · simp [Nat.lt_succ_of_le hm]
  · have he : v m = 0 := by simp [v,Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)]
    simp [show ¬ m < n+1 by omega, he]

theorem ordinary_trace (h : ordinarySeries (diagR a) B L) : traceSeries a B L := by
  intro n m
  obtain ⟨p,hp,he⟩ := h n
  rw [← map_sum, he, ← ordinary_coeff _ _ _ _ _ hp]
  simp

#print axioms ordinary_trace
end
end RefinedBMVShift
