import PlanarProjection
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Recover the moments with zero, one and two copies of B by differentiating
the finite polynomial projection. No topology is required on the extension W. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix
open scoped Matrix.Norms.Operator
noncomputable section
variable {d : ℕ}

/-- Ordinary projection along all lines, only for nonnegative integer powers. -/
def powerLines (W : Functional) (A B : CMatrix d) :=
  ∀ (s t : ℝ) (n : ℕ), W (fun z => (s*z.1+t*z.2)^n) = ((s • A+t • B)^n).trace.re

theorem powerLines.projects_base {W : Functional} {A B : CMatrix d} (h : powerLines W A B) :
    projects W A B := by
  intro t n
  simpa using h t 1 n

private theorem scalar_deriv (W : Functional) (t : ℝ) (n : ℕ) (q : Tests) :
    HasDerivAt (fun y : ℝ => W (fun z => (z.1+y*z.2)^n * q z))
      ((n:ℝ) * W (fun z => (z.1+t*z.2)^(n-1) * (z.2*q z))) t := by
  induction n generalizing q with
  | zero => simpa using (hasDerivAt_const t (W q))
  | succ n ih =>
    have he (k : ℕ) (y : ℝ) (q : Tests) :
        W (fun z => (z.1+y*z.2)^(k+1)*q z) =
        W (fun z => (z.1+y*z.2)^k*(z.1*q z)) +
        y*W (fun z => (z.1+y*z.2)^k*(z.2*q z)) := by
      rw [← smul_eq_mul, ← map_smul, ← map_add]
      congr 1
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
      ring
    have hd := (ih (fun z => z.1*q z)).add
      ((hasDerivAt_id' t).mul (ih (fun z => z.2*q z)))
    simp_rw [he n]
    refine hd.congr_deriv ?_
    simp only [Nat.cast_succ, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel, he n, Nat.cast_succ]
      simp only [show ∀ z : ℝ × ℝ, z.2*(z.1*q z) = z.1*(z.2*q z) from fun z => mul_left_comm _ _ _]
      ring

private def trR : CMatrix d →L[ℝ] ℝ :=
  Complex.reCLM.comp (LinearMap.toContinuousLinearMap (traceLinearMap (Fin d) ℝ ℂ))

private theorem along {g : ℝ → CMatrix d} {v : CMatrix d} {t : ℝ}
    (h : HasDerivAt g v t) :
    HasDerivAt (fun x => (g x).trace.re) v.trace.re t :=
  trR.hasFDerivAt.comp_hasDerivAt t h

private theorem line_deriv (A B : CMatrix d) (t : ℝ) :
    HasDerivAt (fun y : ℝ => A+y • B) B t := by
  have hd := ((hasDerivAt_id' t).smul_const B).const_add A
  rw [one_smul] at hd
  exact hd

private theorem cyclic (X B : CMatrix d) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), X^(n-i)*B*X^i).trace.re =
      ((n:ℝ)+1) * (X^n*B).trace.re := by
  rw [trace_sum, Complex.re_sum]
  have h (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      (X^(n-i)*B*X^i).trace.re = (X^n*B).trace.re := by
    have hh := Finset.mem_range.mp hi
    rw [trace_mul_cycle, ← pow_add, show i+(n-i)=n by omega]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rfl

theorem first_projection {W : Functional} {A B : CMatrix d} (h : powerLines W A B)
    (t : ℝ) (n : ℕ) :
    W (fun z => (z.1+t*z.2)^n*z.2) = ((A+t • B)^n*B).trace.re := by
  have e (y : ℝ) : W (fun z => (z.1+y*z.2)^(n+1)) = ((A+y • B)^(n+1)).trace.re := by
    simpa using h 1 y (n+1)
  have hd := scalar_deriv W t (n+1) (fun _ => 1)
  simp only [mul_one, Nat.add_sub_cancel, Nat.cast_succ, e] at hd
  have hh := hd.unique (along ((line_deriv A B t).fun_pow' (n+1)))
  rw [Nat.pred_succ, cyclic] at hh
  exact mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0) hh

theorem second_projection {W : Functional} {A B : CMatrix d} (h : powerLines W A B)
    (n : ℕ) :
    ((n:ℝ)+1) * W (fun z => z.1^n*z.2^2) =
      (∑ i ∈ Finset.range (n+1), A^(n-i)*B*A^i*B).trace.re := by
  have hd := scalar_deriv W 0 (n+1) (fun z => z.2)
  simp only [first_projection h, Nat.add_sub_cancel, zero_mul, add_zero,
    Nat.cast_succ, ← pow_two] at hd
  have hh := hd.unique (along (((line_deriv A B 0).fun_pow' (n+1)).mul_const B))
  simpa only [Nat.pred_succ, zero_smul, add_zero, Finset.sum_mul] using hh

#print axioms second_projection
end
end RefinedBMVShift
