import MomentFunctional
import SegmentMoments

/-! A signed word functional with no positivity requirement. Its line
powers come from the defining finite expansion of noncommuting words. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset
noncomputable section
variable {d : ℕ}

def wordDual (A B : CMatrix d) := momentFunctional (fun i j => averageTrace i j A B)

theorem wordDual_mon (A B : CMatrix d) (i j : ℕ) :
    wordDual A B (mon i j) = averageTrace i j A B := momentFunctional_mon _ _ _

theorem wordDual_projects (A B : CMatrix d) : projects (wordDual A B) A B := by
  intro s n
  have he : (fun z : ℝ × ℝ => (s*z.1+z.2)^n) =
      ∑ j ∈ range (n+1), (s^j*(n.choose j:ℝ)) • mon j (n-j) := by
    funext z
    simp only [add_pow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mon, mul_pow]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he, map_sum, trace_expansion]
  apply sum_congr rfl
  intro j hj
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  have hc : (n.choose j:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  rw [map_smul, smul_eq_mul, wordDual_mon]
  have he' : averageTrace j (n-j) A B = coeffTrace A B n j / (n.choose j:ℝ) := by
    unfold averageTrace
    rw [Nat.add_sub_of_le h]
    rfl
  rw [he']
  field_simp

theorem wordDual_power (A B : CMatrix d) : powerLines (wordDual A B) A B := by
  intro s t n
  by_cases ht : t = 0
  · subst t
    have h := wordDual_projects B A 0 n
    simp only [zero_mul, zero_smul, zero_add] at h
    have hw : (fun z : ℝ × ℝ => z.2^n) = mon 0 n := by funext z; simp [mon]
    rw [hw, wordDual_mon, exchange] at h
    have he : (fun z : ℝ × ℝ => (s*z.1+(0:ℝ)*z.2)^n) = s^n • mon n 0 := by
      funext z; simp [mon,mul_pow]
    rw [he, map_smul, wordDual_mon, h, zero_smul, add_zero, smul_pow, trace_smul, Complex.smul_re]
  have he : (fun z : ℝ × ℝ => (s*z.1+t*z.2)^n) = t^n • (fun z => (s/t*z.1+z.2)^n) := by
    funext z
    rw [Pi.smul_apply, smul_eq_mul, ← mul_pow, mul_add, ← mul_assoc, mul_div_cancel₀ _ ht]
  have hm : s • A + t • B = t • ((s/t) • A + B) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ ht]
  rw [he, map_smul, wordDual_projects A B, hm, smul_pow, trace_smul, Complex.smul_re]

def wordLoss (a : Fin d → ℝ) (B : CMatrix d) (j k : ℕ) :=
  averageTrace j k (diagR a) B - ∑ i, a i^j*(B i i).re^k

def mixedMoment (a : Fin d → ℝ) (B : CMatrix d) (j k : ℕ) :=
  wordLoss a B j (k+2) / (((k:ℝ)+1)*((k:ℝ)+2))

theorem loss_zero (a : Fin d → ℝ) (B : CMatrix d) (n : ℕ) : wordLoss a B n 0 = 0 := by
  have he := zero_moments (wordDual_power (diagR a) B) n
  rw [wordLoss, ← wordDual_mon]
  unfold mon
  simp [he]

theorem loss_one (a : Fin d → ℝ) (B : CMatrix d) (n : ℕ) : wordLoss a B n 1 = 0 := by
  have he := first_projection (wordDual_power (diagR a) B) 0 n
  simp only [zero_mul, add_zero, zero_smul] at he
  rw [wordLoss, ← wordDual_mon]
  unfold mon
  simp only [pow_one, he]
  simp only [diagR, diagonal_pow, Matrix.trace, Complex.re_sum,
    diag_apply, diagonal_mul, Pi.pow_apply, ← Complex.ofReal_pow, Complex.re_ofReal_mul, sub_self]

#print axioms wordDual_power
#print axioms loss_one
end
end RefinedBMVShift
