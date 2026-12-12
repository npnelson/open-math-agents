import CutReversion

/-! Compute the entries of a principal-part table from a formal
eigenvalue series. The boundary coefficient depends only on its slope. -/
namespace RefinedBMVShift
open PowerSeries
noncomputable section

open Finset
variable {L : PowerSeries ℝ} {a : ℝ}

def levelCoeff (L : PowerSeries ℝ) (a : ℝ) (k r : ℕ) :=
  coeff (k+1) (derivative ℝ L * (L-C a)^r)

theorem subtract_level (ha : constantCoeff L = a) :
    ∃ p : PowerSeries ℝ, L - C a = p*X ∧ constantCoeff p = coeff 1 L := by
  refine ⟨mk (fun n => coeff (n+1) L), ?_, ?_⟩
  · rw [sub_eq_iff_eq_add, ← ha]
    exact eq_shift_mul_X_add_const L
  · rw [← coeff_zero_eq_constantCoeff, coeff_mk]

theorem level_highest (ha : constantCoeff L = a) (k : ℕ) :
    levelCoeff L a k (k+1) = (coeff 1 L)^(k+2) := by
  obtain ⟨p,hp,hc⟩ := subtract_level ha
  rw [levelCoeff, hp, mul_pow, ← mul_assoc, coeff_mul_X_pow', if_pos (le_refl _),
    tsub_self, coeff_zero_eq_constantCoeff, map_mul, map_pow, hc]
  have hD : constantCoeff (derivative ℝ L) = coeff 1 L := by
    rw [← coeff_zero_eq_constantCoeff, coeff_derivative]
    simp
  rw [hD,pow_succ' _ (k+1)]

theorem level_zero (ha : constantCoeff L = a) {r k : ℕ} (hr : k+1 < r) :
    levelCoeff L a k r = 0 := by
  obtain ⟨p,hp,_⟩ := subtract_level ha
  rw [levelCoeff, hp, mul_pow, ← mul_assoc, coeff_mul_X_pow', if_neg hr.not_ge]

theorem level_expand (L : PowerSeries ℝ) (a t : ℝ) (n k : ℕ) :
    coeff (k+1) (derivative ℝ L * (L-C t)^n) =
      ∑ r ∈ range (n+1), levelCoeff L a k r * ((n.choose r:ℝ)*(a-t)^(n-r)) := by
  rw [show L-C t = (L-C a)+C (a-t) by rw [map_sub]; ring, add_pow, Finset.mul_sum, map_sum]
  refine sum_congr rfl fun r _ => ?_
  have he : derivative ℝ L * ((L-C a)^r * C (a-t)^(n-r) * (n.choose r : PowerSeries ℝ)) =
      C ((n.choose r:ℝ)*(a-t)^(n-r)) * (derivative ℝ L * (L-C a)^r) := by
    rw [map_mul, map_natCast, map_pow]
    ring
  rw [he, coeff_C_mul, levelCoeff, mul_comm]

theorem level_truncated (ha : constantCoeff L = a) (j k : ℕ) :
    coeff (k+1) (derivative ℝ L * L^(j+k+1)) =
      ∑ r ∈ range (k+2), levelCoeff L a k r * (((j+k+1).choose r:ℝ)*a^(j+k+1-r)) := by
  have he := level_expand L a 0 (j+k+1) k
  simp only [map_zero, sub_zero] at he
  rw [he]
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro r _ h
  rw [level_zero ha (k := k) (r := r) (by rw [mem_range] at h; omega), zero_mul]

theorem level_power (L : PowerSeries ℝ) (n k : ℕ) :
    ((n:ℝ)+1)*coeff (k+1) (derivative ℝ L * L^n) =
      ((k:ℝ)+2)*coeff (k+2) (L^(n+1)) := by
  have h := coeff_derivative (L^(n+1)) (k+1)
  rw [derivative_pow, Nat.add_sub_cancel, mul_assoc,
    ← map_natCast (C : ℝ →+* PowerSeries ℝ), coeff_C_mul, Nat.cast_succ, Nat.cast_succ,
    mul_comm (L^n)] at h
  rw [h]
  ring

theorem level_reciprocal (t : ℝ) {h g : PowerSeries ℝ} (he : h*g = 1)
    (hf : subst (X*h) (L-C t) = h) (k : ℕ) :
    coeff (k+1) (derivative ℝ L * (L-C t)^k) =
      -((k:ℝ)+2)*coeff (k+2) g := by
  have hp := level_power (L-C t) k k
  rw [map_sub, derivative_C, sub_zero, reciprocal_coeff he hf] at hp
  apply mul_left_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0)
  rw [hp]
  ring

#print axioms level_reciprocal
#print axioms level_truncated
end
end RefinedBMVShift
