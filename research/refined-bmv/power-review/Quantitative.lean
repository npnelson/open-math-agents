import Strict

/-! Basis-free finite corrections. At level zero only the commutator and
one reversal square are needed. Every further level strictly improves the
bound unless the generators commute. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace Finset
noncomputable section
variable {d : ℕ} {H K : CMatrix d} {n m : ℕ}

def gain (H K : CMatrix d) (n m l : ℕ) :=
  wordCorrection H K n m +
  (∑ j ∈ range l, increment (n • H) (m • K) m j) +
  reversal (n • H) (m • K) (2^l*m)

theorem gain_zero (H K : CMatrix d) (n m : ℕ) :
    gain H K n m 0 = wordCorrection H K n m + reversal (n • H) (m • K) m := by
  simp [gain]

theorem gain_nonneg (hH : H.IsHermitian) (hK : K.IsHermitian) (n m l : ℕ) :
    0 ≤ gain H K n m l :=
  add_nonneg (add_nonneg (wordCorrection_nonneg _ _ _ _)
    (sum_nonneg fun j _ => increment_nonneg (hH.smul (show IsSelfAdjoint n from rfl))
      (hK.smul (show IsSelfAdjoint m from rfl)) m j)) (reversal_nonneg _ _ _)

private theorem scale_noncommute (hn : 0 < n) (hm : 0 < m) (hc : ¬ Commute H K) :
    ¬ Commute (n • H) (m • K) := by
  intro h
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ m] at h
  apply hc
  have hh := (h.smul_left (n:ℝ)⁻¹).smul_right (m:ℝ)⁻¹
  rwa [inv_smul_smul₀ (by positivity : (n:ℝ) ≠ 0),
       inv_smul_smul₀ (by positivity : (m:ℝ) ≠ 0)] at hh

theorem gain_strict (hn : 0 < n) (hm : 0 < m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hc : ¬ Commute H K) :
    StrictMono (gain H K n m) := by
  apply strictMono_nat_of_lt_succ
  intro l
  have hh := hH.smul (show IsSelfAdjoint n from rfl)
  have hk := hK.smul (show IsSelfAdjoint m from rfl)
  have hr := lt_of_le_of_ne (reversal_nonneg (n • H) (m • K) (2^(l+1)*m))
    (fun he => scale_noncommute hn hm hc
      ((reversal_zero_iff hh hk (by positivity : 0 < 2^(l+1)*m)).mp he.symm))
  unfold gain
  rw [sum_range_succ, increment]
  linarith [remainder_nonneg hh hk (2^l*m)]

theorem gain_bound (hn : 0 < n) (hl : n ≤ m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (l : ℕ) :
    (exp (n • H + m • K)).trace.re + gain H K n m l ≤
      averageTrace n m (exp H) (exp K) := by
  have h := quantitative_series hn hl hH hK (l+1)
  rw [sum_range_succ, increment] at h
  unfold gain
  linarith [remainder_nonneg (hH.smul (show IsSelfAdjoint n from rfl))
    (hK.smul (show IsSelfAdjoint m from rfl)) (2^l*m)]

theorem gain_eq_iff (hn : 0 < n) (hl : n ≤ m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (l : ℕ) :
    averageTrace n m (exp H) (exp K) = (exp (n • H + m • K)).trace.re + gain H K n m l ↔
      Commute H K := by
  constructor
  · intro he
    by_contra hc
    have hs := gain_strict hn (hn.trans_le hl) hH hK hc (Nat.lt_succ_self l)
    linarith [gain_bound hn hl hH hK (l+1)]
  · intro hc
    exact le_antisymm ((commuting H K hc n m).le.trans
      (le_add_of_nonneg_right (gain_nonneg hH hK n m l))) (gain_bound hn hl hH hK l)

theorem gain_zero_iff (hn : 0 < n) (hl : n ≤ m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (l : ℕ) :
    gain H K n m l = 0 ↔ Commute H K := by
  constructor
  · intro he
    by_contra hc
    have hm := hn.trans_le hl
    have hh := hH.smul (show IsSelfAdjoint n from rfl)
    have hk := hK.smul (show IsSelfAdjoint m from rfl)
    have hp := lt_of_le_of_ne (reversal_nonneg (n • H) (m • K) (2^l*m))
      (fun hz => scale_noncommute hn hm hc
        ((reversal_zero_iff hh hk (by positivity : 0 < 2^l*m)).mp hz.symm))
    have hs := sum_nonneg (s := range l) (fun j _ => increment_nonneg hh hk m j)
    unfold gain at he
    linarith [wordCorrection_nonneg H K n m]
  · intro hc
    have he := (gain_eq_iff hn hl hH hK l).mpr hc
    linarith [commuting H K hc n m]

def correction (H K : CMatrix d) (n m l : ℕ) :=
  if n ≤ m then gain H K n m l else gain K H m n l

theorem quantitative_all (hn : 0 < n) (hm : 0 < m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (l : ℕ) :
    0 ≤ correction H K n m l ∧
    (exp (n • H + m • K)).trace.re + correction H K n m l ≤ averageTrace n m (exp H) (exp K) ∧
    (correction H K n m l = 0 ↔ Commute H K) ∧
    (averageTrace n m (exp H) (exp K) = (exp (n • H + m • K)).trace.re +
      correction H K n m l ↔ Commute H K) := by
  unfold correction
  split
  · rename_i hl
    exact ⟨gain_nonneg hH hK n m l, gain_bound hn hl hH hK l,
      gain_zero_iff hn hl hH hK l, gain_eq_iff hn hl hH hK l⟩
  · rename_i hl
    have h := le_of_not_ge hl
    rw [exchange, add_comm (n • H)]
    exact ⟨gain_nonneg hK hH m n l, gain_bound hm h hK hH l,
      (gain_zero_iff hm h hK hH l).trans ⟨Commute.symm,Commute.symm⟩,
      (gain_eq_iff hm h hK hH l).trans ⟨Commute.symm,Commute.symm⟩⟩

#check quantitative_all
#print axioms quantitative_all
#print axioms gain_strict
end
end RefinedBMVShift
