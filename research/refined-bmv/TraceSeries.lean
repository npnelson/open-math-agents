import LevelSeries
import PoleExpansion

/-! The trace identities of ordinary eigenvalue power series imply
every global coefficient condition for the cut table. -/
namespace RefinedBMVShift
open PowerSeries Finset OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {L : Fin d → PowerSeries ℝ} {a : Fin d → ℝ} {B : CMatrix d}

def traceSeries (a : Fin d → ℝ) (B : CMatrix d) (L : Fin d → PowerSeries ℝ) :=
  ∀ n m : ℕ, (∑ i, coeff m ((L i)^n)) =
    (n.choose m:ℝ) * averageTrace (n-m) m (diagR a) B

def seriesTable (a : Fin d → ℝ) (L : Fin d → PowerSeries ℝ) (k : ℕ) (i : Fin d) :=
  levelCoeff (L i) (a i) k

theorem series_mark (h : traceSeries a B L) (n k : ℕ) :
    (∑ i, coeff (k+1) (derivative ℝ (L i) * L i^n)) =
      (n.choose (k+1):ℝ) * averageTrace (n-(k+1)) (k+2) (diagR a) B := by
  apply mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
  rw [Finset.mul_sum]
  simp_rw [level_power]
  rw [← Finset.mul_sum, h, show n+1-(k+2) = n-(k+1) by omega]
  have e : ((k:ℝ)+2) * ((n+1).choose (k+2):ℝ) =
      ((n:ℝ)+1) * (n.choose (k+1):ℝ) := by
    have he := Nat.add_one_mul_choose_eq n (k+1)
    have ht := congrArg (fun t : ℕ => (t:ℝ)) he
    push_cast at ht
    linarith
  rw [← mul_assoc, ← mul_assoc, e]

theorem series_below (h : traceSeries a B L) (k : ℕ) (t : ℝ) :
    (∑ i, ∑ r ∈ range (k+1), seriesTable a L k i r *
      ((k.choose r:ℝ)*(a i-t)^(k-r))) = 0 := by
  have he (i : Fin d) :
      (∑ r ∈ range (k+1), seriesTable a L k i r * ((k.choose r:ℝ)*(a i-t)^(k-r))) =
      ∑ r ∈ range (k+1), coeff (k+1) (derivative ℝ (L i) * L i^r) *
        ((k.choose r:ℝ)*(0-t)^(k-r)) := by
    unfold seriesTable
    rw [← level_expand]
    simpa only [levelCoeff, map_zero, sub_zero] using level_expand (L i) 0 t k k
  simp_rw [he]
  rw [sum_comm]
  apply sum_eq_zero
  intro r hr
  rw [← sum_mul, series_mark h, Nat.choose_eq_zero_of_lt (mem_range.mp hr), Nat.cast_zero,
    zero_mul, zero_mul]

theorem series_pole_sum (h : traceSeries a B L) (hc : ∀ i, constantCoeff (L i) = a i)
    (j k : ℕ) :
    (∑ i, poleSum (a i) (seriesTable a L k i) j k) =
      ((j+k+1).choose (k+1):ℝ)*averageTrace j (k+2) (diagR a) B := by
  have he (i : Fin d) : poleSum (a i) (seriesTable a L k i) j k =
      coeff (k+1) (derivative ℝ (L i) * L i^(j+k+1)) := (level_truncated (hc i) j k).symm
  simp_rw [he]
  rw [series_mark h, show j+k+1-(k+1)=j by omega]

#print axioms series_pole_sum
#print axioms series_below
end
end RefinedBMVShift
