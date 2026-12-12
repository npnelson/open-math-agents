import TraceSeries

/-! Lagrange inversion identifies the cut table with the coefficient of
the selected quotient roots. The negative sign comes from reversion. -/
namespace RefinedBMVShift
open PowerSeries Finset OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {L : Fin d → PowerSeries ℝ} {a : Fin d → ℝ} {B : CMatrix d}

variable {t : ℝ} {h g : Fin d → PowerSeries ℝ}

def reciprocalData (L h g : Fin d → PowerSeries ℝ) (t : ℝ) :=
  ∀ i, h i*g i = 1 ∧ subst (X*h i) (L i-C t) = h i

theorem piece_from_series (he : reciprocalData L h g t) (ht : 0 < t)
    (i : Fin d) (k : ℕ) :
    cutPiece (a i) (seriesTable a L k i) k t =
      -((k:ℝ)+2)*(if t ≤ a i then coeff (k+2) (g i) else 0) := by
  unfold cutPiece
  by_cases hn : t ≤ a i
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 (a i) from ⟨ht,hn⟩), if_pos hn]
    unfold seriesTable
    rw [← level_expand, level_reciprocal t (he i).1 (he i).2]
  · rw [Set.indicator_of_notMem (show t ∉ Set.Ioc 0 (a i) from fun e => hn e.2),
      if_neg hn, mul_zero]

theorem table_from_series (he : reciprocalData L h g t) (ht : 0 < t) (ha : ∀ i, a i ≠ t) :
    cutTable a (seriesTable a L) t = fun k =>
      -(∑ i, if t < a i then coeff (k+2) (g i) else 0) := by
  funext k
  have hh (i : Fin d) : t ≤ a i ↔ t < a i := ⟨fun e => lt_of_le_of_ne e (ha i).symm, le_of_lt⟩
  simp only [cutTable, piece_from_series he ht, hh, ← Finset.mul_sum]
  field_simp

#print axioms table_from_series
end
end RefinedBMVShift
