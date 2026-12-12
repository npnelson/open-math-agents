import SeriesVector
import OrdinarySeries

/-! Reality follows by applying conjugation to the formal eigenvector
equation. The Gram factor is a unit because the vector starts at e_j. -/
namespace RefinedBMVShift
open PowerSeries Finset Matrix OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B : CMatrix d}

def toComplexSeries := PowerSeries.map Complex.ofRealHom

theorem real_vector (hi : Function.Injective a) (hb : B.IsHermitian) (j : Fin d) :
    ∃ (v : Fin d → PowerSeries ℂ) (L : PowerSeries ℝ),
      (∀ i, constantCoeff (v i) = if i = j then 1 else 0) ∧
      constantCoeff L = a j ∧ ∀ i, (pencilSeries a B *ᵥ v) i = v i * toComplexSeries L := by
  obtain ⟨v,μ,hv,hm,he⟩ := series_vector hi B j
  let c := PowerSeries.map (starRingEnd ℂ)
  let A := pencilSeries a B
  have hA (i k : Fin d) : c (A i k) = A k i := by
    have h : starRingEnd ℂ (B i k) = B k i := hb.apply _ _
    by_cases e : i = k
    · subst i
      simp [A,pencilSeries,c,h]
    · simp [A,pencilSeries,c,h,e,Ne.symm e]
  let s := ∑ i, c (v i)*v i
  have hs : s ≠ 0 := by
    have h : constantCoeff s = 1 := by
      simp [s,c,hv,apply_ite]
      rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,hv,if_pos rfl,map_one]
    exact fun e => one_ne_zero (by rw [← h, e, map_zero])
  have hc : c μ = μ := by
    apply mul_left_cancel₀ hs
    calc
      s*c μ = ∑ i, c ((A *ᵥ v) i)*v i := by
        unfold s A
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [he,map_mul]
        ring
      _ = ∑ k, c (v k)*(A *ᵥ v) k := by
        simp only [mulVec,dotProduct,map_sum,map_mul,hA,sum_mul,mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
        ring
      _ = s*μ := by simp only [A,he,s,sum_mul,mul_assoc]
  let L : PowerSeries ℝ := mk fun k => (coeff k μ).re
  have hl : toComplexSeries L = μ := by
    ext k : 1
    have h := congrArg (coeff k) hc
    rw [toComplexSeries,coeff_map]
    unfold c at h
    rw [coeff_map] at h
    simpa [L] using Complex.conj_eq_iff_re.mp h
  refine ⟨v,L,hv,?_,by rw [hl]; exact he⟩
  simp [L,hm]

#print axioms real_vector
end
end RefinedBMVShift
