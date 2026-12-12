import SeriesReality
import Mathlib.RingTheory.PowerSeries.Trunc

/-! Take traces after the formal change of basis. Descend the polynomial
trace from complex to real coefficients by truncation. -/
namespace RefinedBMVShift
open PowerSeries Finset Matrix OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B : CMatrix d}

variable {L : Fin d → PowerSeries ℝ}

theorem transport_trace (V : Matrix (Fin d) (Fin d) (PowerSeries ℂ))
    (hv : V.map constantCoeff = 1)
    (he : pencilSeries a B * V = V * diagonal (fun i => toComplexSeries (L i))) (n : ℕ) :
    ((pencilSeries a B)^n).trace = toComplexSeries (∑ i, L i^n) := by
  have hu : IsUnit V := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_constantCoeff,RingHom.map_det]
    change IsUnit (V.map constantCoeff).det
    rw [hv,det_one]
    exact isUnit_one
  obtain ⟨W,hw⟩ := hu.exists_left_inv
  have hi := mul_eq_one_comm.mp hw
  have ht := SemiconjBy.pow_right (show SemiconjBy V _ _ from he.symm) n
  unfold SemiconjBy at ht
  calc
    _ = (W*((pencilSeries a B)^n*V)).trace := by
      rw [trace_mul_comm,Matrix.mul_assoc,hi,Matrix.mul_one]
    _ = _ := by
      rw [← ht, ← Matrix.mul_assoc,hw,Matrix.one_mul, diagonal_pow,trace_diagonal,map_sum]
      simp

theorem descend_trace (q : Polynomial ℂ) (f : PowerSeries ℝ)
    (he : (q : PowerSeries ℂ) = toComplexSeries f) :
    ∃ p : Polynomial ℝ, p.map Complex.ofRealHom = q ∧ (p : PowerSeries ℝ) = f := by
  let p := trunc (q.natDegree+1) f
  have hc (n) : q.coeff n = Complex.ofRealHom (coeff n f) := by
    rw [← Polynomial.coeff_coe,he,toComplexSeries,coeff_map]
  have hp : (p : PowerSeries ℝ) = f := by
    ext n
    unfold p
    rw [Polynomial.coeff_coe,coeff_trunc]
    split
    · rfl
    · apply Complex.ofReal_injective
      change Complex.ofRealHom 0 = Complex.ofRealHom _
      rw [map_zero,← hc,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  refine ⟨p,?_,hp⟩
  ext n
  rw [Polynomial.coeff_map,← Polynomial.coeff_coe,hp,hc]

#print axioms transport_trace
end
end RefinedBMVShift
