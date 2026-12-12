import TraceStep

/-! Elementary singular-value factorization and trace powers for invertible
square matrices. s indexes the logarithms of the singular values. -/

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Real
open scoped ComplexOrder
noncomputable section
variable {d : ℕ}

def scales (s : Fin d → ℝ) := diagR (fun i => exp (s i))
def mass (q : ℝ) (s : Fin d → ℝ) := ∑ i, exp (2*q*s i)

theorem scales_star (s : Fin d → ℝ) : star (scales s) = scales s := by
  rw [star_eq_conjTranspose]
  simp [scales, diagR, -Complex.ofReal_exp]

theorem scales_mul (s t : Fin d → ℝ) :
    scales s * scales t = scales (fun i => s i + t i) := by
  unfold scales diagR
  rw [diagonal_mul_diagonal]
  simp only [exp_add, Complex.ofReal_mul]

theorem scales_inv (s : Fin d → ℝ) : scales (-s) * scales s = 1 := by
  rw [scales_mul]
  simp [scales, diagR]

theorem scales_unit (s : Fin d → ℝ) : IsUnit (scales s) :=
  ⟨⟨_,_,mul_eq_one_comm.mp (scales_inv s),scales_inv s⟩,rfl⟩

theorem svd {A : CMatrix d} (h : IsUnit A) :
    ∃ (U V : Rotation d) (s : Fin d → ℝ),
      A = (U : CMatrix d) * scales s * (V : CMatrix d) := by
  have hp : (star A * A).PosDef :=
    PosDef.conjTranspose_mul_self A (mulVec_injective_iff_isUnit.mpr h)
  let V : CMatrix d := hp.1.eigenvectorUnitary
  let s := fun i => log (hp.1.eigenvalues i) / 2
  have hv : V * star V = 1 := hp.1.eigenvectorUnitary.property.2
  have hd : star V * (star A * A) * V = scales s * scales s := by
    have he := hp.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at he
    rw [scales_mul]
    have hh (i) : exp (s i+s i) = hp.1.eigenvalues i := by
      rw [show s i + s i = log (hp.1.eigenvalues i) by unfold s; ring,
        exp_log (hp.eigenvalues_pos i)]
    simp only [scales, hh]
    exact he
  let U := A * V * scales (-s)
  have hu : star U * U = 1 := by
    unfold U
    rw [star_mul, star_mul, scales_star]
    calc
      _ = scales (-s) * (star V * (star A * A) * V) * scales (-s) := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hd, ← Matrix.mul_assoc, scales_inv, Matrix.one_mul, mul_eq_one_comm.mp (scales_inv s)]
  refine ⟨⟨U,hu,mul_eq_one_comm.mp hu⟩, star hp.1.eigenvectorUnitary, s, ?_⟩
  change A = (A * V * scales (-s)) * scales s * star V
  rw [Matrix.mul_assoc (A*V), scales_inv, Matrix.mul_one, Matrix.mul_assoc, hv, Matrix.mul_one]

theorem mass_trace (U V : Rotation d) (s : Fin d → ℝ) (q : ℕ) :
    let A := (U : CMatrix d) * scales s * (V : CMatrix d)
    ((star A * A)^q).trace.re = mass q s := by
  let g := Unitary.conjStarAlgAut ℂ (CMatrix d) (star V)
  have hv : (V : CMatrix d) * star (V : CMatrix d) = 1 := V.property.2
  have hg (M : CMatrix d) : g M = star (V : CMatrix d) * M * (V : CMatrix d) :=
    Unitary.conjStarAlgAut_star_apply _ _
  have ht (M : CMatrix d) : (g M).trace = M.trace := by
    rw [hg, Matrix.trace_mul_cycle, hv, Matrix.one_mul]
  let A := (U : CMatrix d) * scales s * (V : CMatrix d)
  have he : star A * A = g (scales s * scales s) := by
    unfold A
    rw [star_mul, star_mul, scales_star, hg]
    have hu : star (U : CMatrix d) * (U : CMatrix d) = 1 := U.property.1
    calc
      _ = star (V : CMatrix d) * (scales s * (star (U : CMatrix d) * (U : CMatrix d)) *
          scales s) * (V : CMatrix d) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.mul_one]
  change ((star A * A)^q).trace.re = _
  rw [he, ← map_pow, ht, scales_mul]
  unfold scales diagR mass
  rw [diagonal_pow, trace_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.pow_apply]
  rw [← Complex.ofReal_pow, Complex.ofReal_re, ← exp_nat_mul]
  congr 1
  ring

#print axioms mass_trace
#print axioms svd
end
end RefinedBMVShift
