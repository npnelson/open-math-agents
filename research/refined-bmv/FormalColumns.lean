import SeriesTrace

namespace RefinedBMVShift
open PowerSeries Finset Matrix OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B : CMatrix d}

def formalColumns (a : Fin d → ℝ) (B : CMatrix d) (L : Fin d → PowerSeries ℝ)
    (V : Matrix (Fin d) (Fin d) (PowerSeries ℂ)) :=
  V.map constantCoeff = 1 ∧
  pencilSeries a B * V = V * diagonal (fun i => toComplexSeries (L i)) ∧
  ∀ i, constantCoeff (L i) = a i

theorem make_columns (hi : Function.Injective a) (hb : B.IsHermitian) :
    ∃ L V, formalColumns a B L V := by
  choose v L hv hl he using real_vector hi hb
  refine ⟨L, Matrix.of (fun i j => v j i),?_,?_,hl⟩
  · ext i j
    simp only [map_apply,of_apply,hv,one_apply]
  · ext i j : 1
    rw [mul_diagonal,Matrix.mul_apply]
    exact he j i

theorem formalColumns.ordinary {L : Fin d → PowerSeries ℝ}
    {V : Matrix (Fin d) (Fin d) (PowerSeries ℂ)}
    (h : formalColumns a B L V) : ordinarySeries (diagR a) B L := by
  intro n
  let M := (diagR a).map (Polynomial.C : ℂ →+* Polynomial ℂ) +
    (Polynomial.X : Polynomial ℂ) • B.map (Polynomial.C : ℂ →+* Polynomial ℂ)
  let q := (M^n).trace
  let c : Polynomial ℂ →+* PowerSeries ℂ := Polynomial.coeToPowerSeries.ringHom
  have hm : M.map c = pencilSeries a B := by
    ext i j : 1
    by_cases hij : i = j <;> simp [c,M,diagR,pencilSeries,hij,Polynomial.coeToPowerSeries.ringHom_apply] <;> exact mul_comm _ _
  have hq : c q = toComplexSeries (∑ i, L i^n) := by
    unfold q
    rw [AddMonoidHom.map_trace,Matrix.map_pow,hm,transport_trace V h.1 h.2.1]
  obtain ⟨p,hp,he⟩ := descend_trace q _ hq
  refine ⟨p,?_,he.symm⟩
  intro s
  let e := Polynomial.evalRingHom (Complex.ofRealHom s)
  have hs : M.map e = diagR a + s • B := by
    ext i j
    simp [M,e,Complex.real_smul]
    exact mul_comm _ _
  have ht : e q = ((diagR a + s • B)^n).trace := by
    unfold q
    rw [AddMonoidHom.map_trace,Matrix.map_pow,hs]
  rw [← ht, ← hp]
  change p.eval s = ((p.map Complex.ofRealHom).eval (Complex.ofRealHom s)).re
  rw [Polynomial.eval_map_apply]
  rfl

#print axioms formalColumns.ordinary
#print axioms make_columns
end
end RefinedBMVShift
