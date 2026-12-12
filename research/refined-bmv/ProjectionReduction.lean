import ProjectedQuadratic

/-! The remaining inputs are an ordinary positive projection including its
measure, and the integral for the lower test. There is no quadratic rule
in this interface. The change of basis at the base input is proved here. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Real MeasureTheory Set
noncomputable section
variable {d : ℕ} {H K : CMatrix d} {p : ℝ}

theorem frame_projection (F : Frame H K p) {W : Functional}
    (hw : PositiveProjection W F.x (secondMatrix F.U p F.x (fun i => exp (F.y i)))) :
    projects W (NormedSpace.exp H) (NormedSpace.exp K) := by
  intro t n
  rw [hw.lines.projects_base]
  let g := Unitary.conjStarAlgAut ℝ (CMatrix d) (star F.V)
  have he (M : CMatrix d) : g M = star (F.V : CMatrix d) * M * (F.V : CMatrix d) :=
    Unitary.conjStarAlgAut_star_apply _ _
  have ha : g (NormedSpace.exp H) = firstMatrix F.x := by
    rw [he]
    simpa [firstMatrix] using F.basis 1
  have hb : g (NormedSpace.exp K) = secondMatrix F.U p F.x (fun i => exp (F.y i)) := by
    rw [he]
    exact F.product
  rw [← ha, ← hb, ← map_smul, ← map_add, ← map_pow, he, Matrix.trace_mul_cycle,
    show (F.V : CMatrix d) * star (F.V : CMatrix d) = 1 from F.V.property.2, Matrix.one_mul]

structure ProjectionInputs (F : Frame H K p) where
  R : ℝ
  radius : 0 ≤ R
  bound : ∀ i, exp (F.y i) ≤ R
  kernel : LowerKernel (Fin d)
  W : (Fin d → ℝ) → Functional
  σ : (Fin d → ℝ) → Measure (ℝ × ℝ)
  finite : ∀ V, IsFiniteMeasure (σ V)
  support : ∀ᵐ z ∂(σ (fun i => exp (F.y i))), threshold p z ∈ Icc 0 R
  positive : ∀ᵐ z ∂(σ (fun i => exp (F.y i))), 0 < z.1
  monomial : ∀ (j k : ℕ), 2 ≤ k →
    W (fun i => exp (F.y i)) (mon j k) = (k:ℝ)*((k:ℝ)-1)/2 *
      ∫ z, z.1^j * z.2^(k-2) / factor p z.1 ∂(σ (fun i => exp (F.y i)))
  ordinary : ∀ V, (∀ i, 0 < V i) → V ≤ (fun i => exp (F.y i)) →
    PositiveProjection (W V) F.x (secondMatrix F.U p F.x V)
  tests : ∀ (u : ℝ) (V : Fin d → ℝ), 0 ≤ u → u ≤ R → (∀ i, 0 < V i) →
    V ≤ (fun i => exp (F.y i)) →
    W V (upperTest p u) = (σ V).real (threshold p ⁻¹' Ici u) ∧
    W V (lowerTest p u) = lo kernel.K (kernel.pencil V) u

def ProjectionInputs.toPlanar {F : Frame H K p} (D : ProjectionInputs F) : PlanarInputs F where
  R := D.R
  radius := D.radius
  bound := D.bound
  kernel := D.kernel
  W := D.W
  σ := D.σ
  finite := D.finite
  support := D.support
  base := ⟨frame_projection F (D.ordinary _ (fun i => exp_pos (F.y i)) le_rfl),
    D.positive, D.monomial⟩
  tests u V hu hr hv h := by
    obtain ⟨up,lo⟩ := D.tests u V hu hr hv h
    exact ⟨up,lo,projected_quadratic (D.ordinary V hv h)⟩

def ProjectionExistence (d : ℕ) : Prop :=
  ∀ (H K : CMatrix d), H.IsHermitian → K.IsHermitian →
    ∀ (p : ℝ), -1 < p → p ≤ 1 → ∀ F : Frame H K p, Nonempty (ProjectionInputs F)

theorem planar_of_projection (h : ProjectionExistence d) : PlanarExistence d := by
  intro H K hH hK p hp hp' F
  exact (h H K hH hK p hp hp' F).map ProjectionInputs.toPlanar

theorem general_of_projection (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian) (h : ProjectionExistence d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_planar d n m hd hn hm H K hH hK (planar_of_projection h)

#check general_of_projection
#print axioms general_of_projection
end
end RefinedBMVShift
