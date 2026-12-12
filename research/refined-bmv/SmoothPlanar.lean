import BetaTransfer

/-! The only geometric input. No binomial, hinge, word, or continuity
extension is part of this hypothesis. -/
namespace RefinedBMVShift
open MeasureTheory Set Real
noncomputable section
variable {d : ℕ} {U : Rotation d} {p : ℝ} {x V : Fin d → ℝ}

structure SmoothPlanar (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) where
  l : ℝ
  R : ℝ
  lower : 0 < l
  b : Fin d → ℝ
  fst : ∀ i, exp (x i) ∈ Icc l R
  snd : ∀ i, b i ∈ Icc l R
  ζ : Measure (ℝ × ℝ)
  finite : IsFiniteMeasure ζ
  box : boxSupport ζ l R
  lines : ∀ s : ℝ, SmoothLine ζ s (orderedPencil U p x V s) (fun i => s*exp (x i)+b i)

attribute [instance] SmoothPlanar.finite

def SmoothProjections (d : ℕ) : Prop :=
  ∀ (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ), (∀ i, 0 < V i) →
    Nonempty (SmoothPlanar U p x V)

namespace SmoothPlanar
variable (D : SmoothPlanar U p x V)

theorem b_pos (i : Fin d) : 0 < D.b i := D.lower.trans_le (D.snd i).1

theorem int_box {f : Tests} (hf : ContinuousOn f (Icc D.l D.R ×ˢ Icc D.l D.R)) :
    Integrable f D.ζ := by
  have hi := hf.integrableOn_compact (μ := D.ζ) (isCompact_Icc.prod isCompact_Icc)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
    (show ∀ᵐ z ∂D.ζ, z ∈ Icc D.l D.R ×ˢ Icc D.l D.R from D.box)] at hi

private theorem partial_deriv (t : ℝ) :
    ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ (f : ℝ → ℝ) (v : ℝ), HasDerivAt f v t → L f = v := by
  let S : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {f | DifferentiableAt ℝ f t}
      zero_mem' := differentiableAt_const _
      add_mem' := fun hf hg => DifferentiableAt.add hf hg
      smul_mem' := fun c _ hf => DifferentiableAt.const_mul hf c }
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := fun f => deriv f.val t
      map_add' := fun f g => deriv_add f.property g.property
      map_smul' := fun c f => deriv_const_mul c f.property }
  obtain ⟨A,hA⟩ := L.exists_extend
  exact ⟨A,fun f v hf => (LinearMap.congr_fun hA ⟨f,hf.differentiableAt⟩).trans hf.deriv⟩

private theorem partial_integral (μ : Measure (ℝ × ℝ)) :
    ∃ L : Functional, ∀ f : Tests, Integrable f μ → L f = ∫ z, f z ∂μ := by
  let S : Submodule ℝ Tests :=
    { carrier := {f | Integrable f μ}
      zero_mem' := integrable_zero _ _ _
      add_mem' := fun hf hg => Integrable.add hf hg
      smul_mem' := fun c _ hf => Integrable.const_mul hf c }
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ z, f.val z ∂μ
      map_add' := fun f g => integral_add f.property g.property
      map_smul' := fun c f => integral_const_mul c f.val }
  obtain ⟨A,hA⟩ := L.exists_extend
  exact ⟨A,fun f hf => LinearMap.congr_fun hA ⟨f,hf⟩⟩

def jet (f : Tests) : Tests := fun z =>
  (partial_deriv z.2).choose (fun t => (partial_deriv t).choose (fun b => f (z.1,b)))

def W : Functional where
  toFun f := (∑ i, f (exp (x i),D.b i)) + (partial_integral D.ζ).choose (jet f)
  map_add' f g := by
    have he : jet (f+g) = jet f + jet g := by
      funext z
      unfold jet
      simp only [Pi.add_apply]
      simp_rw [← Pi.add_def, map_add, ← Pi.add_def, map_add]
    simp only [he, map_add, Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    have he : jet (c • f) = c • jet f := by
      funext z
      unfold jet
      simp only [Pi.smul_apply]
      simp_rw [← Pi.smul_def, map_smul, ← Pi.smul_def, map_smul]
    simp only [he, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_add]

theorem evaluate (f g j : Tests) (h₁ : ∀ a b, HasDerivAt (fun t => f (a,t)) (g (a,b)) b)
    (h₂ : ∀ a b, HasDerivAt (fun t => g (a,t)) (j (a,b)) b)
    (hi : Integrable j D.ζ) :
    D.W f = (∑ i, f (exp (x i),D.b i)) + ∫ z, j z ∂D.ζ := by
  have he : jet f = j := by
    funext z
    unfold jet
    simp_rw [show ∀ t, (partial_deriv t).choose (fun b => f (z.1,b)) = g (z.1,t) from
      fun t => (partial_deriv t).choose_spec _ _ (h₁ _ t)]
    exact (partial_deriv z.2).choose_spec _ _ (h₂ _ _)
  change _ + (partial_integral D.ζ).choose (jet f) = _
  rw [he, (partial_integral D.ζ).choose_spec j hi]

#print axioms evaluate
end SmoothPlanar
end
end RefinedBMVShift
