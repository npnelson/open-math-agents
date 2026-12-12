import PinchingLaw

/-! Algebraic extensions of differentiation and integration. Only their
values on twice differentiable functions and integrable tests are used. -/
namespace RefinedBMVShift
open MeasureTheory
noncomputable section

private def diffAtSpace (b : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | DifferentiableAt ℝ f b}
  zero_mem' := differentiableAt_const _
  add_mem' := fun {_ _} hf hg => DifferentiableAt.add hf hg
  smul_mem' := fun c _ hf => DifferentiableAt.const_smul hf c

private def derivOn (b : ℝ) : diffAtSpace b →ₗ[ℝ] ℝ where
  toFun f := deriv f.val b
  map_add' f g := deriv_add f.property g.property
  map_smul' c f := by
    change deriv (fun x => c * f.val x) b = c * deriv f.val b
    exact deriv_const_mul c f.property

private def derivExt (b : ℝ) := (derivOn b).exists_extend.choose

private theorem derivExt_apply {f : ℝ → ℝ} {b v : ℝ} (h : HasDerivAt f v b) :
    derivExt b f = v := by
  let g : diffAtSpace b := ⟨f,h.differentiableAt⟩
  have hh := LinearMap.congr_fun (derivOn b).exists_extend.choose_spec g
  exact hh.trans h.deriv

private def partialB : Tests →ₗ[ℝ] Tests where
  toFun f z := derivExt z.2 (fun b => f (z.1,b))
  map_add' f g := by
    ext z
    exact map_add (derivExt z.2) (fun b => f (z.1,b)) (fun b => g (z.1,b))
  map_smul' c f := by
    ext z
    exact map_smul (derivExt z.2) c (fun b => f (z.1,b))

def secondB := partialB.comp partialB

theorem secondB_deriv {f : Tests} {g : Tests}
    (h : ∀ a b, HasDerivAt (fun t => f (a,t)) (g (a,b)) b)
    {z : ℝ × ℝ} {v : ℝ} (h' : HasDerivAt (fun t => g (z.1,t)) v z.2) :
    secondB f z = v := by
  have he : partialB f = g := by
    ext z
    exact derivExt_apply (h z.1 z.2)
  rw [secondB, LinearMap.comp_apply, he]
  exact derivExt_apply h'

private def integrableSpace (ζ : Measure (ℝ × ℝ)) : Submodule ℝ Tests where
  carrier := {g | Integrable g ζ}
  zero_mem' := integrable_zero _ _ _
  add_mem' := fun {_ _} hf hg => Integrable.add hf hg
  smul_mem' := fun c _ hf => Integrable.smul c hf

private def integralOn (ζ : Measure (ℝ × ℝ)) : integrableSpace ζ →ₗ[ℝ] ℝ where
  toFun g := ∫ z, g.val z ∂ζ
  map_add' f g := integral_add f.property g.property
  map_smul' c _ := integral_const_mul c _

private def integralExt (ζ : Measure (ℝ × ℝ)) := (integralOn ζ).exists_extend.choose

variable {d : ℕ}

def planarW (a b : Fin d → ℝ) (ζ : Measure (ℝ × ℝ)) : Functional :=
  (∑ i, LinearMap.proj (R := ℝ) (φ := fun _ : ℝ × ℝ => ℝ) (a i,b i)) +
    (integralExt ζ).comp secondB

theorem planarW_apply (a b : Fin d → ℝ) (ζ : Measure (ℝ × ℝ)) (f g : Tests)
    (he : ∀ z, secondB f z = g z) (hi : Integrable g ζ) :
    planarW a b ζ f = (∑ i, f (a i,b i)) + ∫ z, g z ∂ζ := by
  rw [planarW, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, funext he]
  exact congrArg ((∑ i, f (a i,b i)) + ·)
    (LinearMap.congr_fun (integralOn ζ).exists_extend.choose_spec (⟨g,hi⟩ : integrableSpace ζ))

#print axioms planarW_apply
end
end RefinedBMVShift
