import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! A compact moment problem with arbitrary real linear relations.
Positivity on finite sums gives well-definedness on the span, and
the constant test allows a positive extension by the Riesz theorem. -/
namespace RefinedBMVShift
open MeasureTheory
noncomputable section

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {ι : Type}

theorem positive_moments (φ : ι → C(X, ℝ)) (b : ι → ℝ)
    (one : ∃ c : ι →₀ ℝ, Finsupp.linearCombination ℝ φ c = 1)
    (positive : ∀ c : ι →₀ ℝ, 0 ≤ Finsupp.linearCombination ℝ φ c →
      0 ≤ Finsupp.linearCombination ℝ b c) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ i, (∫ x, φ i x ∂μ) = b i := by
  let A := Finsupp.linearCombination ℝ φ
  let B := Finsupp.linearCombination ℝ b
  have hmono (c d : ι →₀ ℝ) (h : A c ≤ A d) : B c ≤ B d := by
    apply sub_nonneg.mp
    rw [← map_sub]
    apply positive
    change 0 ≤ A (d-c)
    rw [map_sub]
    exact fun x => sub_nonneg.mpr (h x)
  have hs : Function.Surjective A.rangeRestrict := by
    rintro ⟨y,c,rfl⟩
    exact ⟨c,rfl⟩
  obtain ⟨S,hS⟩ := A.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  have hsec (v : A.range) : A (S v) = v.val :=
    congrArg Subtype.val (LinearMap.congr_fun hS v)
  let L : C(X,ℝ) →ₗ.[ℝ] ℝ := ⟨A.range,B.comp S⟩
  let cone : PointedCone ℝ C(X,ℝ) :=
    { carrier := {f | ∀ x : X, 0 ≤ f x}
      zero_mem' := fun _ => le_rfl
      smul_mem' := fun c _ hf x => mul_nonneg c.property (hf x)
      add_mem' := fun hf hg x => add_nonneg (hf x) (hg x) }
  have hp (v : L.domain) (hv : v.val ∈ cone) : 0 ≤ L v := by
    apply positive (S v)
    change 0 ≤ A (S v)
    rw [hsec]
    exact hv
  have hd (y : C(X,ℝ)) : ∃ v : L.domain, v.val+y ∈ cone := by
    obtain ⟨c,hc⟩ := one
    have h₁ : (1 : C(X,ℝ)) ∈ A.range := ⟨c,hc⟩
    refine ⟨⟨‖y‖ • (1 : C(X,ℝ)), A.range.smul_mem _ h₁⟩,
      ?_⟩
    intro x
    change (0:ℝ) ≤ ‖y‖ * 1 + y x
    have hx := y.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at hx
    linarith [neg_le_abs (y x)]
  obtain ⟨G,hG,hpos⟩ := riesz_extension cone L hp hd
  have hval (c : ι →₀ ℝ) : G (A c) = B c := by
    have h : A (S (A.rangeRestrict c)) = A c := hsec _
    exact (hG (A.rangeRestrict c)).trans
      (le_antisymm (hmono _ _ h.le) (hmono _ _ h.ge))
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun f => G f.toContinuousMap
      map_add' := fun f g => map_add G f.toContinuousMap g.toContinuousMap
      map_smul' := fun c f => map_smul G c f.toContinuousMap
      monotone' := by
        intro f g h
        change G f.toContinuousMap ≤ G g.toContinuousMap
        rw [← sub_nonneg, ← map_sub]
        exact hpos _ (fun x => sub_nonneg.mpr (h x)) }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun i => ?_⟩
  let f : CompactlySupportedContinuousMap X ℝ :=
    { toFun := φ i
      hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
  have he : G (φ i) = b i := by
    simpa only [A,B,Finsupp.linearCombination_single, one_smul] using hval (Finsupp.single i 1)
  exact (RealRMK.integral_rieszMeasure Λ f).trans he

#print axioms positive_moments
end
end RefinedBMVShift
