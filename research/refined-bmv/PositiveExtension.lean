import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Algebra.Module.Projective
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! A compact moment problem in dual form. The input is just an
inequality on finite linear combinations of the prescribed functions.
Relations between those functions need no separate consistency check. -/
namespace RefinedBMVShift
open MeasureTheory Set CompactlySupported CompactlySupportedContinuousMap
noncomputable section

theorem positive_extension {X ι : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (v : ι → X → ℝ) (hv : ∀ i, Continuous (v i))
    (unit : ∃ i, ∀ x, v i x = 1) (w : ι → ℝ)
    (hp : ∀ c : ι →₀ ℝ, (∀ x, 0 ≤ ∑ i ∈ c.support, c i * v i x) →
      0 ≤ ∑ i ∈ c.support, c i * w i) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ i, (∫ x, v i x ∂μ) = w i := by
  let V : ι → C_c(X, ℝ) := fun i => ⟨⟨v i,hv i⟩, HasCompactSupport.of_compactSpace _⟩
  let A := Finsupp.linearCombination ℝ V
  let B := Finsupp.linearCombination ℝ w
  have hpos (c : ι →₀ ℝ) (h : 0 ≤ A c) : 0 ≤ B c := by
    change 0 ≤ ∑ i ∈ c.support, c i • w i
    apply hp
    intro x
    have hx : 0 ≤ A c x := h x
    change 0 ≤ (∑ i ∈ c.support, c i • V i) x at hx
    simp only [CompactlySupportedContinuousMap.sum_apply, CompactlySupportedContinuousMap.smul_apply,
      smul_eq_mul] at hx
    exact hx
  let : Module.Projective ℝ A.range := Module.Projective.of_basis (Module.Basis.ofVectorSpace ℝ A.range)
  obtain ⟨S,hS⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hsec (z : A.range) : A (S z) = z.val := congrArg Subtype.val (LinearMap.congr_fun hS z)
  have hB (c : ι →₀ ℝ) : B (S (A.rangeRestrict c)) = B c := by
    have he : A (S (A.rangeRestrict c)) = A c := hsec _
    apply le_antisymm
    · rw [← sub_nonneg, ← map_sub]
      exact hpos _ (by rw [map_sub, he, sub_self])
    · rw [← sub_nonneg, ← map_sub]
      exact hpos _ (by rw [map_sub, he, sub_self])
  let cone : PointedCone ℝ C_c(X, ℝ) :=
    { carrier := {f | 0 ≤ f}
      zero_mem' := show (0 : C_c(X, ℝ)) ≤ 0 from le_rfl
      add_mem' := by
        intro f g hf hg
        change 0 ≤ f + g
        change 0 ≤ f at hf
        change 0 ≤ g at hg
        exact add_nonneg hf hg
      smul_mem' := by
        intro r f hf
        change 0 ≤ f at hf
        change 0 ≤ (r.val : ℝ) • f
        intro x
        change 0 ≤ r.val * f x
        exact mul_nonneg r.property (hf x) }
  let P : C_c(X, ℝ) →ₗ.[ℝ] ℝ := ⟨A.range,B.comp S⟩
  have nonneg : ∀ z : P.domain, z.val ∈ cone → 0 ≤ P z :=
    fun z hz => hpos (S z) (by rw [hsec]; exact hz)
  have full : ∀ y, ∃ z : P.domain, z.val + y ∈ cone := by
    intro y
    obtain ⟨i,hi⟩ := unit
    obtain ⟨m,hm⟩ := isCompact_univ.bddBelow_image (map_continuous y).continuousOn
    refine ⟨A.rangeRestrict (Finsupp.single i (-m)), ?_⟩
    change 0 ≤ (Finsupp.linearCombination ℝ V) (Finsupp.single i (-m)) + y
    rw [Finsupp.linearCombination_single]
    intro x
    change 0 ≤ -m * v i x + y x
    rw [hi, mul_one, neg_add_eq_sub]
    exact sub_nonneg.mpr (hm (mem_image_of_mem _ (mem_univ x)))
  obtain ⟨L,hL,hl⟩ := riesz_extension cone P nonneg full
  have hm : Monotone L := by
    intro f g hfg
    rw [← sub_nonneg, ← map_sub]
    exact hl _ (sub_nonneg.mpr hfg)
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := ⟨L,hm⟩
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun i => ?_⟩
  have hi (c : ι →₀ ℝ) : L (A c) = B c := (hL (A.rangeRestrict c)).trans (hB c)
  change (∫ x, V i x ∂RealRMK.rieszMeasure Λ) = _
  rw [RealRMK.integral_rieszMeasure]
  change L (V i) = _
  simpa only [A,B,Finsupp.linearCombination_single,one_smul] using hi (Finsupp.single i 1)

#print axioms positive_extension
end
end RefinedBMVShift
