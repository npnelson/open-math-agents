import WordContinuity
import GramBox

/-! A common box with room to perturb the first levels. All word signs
pass to the limit one test at a time, including repeated first levels. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open scoped ComplexOrder
variable {d : ℕ} {a : Fin d → ℝ} {B : CMatrix d} {l R : ℝ}

def separateAt (a : Fin d → ℝ) (t : ℝ) (i : Fin d) := a i+t*(i.val:ℝ)

theorem eventually_distinct (a : Fin d → ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (separateAt a t) := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → separateAt a t i ≠ separateAt a t j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : a i = a j
    · filter_upwards [eventually_mem_nhdsWithin] with t ht hij hh
      have ht' : 0 < t := ht
      rw [separateAt, separateAt, h] at hh
      have he := mul_left_cancel₀ ht'.ne' (add_left_cancel hh)
      exact hij (Fin.ext (by exact_mod_cast he))
    · have hc : Continuous (fun t => separateAt a t i - separateAt a t j) := by unfold separateAt; fun_prop
      have hn : separateAt a 0 i - separateAt a 0 j ≠ 0 := by simpa [separateAt] using sub_ne_zero.mpr h
      have hp := (hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
        (isOpen_ne.mem_nhds hn)
      filter_upwards [hp] with t ht _
      exact sub_ne_zero.mp ht
  filter_upwards [he] with t ht
  exact fun i j e => Classical.byContradiction fun hij => ht i j hij e

theorem signs_of_distinct (ha : ∀ i, a i ∈ Ioo l R)
    (h : ∀ b : Fin d → ℝ, Function.Injective b → (∀ i, b i ∈ Ioo l R) →
      wordSigns (mixedMoment b B) l R) : wordSigns (mixedMoment a B) l R := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, separateAt a t i ∈ Ioo l R := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun t => separateAt a t i) := by unfold separateAt; fun_prop
    exact (hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (isOpen_Ioo.mem_nhds (by simpa [separateAt] using ha i))
  intro α β γ δ
  have hc := continuous_test (a := separateAt a) (B := fun _ => B)
    (l := fun _ => l) (R := fun _ => R) (by unfold separateAt; fun_prop)
    continuous_const continuous_const continuous_const α β γ δ
  have hz : separateAt a 0 = a := by funext i; simp [separateAt]
  rw [← hz]
  apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi 0) (x := 0))
  filter_upwards [he, eventually_distinct a] with t ht hs
  exact h _ hs ht α β γ δ

theorem synth_psd (U : Rotation d) (a b : Fin d → ℝ) (h : ∀ i, b i ≤ a i) :
    (synth U a - synth U b).PosSemidef := by
  have he : (diagR a - diagR b).PosSemidef := by
    rw [diagR, diagR, diagonal_sub]
    apply posSemidef_diagonal_iff.mpr
    intro i
    rw [← Complex.ofReal_sub]
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (h i),rfl⟩
  have hh := he.mul_mul_conjTranspose_same (U : CMatrix d)
  rwa [Matrix.mul_sub, Matrix.sub_mul, ← star_eq_conjTranspose] at hh

#print axioms signs_of_distinct
end
end RefinedBMVShift
