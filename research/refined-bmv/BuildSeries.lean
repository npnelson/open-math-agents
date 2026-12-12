import SimpleSeries
import QuotientSeries
import UpperLimit
import OrderRoots
import MatchRoot
import TaylorTail

/-! Assemble the local expansions with their uniform tails, using
only distinctness of the first spectrum and definiteness of the second. -/
namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}
open Bornology Finset
variable {r : ℂ → Fin d → ℂ}

open scoped ComplexOrder

theorem simple_series (d : ℕ) : SimpleSeries d := by
  intro a B hi _ hb
  obtain ⟨L,V,hv⟩ := make_columns hi hb.1
  refine ⟨L,hv.2.2,hv.ordinary,?_⟩
  intro t _ ha
  have hu (i) : constantCoeff (L i-C t) ≠ 0 := by
    rw [map_sub,hv.2.2,constantCoeff_C]
    exact sub_ne_zero.mpr (ha i)
  choose h g hg hh hc he using fun i => make_reciprocal _ (hu i)
  let f := fun i => toComplexSeries (g i)
  have hf (i) : scaledDet C (inverseCut a t) B X (f i) = 0 :=
    hv.quotient i ha (hg i) (hh i)
  have hs (i) : constantCoeff (f i) = (↑((a i-t)⁻¹):ℂ) := by
    unfold f toComplexSeries
    rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,he,
      map_sub,hv.2.2,constantCoeff_C]
    rfl
  have hj : Function.Injective (fun i => constantCoeff (f i)) := by
    intro i j hij
    change constantCoeff (f i) = constantCoeff (f j) at hij
    rw [hs,hs] at hij
    exact hi (sub_left_inj.mp (inv_injective (Complex.ofReal_injective hij)))
  obtain ⟨r,hr,ht⟩ := order_roots hf hj
  refine ⟨r,h,g,hr,fun i => ⟨hg i,hh i⟩,upper_limit hb ha hr ?_,?_⟩
  · intro i
    rw [← hs i]
    exact ht i
  · intro i
    exact tail_of_match (match_limit hr hf hj ht i)

#print axioms simple_series
end
end RefinedBMVShift
