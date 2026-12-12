import ScaledRoot

namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}
open Bornology Finset
variable {r : ℂ → Fin d → ℂ}

theorem exists_quotient (E B : CMatrix d) : ∃ r, quotientRoots E B r := by
  have h (s : Multiset ℂ) (hs : s.card = d) : ∃ v : Fin d → ℂ, entries v = s := by
    have hl : s.toList.length = d := by simpa using hs
    clear hs
    subst d
    refine ⟨s.toList.get,?_⟩
    rw [entries, Finset.val_univ_fin, ← List.ofFn_id, Multiset.map_coe,
      List.map_ofFn,Function.comp_id,List.ofFn_get,Multiset.coe_toList]
  have g (z : ℂ) : ∃ v : Fin d → ℂ, entries v = (quotientMatrix E B z).charpoly.roots := by
    apply h
    rw [(IsAlgClosed.splits _).natDegree_eq_card_roots.symm,charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  exact Classical.axiomOfChoice g

def scaled (r : ℂ → Fin d → ℂ) (i : Fin d) (z : ℂ) := z⁻¹ * r z i

theorem far_ne : ∀ᶠ z in cobounded ℂ, z ≠ 0 := by
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with z hz
  exact norm_pos_iff.mp hz

theorem quotientRoots.product (hr : quotientRoots E B r) (z : ℂ) (hz : z ≠ 0) (x : ℂ) :
    scaledDet (RingHom.id ℂ) E B z⁻¹ x = ∏ i, (x - scaled r i z) := by
  have h : x • (1 : CMatrix d) - E.map (RingHom.id ℂ) + z⁻¹ • (E*B).map (RingHom.id ℂ) =
      z⁻¹ • (Matrix.scalar (Fin d) (z*x) - quotientMatrix E B z) := by
    ext i j
    by_cases hij : i = j <;>
      simp [quotientMatrix,Matrix.scalar_apply,hij,one_apply,-Matrix.map_mul] <;>
      field_simp <;> ring
  rw [scaledDet,h,det_smul,← Matrix.eval_charpoly,(IsAlgClosed.splits _).eval_eq_prod_roots,
    (Matrix.charpoly_monic _).leadingCoeff,one_mul,← hr z,entries,Multiset.map_map]
  change z⁻¹^Fintype.card (Fin d) * (∏ i, (z*x - r z i)) = _
  rw [← card_univ,← prod_const,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [scaled,mul_sub,inv_mul_cancel_left₀ hz]

#print axioms quotientRoots.product
end
end RefinedBMVShift
