import RootError

/-! Matching by nearest constant term works simultaneously for all
sufficiently large arguments. Away from infinity any ordering suffices. -/
namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}
open Bornology Finset
variable {r : ℂ → Fin d → ℂ}

variable {f : Fin d → PowerSeries ℂ}

theorem order_roots (hf : ∀ i, scaledDet C E B X (f i) = 0)
    (hi : Function.Injective (fun i => constantCoeff (f i))) :
    ∃ r, quotientRoots E B r ∧
      ∀ i, Tendsto (scaled r i) (cobounded ℂ) (𝓝 (constantCoeff (f i))) := by
  classical
  obtain ⟨s,hs⟩ := exists_quotient E B
  have hx (i : Fin d) (z : ℂ) : ∃ k, ∀ j,
      ‖constantCoeff (f i) - scaled s k z‖ ≤ ‖constantCoeff (f i) - scaled s j z‖ := by
    obtain ⟨k,_,hk⟩ := exists_min_image univ
      (fun k => ‖constantCoeff (f i) - scaled s k z‖) ⟨i,mem_univ _⟩
    exact ⟨k,fun j => hk j (mem_univ _)⟩
  choose p hp using hx
  have ht (i) := closest_limit hs (hf i) (p i) (hp i)
  have hu : ∀ᶠ z in cobounded ℂ, Function.Injective (fun i => p i z) := by
    suffices h : ∀ᶠ z in cobounded ℂ, ∀ i j, p i z = p j z → i = j from
      h.mono fun _ hz _ _ => hz _ _
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ => he
    filter_upwards [((ht i).sub (ht j)).eventually
      (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds
        (show constantCoeff (f i) - constantCoeff (f j) ≠ 0 from sub_ne_zero.mpr (hi.ne he)))]
      with z hz
    intro h
    exact False.elim (hz (by simp [h]))
  let u (z) : Equiv.Perm (Fin d) :=
    if h : Function.Injective (fun i => p i z) then
      Equiv.ofBijective _ ⟨h,Finite.surjective_of_injective h⟩
    else Equiv.refl _
  refine ⟨fun z i => s z (u z i),?_,?_⟩
  · intro z
    rw [← hs z,entries,entries]
    have he := congrArg (Multiset.map (s z)) (Multiset.map_univ_val_equiv (u z))
    rw [Multiset.map_map] at he
    exact he
  intro i
  apply (ht i).congr'
  filter_upwards [hu] with z hz
  simp only [scaled,u,dif_pos hz]
  rfl

#print axioms order_roots
end
end RefinedBMVShift
