import BivariateRoot

/-! Work with unordered tuples. This avoids choosing locally analytic
labels for the individual roots even at multiple eigenvalues. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
variable {d : ℕ} {r : ℂ → Fin d → ℂ}

def entries (v : Fin d → ℂ) := Finset.univ.val.map v

theorem entries_card (v : Fin d → ℂ) : (entries v).card = d := by
  simp only [entries, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]

theorem entries_ext {v w : Fin d → ℂ}
    (h : ∀ i : Fin d, (entries v).esymm (i.val+1) = (entries w).esymm (i.val+1)) :
    entries v = entries w := by
  have he : ((entries v).map (fun a => X - C a)).prod =
      ((entries w).map (fun a => X - C a)).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm,
      entries_card, entries_card]
    refine Finset.sum_congr rfl fun j hj => ?_
    cases j with
    | zero => simp only [entries, Finset.esymm_map_val, Finset.powersetCard_zero]; simp
    | succ j =>
      have hj' : j < d := by rw [Finset.mem_range] at hj; omega
      have hh : (entries v).esymm (j+1) = (entries w).esymm (j+1) := h ⟨j,hj'⟩
      rw [hh]
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots he

theorem entries_esymm_cont (d n : ℕ) :
    Continuous (fun v : Fin d → ℂ => (entries v).esymm n) := by
  simp only [entries, Finset.esymm_map_val]
  fun_prop

theorem VietaFamily.closed (hr : VietaFamily r) :
    IsClosed {p : ℂ × (Fin d → ℂ) | entries p.2 = entries (r p.1)} := by
  choose b hb using hr
  have he : {p : ℂ × (Fin d → ℂ) | entries p.2 = entries (r p.1)} =
      ⋂ i : Fin d, {p : ℂ × (Fin d → ℂ) | (entries p.2).esymm (i.val+1) = (b i).eval p.1} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, hb]
    exact ⟨fun h i => congrArg (fun m : Multiset ℂ => m.esymm (i.val+1)) h, entries_ext⟩
  rw [he]
  exact isClosed_iInter fun i => isClosed_eq
    ((entries_esymm_cont d _).comp continuous_snd) ((b i).continuous.comp continuous_fst)

def tupleBound (r : ℂ → Fin d → ℂ) :=
  ∀ z, ∃ R : ℝ, ∀ᶠ w in 𝓝 z, ∀ i, ‖r w i‖ ≤ R

theorem tuple_lift (hr : VietaFamily r) (hb : tupleBound r)
    {X : Type} [TopologicalSpace X] {z : X} {e : X → ℂ} (hc : Continuous e)
    {P : X → (Fin d → ℂ) → Prop}
    (h : ∀ v, entries v = entries (r (e z)) →
      ∀ᶠ p : X × (Fin d → ℂ) in 𝓝 (z,v), P p.1 p.2) :
    ∀ᶠ w in 𝓝 z, P w (r (e w)) := by
  obtain ⟨R,hR⟩ := hb (e z)
  let K : Set (Fin d → ℂ) := {v | ∀ i, v i ∈ Metric.closedBall (0:ℂ) R}
  have hk : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  have h1 : ∀ᶠ w in 𝓝 z, ∀ v ∈ K, entries v = entries (r (e w)) → P w v := by
    apply hk.eventually_forall_of_forall_eventually
    intro v _
    by_cases he : entries v = entries (r (e z))
    · filter_upwards [h v he] with p hp _
      exact hp
    · have hc' : Continuous (fun p : X × (Fin d → ℂ) => (e p.1,p.2)) := by fun_prop
      have ht := (hr.closed.preimage hc').isOpen_compl.eventually_mem (x := (z,v)) he
      filter_upwards [ht] with p hp hq
      exact (hp hq).elim
  filter_upwards [h1,(hc.tendsto z).eventually hR] with w hw hw'
  exact hw (r (e w)) (fun i => by rw [Metric.mem_closedBall, dist_zero_right]; exact hw' i) rfl

#print axioms tuple_lift
end
end RefinedBMVShift
