import UpperSelect

/-! The selected spectral sum, multiplied by a polynomial and with a
polynomial subtracted, is a locally isolated algebraic branch. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
variable {d : ℕ} {r : ℂ → Fin d → ℂ}

variable {G H : ℂ[X]} {z : ℂ}

def weighted (r : ℂ → Fin d → ℂ) (G H : ℂ[X]) (z : ℂ) :=
  G.eval z * upperSum (r z) - H.eval z

theorem near_top (hr : VietaFamily r) (hb : tupleBound r)
    (hn : ∀ i, (r z i).im ≠ 0) (hg : G.eval z ≠ 0) (H : ℂ[X]) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z,weighted r G H z),
      ∀ S : Finset (Fin d), p.2 + H.eval p.1 = G.eval p.1 * ∑ i ∈ S, r p.1 i →
        S = upperSet (r p.1) := by
  apply tuple_lift hr hb continuous_fst (P := fun p : ℂ × ℂ => fun v =>
    ∀ S : Finset (Fin d), p.2 + H.eval p.1 = G.eval p.1 * ∑ i ∈ S, v i → S = upperSet v)
  intro v hv
  have hh : ∀ i, (v i).im ≠ 0 := entries_property hv (P := fun a => a.im ≠ 0) hn
  apply eventually_all.mpr
  intro S
  let b := ((z,weighted r G H z),v)
  by_cases hs : S = upperSet v
  · have he := (continuous_snd.tendsto b).eventually (stable_set hh)
    filter_upwards [he] with p hp _
    exact hs.trans hp.symm
  · let f := fun p : (ℂ × ℂ) × (Fin d → ℂ) =>
      p.1.2 + H.eval p.1.1 - G.eval p.1.1 * ∑ i ∈ S, p.2 i
    have hc : Continuous f := by unfold f; fun_prop
    have h0 : f b ≠ 0 := by
      intro e
      apply hs
      apply upper_unique hh
      rw [sum_of_entries hv]
      dsimp only [b, f, weighted] at e
      rw [sub_add_cancel, sub_eq_zero] at e
      exact mul_left_cancel₀ hg e
    filter_upwards [(hc.tendsto b).eventually (isOpen_ne.mem_nhds h0)] with p hp he
    exact (hp (sub_eq_zero.mpr he)).elim

theorem weighted_sheet (hr : VietaFamily r) (hb : tupleBound r)
    (hn : ∀ i, (r z i).im ≠ 0) (hg : G.eval z ≠ 0) (H : ℂ[X]) :
    localSheet (weighted r G H) z := by
  obtain ⟨P,hP⟩ := eliminate_sums hr G H
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (near_top hr hb hn hg H)
  refine ⟨fun y => P.map (evalRingHom y), P.natDegree, ε, hε,
    fun _ => natDegree_map_le, fun w => (specAt_cont P).comp
      (continuous_const.prodMk continuous_id), ?_, ?_⟩
  · change specAt z _ P = 0
    rw [hP]
    exact Finset.prod_eq_zero (Finset.mem_univ (upperSet (r z))) (by
      rw [weighted, sub_add_cancel, upper_eq, sub_self])
  · intro w y hw hy he
    change specAt w y P = 0 at he
    rw [hP, Finset.prod_eq_zero_iff] at he
    obtain ⟨S,_,hs⟩ := he
    have hk := h (y := (w,y)) (by rw [Prod.dist_eq, max_lt_iff]; exact
      ⟨by simpa only [dist_eq_norm] using hw, by simpa only [dist_eq_norm] using hy⟩) S
      (sub_eq_zero.mp hs)
    change S = upperSet (r w) at hk
    rw [hk, ← upper_eq, sub_eq_zero] at hs
    exact sub_eq_iff_eq_add.mpr hs.symm

#print axioms weighted_sheet
end
end RefinedBMVShift
