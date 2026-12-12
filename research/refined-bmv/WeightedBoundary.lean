import WeightedSheet

/-! Real roots may cross at the boundary. Only the imaginary part needs
to persist there, and the multiplier is real along that boundary. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
variable {d : ℕ} {r : ℂ → Fin d → ℂ}

variable {G H : ℂ[X]}

private theorem one_im {z : ℂ} {v : Fin d → ℂ} (i : Fin d)
    (hg : (v i).im = 0 → (G.eval z).im = 0) :
    ContinuousAt (fun p : ℂ × (Fin d → ℂ) =>
      (G.eval p.1 * upperPart (p.2 i)).im) (z,v) := by
  let a := fun p : ℂ × (Fin d → ℂ) => (p.2 i).im
  let b := fun p : ℂ × (Fin d → ℂ) => (G.eval p.1 * p.2 i).im
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := by unfold b; fun_prop
  have e : (fun p : ℂ × (Fin d → ℂ) => (G.eval p.1 * upperPart (p.2 i)).im) =
      fun p => if 0 < a p then b p else 0 := by
    funext p
    by_cases e : 0 < (p.2 i).im <;> simp [upperPart,a,b,e]
  rw [e]
  rcases lt_trichotomy (a (z,v)) 0 with h|h|h
  · apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [(ca.tendsto (z,v)).eventually (gt_mem_nhds h)] with p hp
    exact (if_neg (not_lt.mpr (le_of_lt hp))).symm
  · have he : b (z,v) = 0 := by
      change (v i).im = 0 at h
      simp [b,Complex.mul_im,h,hg h]
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (cb.continuousAt (x := (z,v))) ε hε
    refine ⟨δ,hδ,fun p hp => ?_⟩
    have hh := hd hp
    rw [he] at hh
    rw [if_neg (not_lt.mpr h.le)]
    split
    · exact hh
    · simpa using hε
  · apply cb.continuousAt.congr
    filter_upwards [(ca.tendsto (z,v)).eventually (lt_mem_nhds h)] with p hp
    exact (if_pos hp).symm

theorem weighted_cont (hr : VietaFamily r) (hb : tupleBound r)
    (hn : ∀ z : ℂ, 0 < z.im → ∀ i, (r z i).im ≠ 0)
    (hg : ∀ z : ℂ, z.im = 0 → (G.eval z).im = 0) (H : ℂ[X]) :
    ContinuousOn (fun z => (weighted r G H z).im) closedUpper := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε he
  apply tuple_lift hr hb continuous_id (P := fun w v =>
    dist (G.eval w * upperSum v - H.eval w).im (weighted r G H z).im < ε)
  intro v hv
  have hi (i : Fin d) : (v i).im = 0 → (G.eval z).im = 0 := by
    intro h
    apply hg
    exact le_antisymm (le_of_not_gt fun e =>
      entries_property hv (P := fun a => a.im ≠ 0) (hn z e) i h) hz
  have hc : ContinuousAt (fun p : ℂ × (Fin d → ℂ) =>
      (G.eval p.1 * upperSum p.2 - H.eval p.1).im) (z,v) := by
    simp only [Complex.sub_im, upperSum, Finset.mul_sum, Complex.im_sum]
    apply ContinuousAt.sub
    · exact tendsto_finsetSum _ (fun i _ => one_im i (hi i))
    · exact (Complex.continuous_im.comp (H.continuous.comp continuous_fst)).continuousAt
  have hu := Metric.tendsto_nhds.mp hc ε he
  simpa only [sum_of_entries hv, weighted, id_eq] using hu

theorem weighted_real {z : ℂ} (hg : (G.eval z).im = 0) (hh : (H.eval z).im = 0)
    (h : 0 ≤ (G.eval z).re ∨ ∀ i, (r z i).im = 0) : 0 ≤ (weighted r G H z).im := by
  simp only [weighted, Complex.sub_im, hh, sub_zero, Complex.mul_im, hg, zero_mul, add_zero,
    upperSum, Complex.im_sum]
  rcases h with h|h
  · apply mul_nonneg h (Finset.sum_nonneg fun i _ => ?_)
    unfold upperPart
    split
    · exact le_of_lt (by assumption)
    · exact le_rfl
  · simp [upperPart,h]

#print axioms weighted_cont
end
end RefinedBMVShift
