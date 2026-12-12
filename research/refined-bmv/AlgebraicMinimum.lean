import RootBarrier

/-! A half-plane minimum principle from the fundamental theorem of algebra.
A branch is specified by a locally isolated graph, with a bounded degree
polynomial in the *input* for each fixed output. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section

def closedUpper : Set ℂ := {z | 0 ≤ z.im}

def localSheet (f : ℂ → ℂ) (z : ℂ) :=
  ∃ (p : ℂ → ℂ[X]) (N : ℕ) (r : ℝ), 0 < r ∧
    (∀ y, (p y).natDegree ≤ N) ∧ (∀ w, Continuous (fun y => (p y).eval w)) ∧
    (p (f z)).eval z = 0 ∧
    ∀ w y, ‖w-z‖ < r → ‖y-f z‖ < r → (p y).eval w = 0 → f w = y

theorem localSheet.propagate {f : ℂ → ℂ} {z : ℂ} (h : localSheet f z)
    (hz : 0 < z.im) (hmin : ∀ w : ℂ, 0 < w.im → (f z).im ≤ (f w).im) :
    ∃ w : ℂ, z.im < w.im ∧ f w = f z := by
  obtain ⟨p,N,r,hr,hn,hc,h0,hu⟩ := h
  let t := min r z.im / 2
  have ht : 0 < t := by unfold t; positivity
  have htr : t < r := by unfold t; linarith [min_le_left r z.im]
  have htz : t < z.im := by unfold t; linarith [min_le_right r z.im]
  let w := z + (t:ℂ)*Complex.I
  have hw : ‖w-z‖ = t := by simp [w, abs_of_pos ht]
  refine ⟨w, by simp [w,ht], hu w _ (hw ▸ htr) (by simpa) ?_⟩
  by_contra hne
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (root_persists p hn hc h0 hne)
  let s := min r δ / 2
  have hs : 0 < s := by unfold s; positivity
  let y := f z - (s:ℂ)*Complex.I
  have hy : ‖y-f z‖ = s := by simp [y, abs_of_pos hs]
  obtain ⟨a,ha,hp⟩ := hd (y := y) (by
    rw [dist_eq_norm, hy]; unfold s; linarith [min_le_right r δ])
  rw [hw] at ha
  have ha' : 0 < a.im := by
    have h' := Complex.im_le_norm (z-a)
    rw [Complex.sub_im] at h'
    linarith
  have he := hu a y (by rw [norm_sub_rev]; exact ha.trans htr)
    (by rw [hy]; unfold s; linarith [min_le_left r δ]) hp
  have hbad := hmin a ha'
  rw [he] at hbad
  simp [y] at hbad
  linarith

theorem algebraic_minimum {f : ℂ → ℂ} (hf : ∀ z : ℂ, 0 < z.im → localSheet f z)
    (hc : ContinuousOn (fun z => (f z).im) closedUpper)
    (hb : ∀ z : ℂ, z.im = 0 → 0 ≤ (f z).im)
    (hinf : ∀ b : ℝ, b < 0 → ∃ R : ℝ, ∀ z ∈ closedUpper, R < ‖z‖ → b < (f z).im)
    (z : ℂ) (hz : z ∈ closedUpper) : 0 ≤ (f z).im := by
  by_contra! h
  obtain ⟨R,hR⟩ := hinf _ h
  have hu : IsClosed closedUpper := isClosed_le continuous_const Complex.continuous_im
  let g := fun w => (f w).im
  let K := closedUpper ∩ g ⁻¹' Iic (g z)
  have hk : IsCompact K := by
    apply (isCompact_closedBall (0:ℂ) R).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed hu isClosed_Iic)
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt (fun e => (hR w hw.1 e).not_ge hw.2)
  obtain ⟨u,hu',hm⟩ := hk.exists_isMinOn ⟨z,hz,le_refl (g z)⟩ (hc.mono inter_subset_left)
  have hmin (w : ℂ) (hw : w ∈ closedUpper) : g u ≤ g w := by
    rcases le_total (g w) (g z) with hw'|hw'
    · exact hm (show w ∈ K from ⟨hw,hw'⟩)
    · exact le_trans (show g u ≤ g z from hu'.2) hw'
  let L := closedUpper ∩ g ⁻¹' {g u}
  have hl : IsCompact L := by
    apply hk.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hu isClosed_singleton)
    intro w hw
    exact ⟨hw.1, (show g w = g u from hw.2).le.trans hu'.2⟩
  obtain ⟨a,ha,hmax⟩ := hl.exists_isMaxOn ⟨u,hu'.1,rfl⟩ Complex.continuous_im.continuousOn
  have he : g a = g u := ha.2
  have ha' : 0 < a.im := lt_of_le_of_ne ha.1 (fun e =>
    ((he.le.trans (hmin z hz)).trans_lt h).not_ge (hb a e.symm))
  obtain ⟨w,hw,hw'⟩ := (hf a ha').propagate ha' (fun w e => he.le.trans (hmin w e.le))
  exact hw.not_ge (hmax (show w ∈ L from ⟨(ha'.trans hw).le,
    (show g w = g a from congrArg Complex.im hw').trans he⟩))

#print axioms algebraic_minimum
end
end RefinedBMVShift
