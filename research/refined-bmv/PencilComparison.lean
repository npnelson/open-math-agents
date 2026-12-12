import LayerMeasure

/-! The real-integral interface. For fixed H, U and r, W varies over
positive eigenvalues of C in the basis U. pencil W s lists the ordered
eigenvalues of sA + T^(1/2) U diag(W) U* T^(1/2). A common kernel K
represents the scalar lower hinge. These analytic data still have to be
constructed. This file proves the order argument from the data. -/

namespace RefinedBMVShift
open MeasureTheory Set Real
noncomputable section
variable {ι : Type} [Fintype ι]

def pencilSum (K : ℝ → ℝ → ℝ → ℝ) (e : ℝ → ι → ℝ) (u s : ℝ) :=
  ∑ i, 2 * ∫ t in Ioi (e s i), K u s t

def lo (K : ℝ → ℝ → ℝ → ℝ) (e : ℝ → ι → ℝ) (u : ℝ) :=
  ∫ s in Ioi (0:ℝ), pencilSum K e u s

structure LowerKernel (ι : Type) [Fintype ι] where
  K : ℝ → ℝ → ℝ → ℝ
  pencil : (ι → ℝ) → ℝ → ι → ℝ
  pos : ∀ u s t, 0 ≤ u → 0 < s → 0 ≤ K u s t
  zero : ∀ s t, K 0 s t = 0
  ordered : ∀ (V W : ι → ℝ), (∀ i, 0 < V i) → V ≤ W → ∀ s, 0 < s → ∀ i, pencil V s i ≤ pencil W s i
  innerInt : ∀ u s w, 0 ≤ u → 0 < s → IntegrableOn (K u s) (Ioi w) volume
  outerInt : ∀ u (W : ι → ℝ), 0 ≤ u → (∀ i, 0 < W i) → IntegrableOn (pencilSum K (pencil W) u) (Ioi 0) volume

structure PencilData (U : ι → ι → ℂ) (D : ι → ι → ℝ) (y : ι → ℝ) (R : ℝ)
    extends LowerKernel ι where
  radius : 0 ≤ R
  bound : ∀ i, exp (y i) ≤ R
  μ : (ι → ℝ) → Measure ℝ
  finite : ∀ W, IsFiniteMeasure (μ W)
  support : ∀ᵐ z ∂(μ (fun i => exp (y i))), z ∈ Icc 0 R
  split : ∀ u (W : ι → ℝ), 0 ≤ u → u ≤ R → (∀ i, 0 < W i) → W ≤ (fun i => exp (y i)) →
    tail (μ W) u + lo K (pencil W) u = entryForm U D (fun i => W i-u)

variable {U : ι → ι → ℂ} {D : ι → ι → ℝ} {y : ι → ℝ} {R : ℝ}

theorem LowerKernel.mono (P : LowerKernel ι) (u : ℝ) (hu : 0 ≤ u)
    (V W : ι → ℝ) (hv : ∀ i, 0 < V i) (h : V ≤ W) :
    lo P.K (P.pencil W) u ≤ lo P.K (P.pencil V) u := by
  apply setIntegral_mono_on (P.outerInt u W hu (fun i => (hv i).trans_le (h i)))
    (P.outerInt u V hu hv) measurableSet_Ioi
  intro s hs
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact setIntegral_mono_set (P.innerInt u s _ hu hs)
    (Filter.Eventually.of_forall fun t => P.pos u s t hu hs)
    (Filter.Eventually.of_forall fun _ ht => Ioi_subset_Ioi (P.ordered V W hv h s hs i) ht)

theorem lower_mono (P : PencilData U D y R) (u : ℝ) (hu : 0 ≤ u)
    (V W : ι → ℝ) (hv : ∀ i, 0 < V i) (h : V ≤ W) :
    lo P.K (P.pencil W) u ≤ lo P.K (P.pencil V) u :=
  P.toLowerKernel.mono u hu V W hv h

theorem entry_neg (U : ι → ι → ℂ) (D : ι → ι → ℝ) (v : ι → ℝ) :
    entryForm U D (fun i => -v i) = entryForm U D v := by
  rw [← entry_eq, ← entry_eq]
  simp only [neg_mul_neg]

/-- The lower tail at the original input is bounded by the clipped form.
For u=0 no singular clipped matrix is needed. -/
theorem lower_clip (P : PencilData U D y R) (u : ℝ) (hu : 0 ≤ u) (hr : u ≤ R) :
    lo P.K (P.pencil (fun i => exp (y i))) u ≤ entryForm U D (negativePart y u) := by
  rcases hu.eq_or_lt with h|h
  · subst u
    have hn : negativePart y 0 = fun _ => 0 := by
      funext i
      simp [negativePart, max_eq_right (neg_nonpos.mpr (exp_pos (y i)).le)]
    simp [hn, lo, pencilSum, P.zero, entryForm, component]
  let V := fun i => min (exp (y i)) u
  have hv : ∀ i, 0 < V i := fun i => lt_min (exp_pos _) h
  have hl : V ≤ (fun i => exp (y i)) := fun _ => min_le_left _ _
  have he : (fun i => V i-u) = fun i => -negativePart y u i := by
    funext i
    unfold V negativePart
    rcases le_total (exp (y i)) u with hi|hi
    · rw [min_eq_left hi, max_eq_left (sub_nonneg.mpr hi), neg_sub]
    · rw [min_eq_right hi, max_eq_right (sub_nonpos.mpr hi), neg_zero, sub_self]
  have hq := P.split u V hu hr hv hl
  rw [he, entry_neg] at hq
  exact (lower_mono P u hu V _ hv hl).trans
    (le_of_le_of_eq (le_add_of_nonneg_left measureReal_nonneg) hq)

theorem pencil_comparison (P : PencilData U D y R) (m : ℕ) (hm : 2 ≤ m) :
    spectralForm U D (integrated m y) ≤ weightedMoment (P.μ (fun i => exp (y i))) m := by
  let W := fun i => exp (y i)
  let _ := P.finite W
  let F := tail (P.μ W)
  let G := lo P.K (P.pencil W)
  let Q := fun u => entryForm U D (negativePart y u)
  let data : TailData U D y R :=
    { upper := F, lower := G, up₀ := fun u => Q u - G u, lo₀ := G
      intUpper := tail_int (P.μ W) R
      total := fun u hu hr => P.split u W hu hr (fun i => exp_pos _) le_rfl
      clipped := fun u _ _ => sub_add_cancel _ _
      pos := fun u hu hr => sub_nonneg.mpr (lower_clip P u hu hr)
      mono := fun _ _ _ => le_rfl }
  rw [← layer_tail (P.μ W) R P.radius P.support m hm]
  exact integrate_clip data m hm P.radius P.bound

#print axioms pencil_comparison
end
end RefinedBMVShift
