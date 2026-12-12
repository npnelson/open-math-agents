import SmoothLayer
import RationalLaw

/-! Use the same scalar law for the clipped and the original input.
No coupling between the two planar measures is required. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Set Real
noncomputable section
variable {d : ℕ} {U : Rotation d} {p : ℝ} {x : Fin d → ℝ}
  {ν : Measure ℝ} [IsFiniteMeasure ν]

private theorem kernel_mono {ι : Type} [Fintype ι] (P : LowerKernel ι) (u : ℝ) (hu : 0 ≤ u)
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

private theorem smooth_clip (geom : SmoothProjections d) (U : Rotation d) (x y : Fin d → ℝ)
    (hp : -1 < p) (law : BinLaw (1+p) ν) (u : ℝ) (hu : 0 ≤ u) :
    lo (betaKernel ν (1+p)) (orderedPencil U p x (fun i => exp (y i))) u ≤
    entryForm (U : CMatrix d) (L p x) (negativePart y u) := by
  rcases hu.eq_or_lt with h|h
  · subst u
    have hn : negativePart y 0 = fun _ => 0 := by
      funext i
      simp [negativePart, max_eq_right (neg_nonpos.mpr (exp_pos (y i)).le)]
    simp [hn, lo, pencilSum, betaKernel, entryForm, component]
  let V := fun i => min (exp (y i)) u
  have hv : ∀ i, 0 < V i := fun i => lt_min (exp_pos _) h
  have hl : V ≤ (fun i => exp (y i)) := fun _ => min_le_left _ _
  have he : (fun i => V i-u) = fun i => -negativePart y u i := by
    funext i
    unfold V negativePart
    rcases le_total (exp (y i)) u with hi|hi
    · rw [min_eq_left hi, max_eq_left (sub_nonneg.mpr hi), neg_sub]
    · rw [min_eq_right hi, max_eq_right (sub_nonpos.mpr hi), neg_zero, sub_self]
  obtain ⟨D⟩ := geom U p x V hv
  have hq := D.split_exact hp law hv D.ordinary hu
  rw [he, entry_neg (U : CMatrix d) (L p x) (negativePart y u)] at hq
  exact (kernel_mono (betaLower U x hp law) u hu V _ hv hl).trans
    (le_of_le_of_eq (le_add_of_nonneg_left (D.upper_pos _)) hq)

theorem smooth_comparison (geom : SmoothProjections d)
    {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) {H K : CMatrix d} (F : Frame H K (offset n m)) :
    spectralForm (F.U : CMatrix d) (L (offset n m) F.x) (integrated m F.y) ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) := by
  let p := offset n m
  have he : 1+p = (n:ℝ)/((m-1:ℕ):ℝ) := by
    unfold p
    rw [offset, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    ring
  have hp : -1 < p := by
    have hl : 0 < m-1 := by omega
    have hr : 0 < 1+p := he.symm ▸ (by positivity : 0 < (n:ℝ)/((m-1:ℕ):ℝ))
    linarith
  obtain ⟨μ,hμ,law⟩ := binLaw_ratio hn (by omega : 0 < m-1)
  rw [← he] at law
  let V := fun i => exp (F.y i)
  have hv : ∀ i, 0 < V i := fun i => exp_pos _
  obtain ⟨D⟩ := geom F.U p F.x V hv
  obtain ⟨T,ht,hy,hs⟩ := D.cutoff F.y
  rw [← word_formula D.W _ _ (frame_projection F D.ordinary),
    ← SmoothPlanar.layer_upper hm D ht hs, ← integrate_rhs (F.U : CMatrix d) (L p F.x) F.y m hm T hy]
  have hc : Continuous (rhs (F.U : CMatrix d) (L p F.x) F.y) := by
    unfold rhs spectralForm clippedPair
    fun_prop
  refine layer_mono m hm T ht hc (D.upper_int T) ?_
  intro u hu _
  have hq := D.split_exact hp law hv D.ordinary hu
  have hb := smooth_clip geom F.U F.x F.y hp law u hu
  rw [rhs_diff (F.U : CMatrix d) (L p F.x) F.y u, sub_le_iff_le_add]
  exact hq.symm.trans_le (add_le_add le_rfl hb)

#print axioms smooth_comparison
end
end RefinedBMVShift
