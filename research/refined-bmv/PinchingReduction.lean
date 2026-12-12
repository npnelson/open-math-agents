import PinchingLaw

/-! Reduction to a positive planar pinching representation. The use of
the representation at the clipped input is separate from its use at
the original input. No ordering of their two measures is required. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Real
noncomputable section

variable {d : ℕ} {U : Rotation d} {p : ℝ} {x V : Fin d → ℝ}
  {ν : Measure ℝ} [IsFiniteMeasure ν]

abbrev Pinched (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) :=
  PinchingLaw x (secondMatrix U p x V) (orderedPencil U p x V)

/-- The outstanding pinching theorem, specialized only in its matrix arguments. -/
def PinchingExistence (d : ℕ) : Prop :=
  ∀ (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ), (∀ i, 0 < V i) → Nonempty (Pinched U p x V)

theorem pinched_split (D : Pinched U p x V) (hp : -1 < p) (hn : BinLaw (1+p) ν)
    (hv : ∀ i, 0 < V i) {u : ℝ} (hu : 0 ≤ u) :
    D.up p u + lo (betaKernel ν (1+p)) (orderedPencil U p x V) u =
      entryForm (U : CMatrix d) (L p x) (fun i => V i-u) := by
  have he : Rays (orderedPencil U p x V) :=
    ⟨fun i => (slope_order U p x V i).measurable, pencil_floor U p x V hv⟩
  exact (D.split hp hu hn he).trans (quadratic_test U p hp x V D.W (projected_quadratic D.positive) u)

theorem pinched_clip (h : PinchingExistence d) (U : Rotation d) (x y : Fin d → ℝ)
    (hp : -1 < p) (hn : BinLaw (1+p) ν) {u : ℝ} (hu : 0 ≤ u) :
    lo (betaKernel ν (1+p)) (orderedPencil U p x (fun i => exp (y i))) u ≤
      entryForm (U : CMatrix d) (L p x) (negativePart y u) := by
  rcases hu.eq_or_lt with hz|hu
  · subst u
    have hn : negativePart y 0 = fun _ => 0 := by
      funext i
      simp [negativePart, max_eq_right (neg_nonpos.mpr (exp_pos (y i)).le)]
    simp [hn, lo, pencilSum, betaKernel, entryForm, component]
  let W := fun i => min (exp (y i)) u
  have hw : ∀ i, 0 < W i := fun _ => lt_min (exp_pos _) hu
  obtain ⟨D⟩ := h U p x W hw
  have hi := pinched_split D hp hn hw hu.le
  have he : (fun i => W i-u) = fun i => -negativePart y u i := by
    ext i
    unfold W negativePart
    rcases le_total (exp (y i)) u with hl|hl
    · rw [min_eq_left hl, max_eq_left (sub_nonneg.mpr hl), neg_sub]
    · rw [min_eq_right hl, max_eq_right (sub_nonpos.mpr hl), neg_zero, sub_self]
  rw [he, entry_neg (U : CMatrix d) (L p x) (negativePart y u)] at hi
  exact ((betaLower U x hp hn).mono u hu.le W (fun i => exp (y i)) hw
    (fun _ => min_le_left _ _)).trans ((le_add_of_nonneg_left (D.up_nonneg p u)).trans_eq hi)

theorem integrated_of_pinching (h : PinchingExistence d) : IntegratedBound d := by
  intro n m hn _ hm H K _ _ F
  let p := offset n m
  have hp : -1 < p := by
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hd : 0 < (m:ℝ)-1 := by linarith
    have hh : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold p offset
    linarith [div_pos hh hd]
  obtain ⟨ν,hν,hb,_⟩ := bin_law_exists (show 0 < 1+p by linarith)
  let V := fun i => exp (F.y i)
  have hv : ∀ i, 0 < V i := fun _ => exp_pos _
  obtain ⟨D⟩ := h F.U p F.x V hv
  have := D.finite
  let M := D.R^(1+p)*D.R + ∑ i, V i
  have hM : D.R^(1+p)*D.R ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hv i).le)
  have hR := mul_nonneg (rpow_nonneg D.right.le (1+p)) D.right.le
  have hm₀ := hR.trans hM
  have hm₁ (i) : V i ≤ M :=
    (Finset.single_le_sum (f := V) (fun i _ => (hv i).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left hR)
  let G := lo (betaKernel ν (1+p)) (orderedPencil F.U p F.x V)
  let Q := fun u => entryForm (F.U : CMatrix d) (L p F.x) (negativePart F.y u)
  let data : TailData (F.U : CMatrix d) (L p F.x) F.y M :=
    { upper := D.up p, lower := G, up₀ := fun u => Q u-G u, lo₀ := G
      intUpper := upper_int hp D.inside D.a D.b M
      total := fun u hu _ => pinched_split D hp hb hv hu
      clipped := fun _ _ _ => sub_add_cancel _ _
      pos := fun u hu _ => sub_nonneg.mpr (pinched_clip h F.U F.x F.y hp hb hu)
      mono := fun _ _ _ => le_rfl }
  exact (integrate_clip data m hm hm₀ hm₁).trans_eq
    ((D.word_layer hm hp hm₀ hM).trans (word_formula _ _ _ (frame_projection F D.positive) n m))

theorem general_of_pinching (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h : PinchingExistence d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_integrated d n m hd hn hm H K hH hK (integrated_of_pinching h)

#check general_of_pinching
#print axioms integrated_of_pinching
#print axioms general_of_pinching
end
end RefinedBMVShift
