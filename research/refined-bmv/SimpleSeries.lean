import AlgebraicCut
import OrdinarySeries
import BranchTails

/-! Reduction of both bounds to local expansions at simple spectrum.
The input contains no moment sign, integral formula or global choice
of continuous roots. -/
namespace RefinedBMVShift
open PowerSeries Finset OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {L : Fin d → PowerSeries ℝ} {a : Fin d → ℝ} {B : CMatrix d}
open scoped ComplexOrder

structure LocalBranches (a : Fin d → ℝ) (B : CMatrix d) (L : Fin d → PowerSeries ℝ) : Prop where
  start : ∀ i, constantCoeff (L i) = a i
  ordinary : ordinarySeries (diagR a) B L
  cuts : ∀ t : ℝ, 0 < t → (∀ i, a i ≠ t) → ∃ (r : ℂ → Fin d → ℂ) (h g : Fin d → PowerSeries ℝ),
    quotientRoots (inverseCut a t) B r ∧ reciprocalData L h g t ∧ upperChoice r a t ∧
    ∀ i, branchTail (fun z => r z i) (g i)

def SimpleSeries (d : ℕ) : Prop :=
  ∀ (a : Fin d → ℝ) (B : CMatrix d), Function.Injective a → (∀ i, 0 < a i) →
    B.PosDef → ∃ L, LocalBranches a B L

theorem cut_of_series (rep : SimpleSeries d) : CutExpansion d := by
  intro a B hi ha hb
  obtain ⟨L,hL⟩ := rep a B hi ha hb
  have hs := ordinary_trace hL.ordinary
  refine ⟨seriesTable a L,?_,series_below hs,series_pole_sum hs hL.start,?_⟩
  · intro k i
    rw [seriesTable, level_highest (hL.start i), first_slope hi hL.start hs i]
  · intro t ht hn
    obtain ⟨r,f,g,hr,he,hc,hg⟩ := hL.cuts t ht hn
    exact ⟨r,hr,branch_combination ht hn he hc hg⟩

open NormedSpace in
theorem quantitative_of_series (rep : SimpleSeries d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) := by
  exact quantitative_of_cut (cut_of_series rep) hn h hm F

theorem general_of_series (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (geom : SimpleSeries d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_cut d n m hd hn hm H K hH hK (cut_of_series geom)

#check general_of_series
#print axioms quantitative_of_series
#print axioms general_of_series
end
end RefinedBMVShift
