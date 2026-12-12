import RationalLaw
import BetaReduction

/-! Only the matrix transfer is needed. The binomial law is constructed
at the specific positive rational exponent appearing in each word. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace
noncomputable section
variable {d : ℕ}

theorem representation_of_rational_slope (h : SlopeTransfers d) : WordRepresentation d := by
  intro n m hn hnm hm H K hH hK F
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hnm' : (n:ℝ) ≤ m := by exact_mod_cast hnm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd : (0:ℝ) < (m:ℝ)-1 := by linarith
  have h₀ : -1 < offset n m := by unfold offset; linarith [div_pos hn' hd]
  have h₁ : offset n m ≤ 1 := by
    unfold offset
    exact sub_le_iff_le_add.mpr ((div_le_iff₀ hd).mpr (by linarith))
  have he : 1+offset n m = (n:ℝ)/((m-1:ℕ):ℝ) := by
    rw [offset, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    ring
  obtain ⟨ν,hν,hb⟩ := binLaw_ratio hn (by omega : 0 < m-1)
  rw [← he] at hb
  obtain ⟨T⟩ := h H K hH hK _ h₀ h₁ F ν hν hb
  let D := (T.toProjection h₀ hb).toPlanar
  exact ⟨D.R, from_planar h₀ D, pushed_moment _ _ _ _ hm _ _ D.base⟩

theorem quantitative_of_rational_slope (tr : SlopeTransfers d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) := by
  exact quantitative_of_inputs (representation_of_rational_slope tr) hn h hm hH hK F

theorem general_of_rational_slope (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h : SlopeTransfers d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_inputs d n m hd hn hm H K hH hK (representation_of_rational_slope h)

#print axioms quantitative_of_rational_slope
#print axioms general_of_rational_slope
end
end RefinedBMVShift
