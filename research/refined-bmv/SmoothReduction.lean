import SmoothComparison

/-! The general and quantitative lower bounds with just the smooth
planar projection as input. See SmoothPlanar and ForwardProjection. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace
noncomputable section
variable {d : ℕ}

private theorem offset_dichotomy {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m) :
    (n < m ∧ -1 < offset n m ∧ offset n m ≤ 0) ∨
    (n = m ∧ 0 < offset n m ∧ offset n m ≤ 1 ∧ ((m:ℝ)-1)*offset n m = 1) := by
  have h₁ : (0:ℝ) < n := by exact_mod_cast hn
  have h₂ : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h₃ : (0:ℝ) < (m:ℝ)-1 := by linarith
  unfold offset
  rcases h.eq_or_lt with he|hl
  · subst n
    right
    have hp : (m:ℝ)/((m:ℝ)-1)-1 = 1/((m:ℝ)-1) := by field_simp; ring
    rw [hp]
    exact ⟨rfl, by positivity, (div_le_iff₀ h₃).mpr (by linarith),
      mul_div_cancel₀ _ h₃.ne'⟩
  · have h₄ : (n:ℝ)+1 ≤ m := by exact_mod_cast hl
    left
    exact ⟨hl, by linarith only [div_pos h₁ h₃],
      sub_nonpos.mpr ((div_le_iff₀ h₃).mpr (by linarith))⟩

/-- The quantitative product bound retains all the slack from section 6. -/
theorem quantitative_of_smooth (rep : SmoothProjections d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) := by
  have hu := rotation_relations F.U
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  refine le_trans (add_le_add (product_le_middle (alt_proved d) n m hm F) (le_refl _)) ?_
  refine le_trans ?_ (smooth_comparison rep hn hm F)
  unfold gap
  rcases offset_dichotomy hn h hm with ⟨hl,hp,hp'⟩|⟨he,hp,hp',hpm⟩
  · rw [if_pos hl]
    exact unequal_finite hu _ _ hp hp' hm' F.x F.y
  · rw [if_neg (not_lt.mpr he.ge)]
    exact equal_finite hu _ _ hp hp' hm' hpm F.x F.y

theorem ordered_of_smooth (rep : SmoothProjections d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m)
    {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    (exp (n • H + m • K)).trace.re ≤ averageTrace n m (exp H) (exp K) := by
  apply le_trans (exp_le_product (alt_proved d) hH hK n m (hn.trans_le h))
  by_cases hm : 2 ≤ m
  · obtain ⟨F⟩ := frame_exists H K hH hK (offset n m)
    refine le_trans (le_add_of_nonneg_right ?_) (quantitative_of_smooth rep hn h hm F)
    apply mul_nonneg
    · unfold gap
      split <;> positivity
    · unfold energy entryForm
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  · have hn' : n = 1 := by omega
    have hm' : m = 1 := by omega
    subst n m
    rw [product_single, single_pair]

/-- The proposed target, conditional only on the smooth planar projection theorem. -/
theorem general_of_smooth (d n m : ℕ) (_hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (rep : SmoothProjections d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) := by
  rcases le_total n m with h|h
  · exact ordered_of_smooth rep hn h hH hK
  · rw [exchange, add_comm (n • H)]
    exact ordered_of_smooth rep hm h hK hH

#check general_of_smooth
#print axioms quantitative_of_smooth
#print axioms general_of_smooth
end
end RefinedBMVShift
