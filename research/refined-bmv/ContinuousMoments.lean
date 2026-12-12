import MomentDensity

/-! Continuous coefficient functions recovered from ordinary powers. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Real Set
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {l h : ℝ}

private theorem inside (ha : ∀ i, a i ∈ Icc l h) (i j : Fin d) :
    MapsTo (linePt (a i) (a j)) (Icc 0 1) (Icc l h) := by
  intro t ht
  unfold linePt
  constructor
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr (ha j).1),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (ha i).1)]
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr (ha j).2),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (ha i).2)]

private theorem seg_intbl (ha : ∀ i, a i ∈ Icc l h) (i j : Fin d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l h)) :
    IntervalIntegrable (fun t => f (linePt (a i) (a j) t)) MeasureTheory.volume 0 1 :=
  (hf.comp (show ContinuousOn (linePt (a i) (a j)) (Icc 0 1) by unfold linePt; fun_prop)
    (inside ha i j)).intervalIntegrable_of_Icc zero_le_one

private theorem pos_seg (ha : ∀ i, a i ∈ Icc l h) (B : CMatrix d) :
    IntervalPositive (Icc l h) (segEval a B) where
  add f g hf hg := by
    unfold segEval
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_add (seg_intbl ha i j hf) (seg_intbl ha i j hg), mul_add]
  scale c f _ := by
    unfold segEval
    simp only [Finset.mul_sum, intervalIntegral.integral_const_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  mono f g hf hg hfg := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
    exact intervalIntegral.integral_mono_on zero_le_one (seg_intbl ha i j hf)
      (seg_intbl ha i j hg) (fun t ht => hfg _ (inside ha i j ht))

private theorem pos_zero (ha : ∀ i, a i ∈ Icc l h) :
    IntervalPositive (Icc l h) (fun f => ∑ i, f (a i)) where
  add _ _ _ _ := Finset.sum_add_distrib
  scale _ _ _ := (Finset.mul_sum ..).symm
  mono _ _ _ _ hfg := Finset.sum_le_sum fun i _ => hfg _ (ha i)

/-- The zero and two rules use only positivity in the respective degree. -/
theorem second_continuous {B : CMatrix d} {W : Functional}
    (ha : ∀ i, a i ∈ Icc l h) (hb : B.IsHermitian) (hw : powerLines W (diagR a) B)
    (hp : positiveAt W 2 (Icc l h)) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc l h)) :
    W (fun z => f z.1*z.2^2) = segEval a B f :=
  moment_unique (degree_positive hp) (pos_seg ha B) (segment_moments hb hw) f hf

theorem zero_continuous {B : CMatrix d} {W : Functional}
    (ha : ∀ i, a i ∈ Icc l h) (hw : powerLines W (diagR a) B)
    (hp : positiveAt W 0 (Icc l h)) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc l h)) :
    W (fun z => f z.1) = ∑ i, f (a i) := by
  have hh (n : ℕ) : atDegree W 0 (fun x => x^n) = ∑ i, (a i)^n := by
    simpa [atDegree] using zero_moments hw n
  simpa [atDegree] using moment_unique (degree_positive hp) (pos_zero ha) hh f hf

#print axioms second_continuous
#print axioms zero_continuous
end
end RefinedBMVShift
