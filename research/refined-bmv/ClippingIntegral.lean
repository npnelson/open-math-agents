import LayerIntegral

/-! Clipping and finite summation. The analytic inputs are the two
quadratic identities, positivity at the clipped input, and monotonicity
of the lower tail from the real integral. -/
namespace RefinedBMVShift
open Real MeasureTheory
noncomputable section
variable {ι : Type} [Fintype ι]

theorem layer_mono (m : ℕ) (hm : 2 ≤ m) (R : ℝ) (hr : 0 ≤ R)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : IntervalIntegrable g volume 0 R)
    (h : ∀ u, 0 ≤ u → u ≤ R → f u ≤ g u) : layer m R f ≤ layer m R g := by
  unfold layer
  split
  · exact h 0 le_rfl hr
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : (0:ℝ) ≤ (m:ℝ)-1 := by linarith
  have h₂ : (0:ℝ) ≤ (m:ℝ)-2 := by linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc (g : ℝ → ℝ) (hg : Continuous g) :
      Continuous (fun u : ℝ => u^(m-3) * g u) := by fun_prop
  apply intervalIntegral.integral_mono_on hr ((hc _ hf).intervalIntegrable _ _)
    (hg.continuousOn_mul (show ContinuousOn (fun u : ℝ => u^(m-3)) _ from
      (continuous_id.pow _).continuousOn))
  exact fun u hu => mul_le_mul_of_nonneg_left (h u hu.1 hu.2) (pow_nonneg hu.1 _)

theorem layer_sum (m : ℕ) (R : ℝ) (f : ι → ℝ → ℝ) (h : ∀ i, Continuous (f i)) :
    layer m R (fun u => ∑ i, f i u) = ∑ i, layer m R (f i) := by
  unfold layer
  by_cases hm : m = 2
  · simp only [if_pos hm]
  simp only [if_neg hm, Finset.mul_sum]
  have hi (i : ι) : Continuous (fun u : ℝ => u^(m-3) * f i u) :=
    (continuous_id.pow _).mul (h i)
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hi i).intervalIntegrable 0 R),
      Finset.mul_sum]

theorem layer_const (m : ℕ) (R a : ℝ) (f : ℝ → ℝ) :
    layer m R (fun u => a * f u) = a * layer m R f := by
  unfold layer
  split
  · rfl
  simp_rw [mul_left_comm (_ ^ (m-3)) a]
  rw [intervalIntegral.integral_const_mul]
  ring

def rhs (U : ι → ι → ℂ) (D : ι → ι → ℝ) (y : ι → ℝ) (u : ℝ) :=
  spectralForm U D (fun k l => clippedPair (exp (y k)) (exp (y l)) u)

theorem integrate_rhs (U : ι → ι → ℂ) (D : ι → ι → ℝ) (y : ι → ℝ)
    (m : ℕ) (hm : 2 ≤ m) (R : ℝ) (hr : ∀ k, exp (y k) ≤ R) :
    layer m R (rhs U D y) = spectralForm U D (integrated m y) := by
  let f := fun k l u => weight U D k l * clippedPair (exp (y k)) (exp (y l)) u
  have hc (k l) : Continuous (f k l) := by unfold f clippedPair; fun_prop
  have hd (k) : Continuous (fun u => ∑ l, f k l u) := by fun_prop
  change layer m R (fun u => ∑ k, ∑ l, f k l u) = _
  rw [layer_sum m R _ hd]
  unfold spectralForm
  apply Finset.sum_congr rfl
  intro k _
  rw [layer_sum m R _ (hc k)]
  apply Finset.sum_congr rfl
  intro l _
  unfold f integrated
  rw [layer_const, pair_integral m hm R _ _ (hr k) (hr l)]

def shifted (y : ι → ℝ) (u : ℝ) (k : ι) := exp (y k)-u
def negativePart (y : ι → ℝ) (u : ℝ) (k : ι) := max (u-exp (y k)) 0

theorem rhs_diff (U : ι → ι → ℂ) (D : ι → ι → ℝ) (y : ι → ℝ) (u : ℝ) :
    rhs U D y u = entryForm U D (shifted y u) - entryForm U D (negativePart y u) := by
  rw [← entry_eq, ← entry_eq]
  simp only [rhs, spectralForm, clippedPair, shifted, negativePart,
    mul_sub, Finset.sum_sub_distrib]

/-- The same D applies to both inputs. lo₀ and up₀ are taken at the
clipped input. At u=0 one uses the limiting split with both terms zero. -/
structure TailData (U : ι → ι → ℂ) (D : ι → ι → ℝ) (y : ι → ℝ) (R : ℝ) where
  upper : ℝ → ℝ
  lower : ℝ → ℝ
  up₀ : ℝ → ℝ
  lo₀ : ℝ → ℝ
  intUpper : IntervalIntegrable upper volume 0 R
  total : ∀ u, 0 ≤ u → u ≤ R → upper u + lower u = entryForm U D (shifted y u)
  clipped : ∀ u, 0 ≤ u → u ≤ R → up₀ u + lo₀ u = entryForm U D (negativePart y u)
  pos : ∀ u, 0 ≤ u → u ≤ R → 0 ≤ up₀ u
  mono : ∀ u, 0 ≤ u → u ≤ R → lower u ≤ lo₀ u

theorem integrate_clip {U : ι → ι → ℂ} {D : ι → ι → ℝ} {y : ι → ℝ} {R : ℝ}
    (data : TailData U D y R) (m : ℕ) (hm : 2 ≤ m) (hR : 0 ≤ R)
    (hr : ∀ k, exp (y k) ≤ R) :
    spectralForm U D (integrated m y) ≤ layer m R data.upper := by
  rw [← integrate_rhs U D y m hm R hr]
  have hc : Continuous (rhs U D y) := by unfold rhs spectralForm clippedPair; fun_prop
  apply layer_mono m hm R hR hc data.intUpper
  intro u h₀ h₁
  rw [rhs_diff, ← data.total u h₀ h₁, ← data.clipped u h₀ h₁]
  linarith only [data.pos u h₀ h₁, data.mono u h₀ h₁]

#print axioms integrate_clip
end
end RefinedBMVShift
