import BetaTransfer

/-! Integrate the strict complement of the second derivative. The measure
on the plane is arbitrary, so atoms at a threshold are allowed. -/
namespace RefinedBMVShift
open MeasureTheory Set Real
noncomputable section

variable {ζ : Measure (ℝ × ℝ)} [IsFiniteMeasure ζ] {p l R : ℝ}

def bulk (ζ : Measure (ℝ × ℝ)) (p u : ℝ) :=
  ∫ z, (if u ≤ threshold p z then 2*factor p z.1 else 0) ∂ζ

theorem bulk_int (hl : 0 < l) (hb : boxSupport ζ l R) (p u : ℝ) :
    Integrable (fun z => if u ≤ threshold p z then 2*factor p z.1 else 0) ζ := by
  exact ((factor_int p hl hb).const_mul (2:ℝ)).indicator
    (measurableSet_le measurable_const (threshold_measurable p))

theorem bulk_anti (hl : 0 < l) (hb : boxSupport ζ l R) (p : ℝ) : Antitone (bulk ζ p) := by
  intro u v huv
  apply integral_mono (bulk_int hl hb p v) (bulk_int hl hb p u)
  intro z
  simp only
  have hf : 0 < factor p z.1 := exp_pos _
  split_ifs <;> linarith

theorem bulk_split (hl : 0 < l) (hb : boxSupport ζ l R) (p u : ℝ) :
    bulk ζ p u + (∫ z, strictMass (factor p) u z ∂ζ) = 2 * ∫ z, factor p z.1 ∂ζ := by
  have hi : Integrable (strictMass (factor p) u) ζ :=
    ((factor_int p hl hb).const_mul (2:ℝ)).indicator
      (measurableSet_lt (threshold_measurable p) measurable_const)
  rw [bulk, ← integral_add (bulk_int hl hb p u) hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold strictMass threshold
  split_ifs <;> linarith

private theorem bulk_swap (hl : 0 < l) (hb : boxSupport ζ l R) {T : ℝ} (ht : 0 ≤ T)
    (hs : ∀ᵐ z ∂ζ, threshold p z ∈ Icc 0 T) (d : ℕ) :
    (∫ u in (0:ℝ)..T, u^d * bulk ζ p u) =
    (2 * ∫ z, factor p z.1 * threshold p z^(d+1) ∂ζ)/(d+1:ℝ) := by
  let ν := volume.restrict (Ioc (0:ℝ) T)
  let F := fun (u : ℝ) (z : ℝ × ℝ) => if u ≤ threshold p z then u^d*(2*factor p z.1) else 0
  have hi : Integrable (Function.uncurry F) (ν.prod ζ) := by
    have h₁ : Integrable (fun u : ℝ => u^d) ν := ((continuous_pow d).intervalIntegrable 0 T).1
    exact (h₁.mul_prod ((factor_int p hl hb).const_mul (2:ℝ))).indicator
      (measurableSet_le measurable_fst ((threshold_measurable p).comp measurable_snd))
  have h₁ (u : ℝ) : u^d * bulk ζ p u = ∫ z, F u z ∂ζ := by
    rw [bulk, ← integral_const_mul]
    simp only [F, mul_ite, mul_zero]
  have h₂ (z : ℝ × ℝ) (hz : threshold p z ∈ Icc 0 T) :
      (∫ u, F u z ∂ν) = 2*(factor p z.1 * threshold p z^(d+1))/(d+1:ℝ) := by
    have he : (fun u => F u z) = (Iic (threshold p z)).indicator (fun u => u^d*(2*factor p z.1)) := by
      ext; simp [F, Set.indicator]
    rw [he, integral_indicator measurableSet_Iic]
    unfold ν
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le hz.2, integral_mul_const,
        ← intervalIntegral.integral_of_le hz.1, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    ring
  rw [intervalIntegral.integral_of_le ht]
  simp_rw [h₁]
  rw [integral_integral_swap hi, ← integral_const_mul, ← integral_div]
  exact integral_congr_ae (hs.mono fun z hz => h₂ z hz)

theorem bulk_layer (hl : 0 < l) (hb : boxSupport ζ l R) {T : ℝ} (ht : 0 ≤ T)
    (hs : ∀ᵐ z ∂ζ, threshold p z ∈ Icc 0 T) (m : ℕ) (hm : 2 ≤ m) :
    layer m T (bulk ζ p) = (m:ℝ)*(m-1:ℝ) * ∫ z, factor p z.1 * threshold p z^(m-2) ∂ζ := by
  unfold layer
  split
  · next h =>
    subst m
    have h₀ : bulk ζ p 0 = 2 * ∫ z, factor p z.1 ∂ζ := by
      rw [bulk, ← integral_const_mul]
      exact integral_congr_ae (hs.mono fun z hz => if_pos hz.1)
    norm_num [h₀]
  · next h =>
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
    rw [show m = d+3 by omega, Nat.add_sub_cancel, bulk_swap hl hb ht hs,
        show d+3-2 = d+1 by omega]
    push_cast
    field_simp
    ring

#print axioms bulk_layer
#print axioms bulk_split
end
end RefinedBMVShift
