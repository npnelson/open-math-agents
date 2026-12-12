import PlanarProjection

/-! The atomic term uses the diagonal case of the two-point layer integral. -/
namespace RefinedBMVShift
open MeasureTheory Set Real
noncomputable section

theorem threshold_power (n m : ℕ) (hm : 2 ≤ m) (z : ℝ × ℝ) (hz : 0 < z.1) :
    factor (offset n m) z.1 * threshold (offset n m) z^(m-2) = z.1^n * z.2^(m-2) := by
  have h₂ : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ : (0:ℝ) < (m:ℝ)-1 := by linarith
  rw [threshold, mul_pow, ← mul_assoc]
  congr 1
  unfold factor
  rw [← exp_nat_mul, ← exp_add]
  have hx : (1+offset n m)*log z.1 + (↑(m-2 : ℕ) : ℝ) * ((1+offset n m)*log z.1) =
      (n:ℝ)*log z.1 := by
    rw [Nat.cast_sub hm]
    unfold offset
    push_cast
    field_simp
    ring
  rw [hx, exp_nat_mul, exp_log hz]

theorem layer_atom (n m : ℕ) (hm : 2 ≤ m) (z : ℝ × ℝ) (ha : 0 < z.1) (hb : 0 < z.2)
    {T : ℝ} (ht : threshold (offset n m) z ≤ T) :
    layer m T (fun u => upperTest (offset n m) u z) = z.1^n*z.2^m := by
  let p := offset n m
  let t := threshold p z
  have hf : 0 < factor p z.1 := exp_pos _
  have hp : 0 < t := mul_pos hf hb
  have he : (fun u => upperTest p u z) = fun u => (1/factor p z.1)*clippedPair t t u := by
    funext u
    change (max (t-u) 0)^2 / factor p z.1 = _
    unfold clippedPair
    rcases le_total u t with h|h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  have hq := pair_integral m hm T (log t) (log t) (by rwa [exp_log hp]) (by rwa [exp_log hp])
  rw [exp_log hp, max_self, min_self, pairMoment,
    show ((m:ℝ)-1)*log t + log t = m*log t by ring, exp_nat_mul, exp_log hp] at hq
  change layer m T (fun u => upperTest p u z) = _
  rw [he, layer_const, hq]
  have hx : t^(m-2)*t^2=t^m := by rw [← pow_add, Nat.sub_add_cancel hm]
  have hh := threshold_power n m hm z ha
  change factor p z.1*t^(m-2) = _ at hh
  calc
    _ = (1/factor p z.1) * (t^(m-2)*t^2) := by rw [hx]; ring
    _ = factor p z.1*t^(m-2)*z.2^2 := by
      have et : t^2 = factor p z.1^2*z.2^2 := mul_pow _ _ _
      rw [et]
      field_simp
    _ = _ := by rw [hh, mul_assoc, ← pow_add, Nat.sub_add_cancel hm]

theorem layer_add_parts (m : ℕ) (T : ℝ) {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T)
    (hg : IntervalIntegrable g volume 0 T) :
    layer m T (fun u => f u+g u) = layer m T f + layer m T g := by
  unfold layer
  split
  · rfl
  simp_rw [mul_add (_^(m-3))]
  have hc : Continuous (fun u : ℝ => u^(m-3)) := by fun_prop
  rw [intervalIntegral.integral_add (hf.continuousOn_mul hc.continuousOn)
    (hg.continuousOn_mul hc.continuousOn), mul_add]

#print axioms layer_atom
end
end RefinedBMVShift
