import PlaneUpper

/-! Integrate the atoms and the planar measure separately. This avoids
a global extension of the pinching functional to hinges. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter Real
noncomputable section
variable {d : ℕ} {p : ℝ} {ζ : Measure (ℝ × ℝ)} [IsFiniteMeasure ζ]

theorem layer_add (m : ℕ) {M : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 M) (hg : IntervalIntegrable g volume 0 M) :
    layer m M (fun u => f u + g u) = layer m M f + layer m M g := by
  unfold layer
  split
  · rfl
  have hc : ContinuousOn (fun u : ℝ => u^(m-3)) (uIcc 0 M) :=
    (continuous_id.pow _).continuousOn
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add (hf.continuousOn_mul hc) (hg.continuousOn_mul hc), mul_add]

private theorem upper_pair (x : ℝ) (hx : 0 < x) (m : ℕ) (hm : 2 ≤ m) (M : ℝ) (hb : x ≤ M) :
    layer m M (fun u => (max (x-u) 0)^2) = x^m := by
  have he : (fun u => (max (x-u) 0)^2) = clippedPair x x := by
    ext u
    unfold clippedPair
    rcases le_total x u with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  have ht := pair_integral m hm M (log x) (log x) (by rwa [exp_log hx]) (by rwa [exp_log hx])
  rw [he]
  rw [exp_log hx, max_self, min_self, pairMoment,
    show ((m:ℝ)-1)*log x + log x = (m:ℝ)*log x by ring, exp_nat_mul, exp_log hx] at ht
  rw [ht]
  ring

theorem atom_layer (n m : ℕ) (hm : 2 ≤ m) {a b M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : threshold (offset n m) (a,b) ≤ M) :
    layer m M (fun u => upperTest (offset n m) u (a,b)) = a^n*b^m := by
  let p := offset n m
  let t := threshold p (a,b)
  have hf : 0 < factor p a := exp_pos _
  have hx : 0 < t := mul_pos hf hb
  change layer m M (fun u => (max (t-u) 0)^2/factor p a) = _
  simp_rw [div_eq_inv_mul]
  rw [layer_const, upper_pair t hx m hm M ht]
  have hc : t ^ (m-2) = a^n*b^(m-2)/factor p a := change_weight n m hm (a,b) ha
  rw [show t^m = t^(m-2)*t^2 by rw [← pow_add, Nat.sub_add_cancel hm], hc,
    show t = factor p a*b from rfl, show b^m = b^(m-2)*b^2 by rw [← pow_add, Nat.sub_add_cancel hm]]
  field_simp

def upperTailSum (p : ℝ) (ζ : Measure (ℝ × ℝ)) (a b : Fin d → ℝ) (u : ℝ) :=
  (∑ i, upperTest p u (a i,b i)) + 2 * tail (sheet p ζ) u

theorem upper_cont (p a b : ℝ) : Continuous (fun u => upperTest p u (a,b)) := by
  unfold upperTest
  fun_prop

theorem upper_int (hp : -1 < p) (hz : InBox ζ) (a b : Fin d → ℝ) (M : ℝ) :
    IntervalIntegrable (upperTailSum p ζ a b) volume 0 M := by
  have := sheet_finite hp hz
  have hc : Continuous (fun u => ∑ i, upperTest p u (a i,b i)) :=
    continuous_finsetSum _ (fun i _ => upper_cont p (a i) (b i))
  exact (hc.intervalIntegrable _ _).add ((tail_int (sheet p ζ) M).const_mul 2)

theorem upper_layer (n m : ℕ) (hm : 2 ≤ m) (hp : -1 < offset n m)
    (hz : InBox ζ) {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ᵐ t ∂sheet (offset n m) ζ, t ∈ Icc 0 M)
    {a b : Fin d → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ht : ∀ i, threshold (offset n m) (a i,b i) ≤ M) :
    layer m M (upperTailSum (offset n m) ζ a b) =
      (∑ i, (a i)^n*(b i)^m) + (m:ℝ)*(m-1:ℝ)*(∫ z, z.1^n*z.2^(m-2) ∂ζ) := by
  let p := offset n m
  have := sheet_finite hp hz
  have hc : Continuous (fun u => ∑ i, upperTest p u (a i,b i)) :=
    continuous_finsetSum _ (fun i _ => upper_cont p (a i) (b i))
  have he : (∫ t, t^(m-2) ∂sheet p ζ) = ∫ z, z.1^n*z.2^(m-2) ∂ζ := by
    rw [sheet_apply p ζ _ (continuous_pow _).measurable]
    obtain ⟨_,_,h⟩ := hz
    apply integral_congr_ae
    filter_upwards [h] with z h
    dsimp only [p]
    rw [change_weight n m hm z h.1.1, mul_div_cancel₀ _ (show factor (offset n m) z.1 ≠ 0 from (exp_pos _).ne')]
  change layer m M (upperTailSum p ζ a b) = _
  unfold upperTailSum
  rw [layer_add m (hc.intervalIntegrable 0 M) ((tail_int (sheet p ζ) M).const_mul 2),
    layer_const, layer_tail _ M hM hs m hm, weightedMoment, he,
    layer_sum m M (fun i u => upperTest p u (a i,b i)) (fun i => upper_cont _ _ _)]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => atom_layer n m hm (ha i) (hb i) (ht i)
  · ring

#print axioms upper_layer
end
end RefinedBMVShift
