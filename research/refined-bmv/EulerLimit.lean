import EulerPair

/-! Euler's limit for the gamma function with truncations i = floor(r n)
and j = n. The ratio of the truncation powers gives the exact support
radius. The construction works for every positive real r. -/
namespace RefinedBMVShift
open Real Filter Topology
noncomputable section

def binRadius (r : ℝ) := (1+r)^(1+r) / r^r
def binMellin (r q : ℝ) :=
  Gamma ((1+r)*q+1) / (Gamma (r*q+1) * Gamma (q+1))

private def truncG (x : ℝ) (n : ℕ) := (n:ℝ)^x / eulerPart x n

private theorem truncG_eq {x : ℝ} (hx : 0 < x) (n : ℕ) :
    truncG x n = x * GammaSeq x n := by
  have he : eulerPart x n =
      (∏ k ∈ Finset.range n, (x + ((k:ℝ)+1))) / (n.factorial:ℝ) := by
    unfold eulerPart
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro k _
    push_cast
    field_simp
    ring
  rw [truncG, he, GammaSeq, Finset.prod_range_succ', Nat.cast_zero, add_zero]
  simp only [Nat.cast_succ]
  field_simp

private theorem truncG_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (truncG x) atTop (𝓝 (Gamma (x+1))) := by
  rw [Gamma_add_one hx.ne']
  exact ((GammaSeq_tendsto_Gamma x).const_mul x).congr (fun n => (truncG_eq hx n).symm)

private theorem trunc_identity {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    eulerPair r 1 i j q =
      truncG ((1+r)*q) (i+j) / (truncG (r*q) i * truncG q j) *
      (((i:ℝ)/j)^(r*q) / (1+(i:ℝ)/j)^((1+r)*q)) := by
  have hi' : 0 < (i:ℝ) := by positivity
  have hj' : 0 < (j:ℝ) := by positivity
  have h₁ := eulerPart_pos (mul_pos hr hq) i
  have h₂ := eulerPart_pos hq j
  have h₃ := eulerPart_pos (mul_pos (show 0 < 1+r by positivity) hq) (i+j)
  have he : 1+(i:ℝ)/j = ((i:ℝ)+j)/j := by field_simp; ring
  rw [eulerPair, one_mul, add_comm r, truncG, truncG, truncG, Nat.cast_add, he,
    div_rpow hi'.le hj'.le, div_rpow (by positivity) hj'.le,
    show (j:ℝ)^((1+r)*q) = (j:ℝ)^q * (j:ℝ)^(r*q) by
      rw [add_mul, one_mul, rpow_add hj']]
  field_simp

theorem binRadius_pos {r : ℝ} (hr : 0 < r) : 0 < binRadius r := by
  unfold binRadius
  positivity

theorem normalized_moments {r : ℝ} (hr : 0 < r) :
    UnitMoments (fun q => binMellin r q / binRadius r ^ q) := by
  let i := fun n : ℕ => ⌊r * (n:ℝ)⌋₊
  have hi : Tendsto i atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  have hm : Tendsto (fun n => i n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n (i n)) tendsto_id
  have ht : Tendsto (fun n => (i n:ℝ)/n) atTop (𝓝 r) :=
    (tendsto_nat_floor_mul_div_atTop hr.le).comp tendsto_natCast_atTop_atTop
  apply UnitMoments.limit (f := fun n => eulerPair r 1 (i n) n)
    (fun n => euler_pair_law hr one_pos (i n) n)
  intro q hq
  have hh := ((truncG_limit (mul_pos (show 0 < 1+r by positivity) hq)).comp hm).div
    (((truncG_limit (mul_pos hr hq)).comp hi).mul (truncG_limit hq))
    (mul_ne_zero (Gamma_pos_of_pos (by positivity)).ne' (Gamma_pos_of_pos (by positivity)).ne')
  have hf := (ht.rpow_const (p := r*q) (Or.inl hr.ne')).div
    ((ht.const_add 1).rpow_const (p := (1+r)*q) (Or.inl (by positivity))) (by positivity)
  have he : binMellin r q / binRadius r ^ q =
      binMellin r q * (r^(r*q)/(1+r)^((1+r)*q)) := by
    rw [binRadius, div_rpow (by positivity) (by positivity),
      ← rpow_mul (by positivity), ← rpow_mul hr.le, div_div_eq_mul_div, mul_div_assoc]
  rw [he]
  apply (hh.mul hf).congr'
  filter_upwards [hi.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hn hn'
  exact (trunc_identity hr hq hn hn').symm

#print axioms normalized_moments
end
end RefinedBMVShift
