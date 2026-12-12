import UpperLayer

/-! The remaining external input in terms of power projections and
line marginals. No fractional exponent, hinge transform, order bound,
word inequality or unknown kernel enters the structure. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Set Real
noncomputable section
variable {d : ℕ}

structure PinchingLaw (x : Fin d → ℝ) (B : CMatrix d) (e : ℝ → Fin d → ℝ) where
  a : Fin d → ℝ
  b : Fin d → ℝ
  l : ℝ
  R : ℝ
  left : 0 < l
  right : 0 < R
  spec : ∀ i, exp (x i) ∈ Icc l R
  atoms : ∀ i, a i ∈ Icc l R ∧ b i ∈ Icc l R
  ζ : Measure (ℝ × ℝ)
  finite : IsFiniteMeasure ζ
  support : ∀ᵐ z ∂ζ, z.1 ∈ Icc l R ∧ z.2 ∈ Icc l R
  W : Functional
  lines : powerLines W (firstMatrix x) B
  degree : ∀ (k : ℕ) (f : ℝ → ℝ), ContinuousOn f (Icc l R) →
    atDegree W k f = (∑ i, f (a i) * b i^k) +
      (k:ℝ)*(k-1:ℝ)*(∫ z, f z.1*z.2^(k-2) ∂ζ)
  marginal : ∀ s : ℝ, 0 < s → LineMarginal ζ s (e s) (atomPencil a b s)

namespace PinchingLaw
variable {x : Fin d → ℝ} {B : CMatrix d} {e : ℝ → Fin d → ℝ}

theorem a_pos (D : PinchingLaw x B e) (i) : 0 < D.a i :=
  D.left.trans_le (D.atoms i).1.1

theorem b_pos (D : PinchingLaw x B e) (i) : 0 < D.b i :=
  D.left.trans_le (D.atoms i).2.1

theorem box (D : PinchingLaw x B e) :
    ∀ᵐ z ∂D.ζ, z.1 ∈ Ioc (0:ℝ) D.R ∧ z.2 ∈ Ioc (0:ℝ) D.R :=
  D.support.mono fun _ h => ⟨⟨D.left.trans_le h.1.1,h.1.2⟩,D.left.trans_le h.2.1,h.2.2⟩

theorem inside (D : PinchingLaw x B e) : InBox D.ζ := ⟨D.R,D.right,D.box⟩

theorem positive (D : PinchingLaw x B e) : PositiveProjection D.W x B := by
  refine ⟨D.lines,D.l,D.R,D.left,D.spec,?_,?_⟩
  · intro f hf hn
    rw [D.degree 0 f hf]
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one]
    exact Finset.sum_nonneg fun i _ => hn _ (D.atoms i).1
  · intro f hf hn
    rw [D.degree 2 f hf]
    apply add_nonneg
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (hn _ (D.atoms i).1) (sq_nonneg _)
    · apply mul_nonneg (by norm_num)
      exact integral_nonneg_of_ae (D.support.mono fun z h =>
        mul_nonneg (hn _ h.1) (pow_nonneg (D.left.trans_le h.2.1).le _))

def up (D : PinchingLaw x B e) (p : ℝ) := upperTailSum p D.ζ D.a D.b

theorem up_nonneg (D : PinchingLaw x B e) (p u : ℝ) : 0 ≤ D.up p u := by
  apply add_nonneg
  · exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (exp_pos _).le
  · exact mul_nonneg (by norm_num) measureReal_nonneg

theorem square (D : PinchingLaw x B e) (p u : ℝ) :
    D.W (squareTest p u) = (∑ i, squareTest p u (D.a i,D.b i)) +
      2 * ∫ z, factor p z.1 ∂D.ζ := by
  have h₁ : ContinuousOn (factor p) (Icc D.l D.R) := by
    unfold factor
    have hlog : ContinuousOn Real.log (Icc D.l D.R) :=
      continuousOn_id.log (fun t ht => (D.left.trans_le ht.1).ne')
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hlog)
  have h₂ : ContinuousOn (fun a => 1/factor p a) (Icc D.l D.R) :=
    continuousOn_const.div h₁ (fun a _ => (exp_pos _).ne')
  have hh : squareTest p u = (fun z => factor p z.1 * z.2^2) -
      (2*u) • (fun z : ℝ × ℝ => 1*z.2^1) +
      (u^2) • (fun z : ℝ × ℝ => (1/factor p z.1)*z.2^0) := by
    funext z
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, squareTest,
      threshold, pow_zero, pow_one]
    have hf : 0 < factor p z.1 := exp_pos _
    field_simp
    ring
  rw [hh, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change atDegree D.W 2 (factor p) - 2*u*atDegree D.W 1 (fun _ => 1) +
    u^2*atDegree D.W 0 (fun a => 1/factor p a) = _
  rw [D.degree _ _ h₁, D.degree 1 _ continuousOn_const, D.degree _ _ h₂]
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.sub_self, pow_zero,
    mul_one, sub_self, mul_zero, zero_mul, add_zero, Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem split (D : PinchingLaw x B e) {p u : ℝ} (hp : -1 < p) (hu : 0 ≤ u)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hn : BinLaw (1+p) ν) (he : Rays e) :
    D.up p u + lo (betaKernel ν (1+p)) e u = D.W (squareTest p u) := by
  have := D.finite
  rw [← pinching_lower hp hn hu D.inside D.a_pos D.b_pos he D.marginal, D.square]
  have h₁ : (∑ i, upperTest p u (D.a i,D.b i)) + (∑ i, lowerTest p u (D.a i,D.b i)) =
      ∑ i, squareTest p u (D.a i,D.b i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => congrFun (test_split p u) (D.a i,D.b i)
  unfold up upperTailSum
  rw [← h₁, ← sheet_split hp D.inside u]
  ring

theorem word_layer (D : PinchingLaw x B e) {n m : ℕ} (hm : 2 ≤ m) (hp : -1 < offset n m)
    {M : ℝ} (hM : 0 ≤ M) (hb : D.R^(1+offset n m)*D.R ≤ M) :
    layer m M (D.up (offset n m)) = D.W (mon n m) := by
  have := D.finite
  have hat (i) : threshold (offset n m) (D.a i,D.b i) ≤ M := by
    unfold threshold
    rw [factor_power _ (D.a_pos i)]
    exact (mul_le_mul (rpow_le_rpow (D.a_pos i).le (D.atoms i).1.2
      (by linarith : 0 ≤ 1+offset n m)) (D.atoms i).2.2 (D.b_pos i).le
      (rpow_nonneg D.right.le _)).trans hb
  exact (upper_layer n m hm hp D.inside hM (sheet_box hp D.box hb) D.a_pos D.b_pos hat).trans
    (D.degree m (fun x => x^n) (continuous_pow _).continuousOn).symm

end PinchingLaw
#print axioms PinchingLaw.split
#print axioms PinchingLaw.word_layer
end
end RefinedBMVShift
