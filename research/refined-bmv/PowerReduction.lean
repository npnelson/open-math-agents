import PinchingReduction
import MarginalMoments

/-! All-count reduction to the ordinary-power case of positive pinching.
No additional measure property or projection on nonsmooth tests is needed. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Real Set Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section

variable {d : ℕ}

theorem spectral_power {T : CMatrix d} (h : T.IsHermitian) (k : ℕ) :
    (T^k).trace.re = ∑ i, (h.eigenvalues i)^k := by
  let U := h.eigenvectorUnitary
  have he : T = Unitary.conjStarAlgAut ℂ (CMatrix d) U (diagR h.eigenvalues) :=
    h.spectral_theorem
  conv_lhs => rw [he, ← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    show star (U : CMatrix d) * (U : CMatrix d) = 1 from U.property.1, one_mul]
  simp [diagR, diagonal_pow, trace_diagonal, Complex.re_sum, ← Complex.ofReal_pow]

variable {U : Rotation d} {p : ℝ} {x V : Fin d → ℝ}

theorem power_marginal (D : PowerSheet x (secondMatrix U p x V)) (hv : ∀ i, 0 < V i)
    (s : ℝ) (hs : 0 < s) :
    LineMarginal D.ζ s (orderedPencil U p x V s) (atomPencil D.a D.b s) := by
  have := D.finite
  let X := orderedPencil U p x V s
  let Y := atomPencil D.a D.b s
  let P := fun z : ℝ × ℝ => s*z.1+z.2
  let μ := D.ζ.map P
  have hp : Measurable P := by unfold P; fun_prop
  have hx (i) : 0 < X i := by
    obtain ⟨a,b,ha,hb,h⟩ := pencil_floor U p x V hv i
    exact (show 0 < s*a+b by positivity).trans_le (h s hs)
  have hd (k : ℕ) : (∑ i, X i^k) =
      (∑ i, Y i^k) + (k:ℝ)*(k-1:ℝ)*(∫ w, w^(k-2) ∂μ) := by
    have ht := D.powers s 1 k
    simp only [one_smul, one_mul, one_pow] at ht
    rw [show (∑ i, X i^k) = ((localPencil U p x V s)^k).trace.re from
      (spectral_power (local_hermitian U p x V s) k).symm]
    unfold μ
    rw [integral_map hp.aemeasurable (continuous_pow _).aestronglyMeasurable]
    exact ht
  have he : ∑ i, X i = ∑ i, Y i := by simpa using hd 1
  let M := s*D.R+D.R + ∑ i, X i
  have hm : s*D.R+D.R ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hx i).le)
  have hx' (i) : X i ∈ Icc 0 M :=
    ⟨(hx i).le, (Finset.single_le_sum (f := X) (fun i _ => (hx i).le)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left
      (add_nonneg (mul_nonneg hs.le D.right.le) D.right.le))⟩
  have hb (a b : ℝ) (ha : a ∈ Icc D.l D.R) (hb : b ∈ Icc D.l D.R) :
      s*a+b ∈ Icc 0 M :=
    ⟨add_nonneg (mul_nonneg hs.le (D.left.le.trans ha.1)) (D.left.le.trans hb.1),
      (add_le_add (mul_le_mul_of_nonneg_left ha.2 hs.le) hb.2).trans hm⟩
  have hy (i) : Y i ∈ Icc 0 M := hb _ _ (D.atoms i).1 (D.atoms i).2
  have hμ : ∀ᵐ w ∂μ, w ∈ Icc 0 M :=
    (ae_map_iff hp.aemeasurable measurableSet_Icc).mpr (D.support.mono fun _ h => hb _ _ h.1 h.2)
  refine marginal_of_balance hx' hy he (triangle_balance hx' hy hμ ?_)
  intro k
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat,
    show (k:ℝ)+2-1=k+1 by ring] using hd (k+2)

/-- The only outstanding input is a compactly supported positive
measure with the power identities for a positive diagonal first
matrix and an arbitrary positive definite second matrix. -/
def PowerPinching (d : ℕ) : Prop :=
  ∀ (x : Fin d → ℝ) (B : CMatrix d), B.PosDef → Nonempty (PowerSheet x B)

theorem pinching_of_powers (h : PowerPinching d) : PinchingExistence d := by
  intro U p x V hv
  obtain ⟨D⟩ := h x _ (second_positive U p x V hv)
  exact ⟨D.toPinching (power_marginal D hv)⟩

theorem quantitative_of_powers (h : PowerPinching d)
    {n m : ℕ} (hn : 0 < n) (hl : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  quantitative_of_integrated (integrated_of_pinching (pinching_of_powers h)) hn hl hm hH hK F

theorem general_of_powers (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h : PowerPinching d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_pinching d n m hd hn hm H K hH hK (pinching_of_powers h)

#check general_of_powers
#print axioms power_marginal
#print axioms quantitative_of_powers
#print axioms general_of_powers
end
end RefinedBMVShift
