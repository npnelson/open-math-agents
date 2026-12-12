import JensenLoss
import EllipticLimit

/-! A second route. The analytic identity required here only involves
a determinant on the unit circle and integration over a compact square.
Jensen's formula supplies the sign. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Real Set
open scoped ComplexOrder
noncomputable section
variable {d : ℕ}

def lossDensity (x : Fin d → ℝ) (B : CMatrix d) (u : ℝ) (z : ℝ × ℝ) :=
  jensenLoss ((firstMatrix x - z.1 • (1 : CMatrix d)) +
    (Complex.I * (u : ℂ)) • (B - z.2 • (1 : CMatrix d))) / (2 * π * u)

theorem measurable_lossDensity (x : Fin d → ℝ) (B : CMatrix d) (u : ℝ) :
    Measurable (lossDensity x B u) := by
  unfold lossDensity
  apply Measurable.div_const
  apply measurable_jensenLoss
  fun_prop

theorem lossDensity_nonneg (x : Fin d → ℝ) (B : CMatrix d) {u : ℝ} (hu : 0 < u)
    (z : ℝ × ℝ) : 0 ≤ lossDensity x B u z :=
  div_nonneg (jensenLoss_nonneg _) (by positivity)

/-- The proposed circle identity. The square is independent of u and the
atoms work in every direction. Proving this identity remains open. -/
def CircleIdentity (d : ℕ) : Prop :=
  ∀ (x : Fin d → ℝ) (B : CMatrix d), B.PosDef →
    ∃ l R : ℝ, 0 < l ∧ 0 < R ∧ (∀ i, exp (x i) ∈ Icc l R) ∧
    ∀ u : ℝ, 0 < u → IntegrableOn (lossDensity x B u) (box l R) ∧
      ∃ q : Fin d → ↥(box l R), ∀ i : PowerIndex,
        defect x B (fun j => (q j).val.1) (fun j => (q j).val.2) i =
          ∫ z in box l R, lossDensity x B u z * elliptic u z i

theorem elliptic_of_circle (h : CircleIdentity d) : EllipticPinching d := by
  intro x B hB
  obtain ⟨l,R,hl,hR,hs,H⟩ := h x B hB
  refine ⟨l,R,hl,hR,hs,fun u hu => ?_⟩
  obtain ⟨hi,q,hq⟩ := H u hu
  refine ⟨q, fun c hc => ?_⟩
  have hK : IsCompact (box l R) := isCompact_Icc.prod isCompact_Icc
  have he (i : PowerIndex) : Continuous (fun z => elliptic u z i) := by
    unfold elliptic curvature horizontal
    fun_prop
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,hq] at hc ⊢
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ =>
    (hi.mul_continuousOn (he i).continuousOn hK).const_mul (c i))]
  apply integral_nonneg_of_ae
  refine ae_restrict_of_forall_mem hK.measurableSet (fun z hz => ?_)
  have hp := mul_nonneg (lossDensity_nonneg x B hu z) (hc z hz)
  rw [Finset.mul_sum] at hp
  refine hp.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  exact mul_left_comm _ _ _

theorem powers_of_circle (h : CircleIdentity d) : PowerPinching d :=
  powers_of_finite (finite_of_elliptic (elliptic_of_circle h))

theorem general_of_circle (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : Matrix.IsHermitian H) (hK : Matrix.IsHermitian K)
    (h : CircleIdentity d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_powers d n m hd hn hm H K hH hK (powers_of_circle h)

#print CircleIdentity
#check general_of_circle
#print axioms measurable_lossDensity
#print axioms lossDensity_nonneg
#print axioms powers_of_circle
#print axioms general_of_circle
end
end RefinedBMVShift
