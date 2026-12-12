import PowerReduction
import PositiveMoments

/-! An equivalent formulation of the missing external result using only
finite sums and signs. A test is a finite linear combination of powers
of real linear forms. Its curvature is the second derivative in b. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Real Set
open scoped ComplexOrder
noncomputable section
variable {d : ℕ}

abbrev PowerIndex := ℝ × ℝ × ℕ
def curvature (z : ℝ × ℝ) (i : PowerIndex) : ℝ :=
  i.2.1^2 * (i.2.2:ℝ) * ((i.2.2:ℝ)-1) * (i.1*z.1+i.2.1*z.2)^(i.2.2-2)

def defect (x : Fin d → ℝ) (B : CMatrix d) (a b : Fin d → ℝ) (i : PowerIndex) :=
  ((i.1 • firstMatrix x + i.2.1 • B)^i.2.2).trace.re -
    ∑ j, (i.1*a j+i.2.1*b j)^i.2.2

def box (l R : ℝ) := Icc l R ×ˢ Icc l R

/-- Only finite real sums occur in this remaining sign test. -/
def FinitePinching (d : ℕ) : Prop :=
  ∀ (x : Fin d → ℝ) (B : CMatrix d), B.PosDef →
    ∃ (a b : Fin d → ℝ) (l R : ℝ), 0 < l ∧ 0 < R ∧
      (∀ i, exp (x i) ∈ Icc l R) ∧ (∀ i, (a i,b i) ∈ box l R) ∧
      ∀ c : PowerIndex →₀ ℝ,
        (∀ z ∈ box l R, 0 ≤ Finsupp.linearCombination ℝ (curvature z) c) →
          0 ≤ Finsupp.linearCombination ℝ (defect x B a b) c

private theorem curvature_cont (i : PowerIndex) :
    Continuous (fun z => curvature z i) := by unfold curvature; fun_prop

theorem powers_of_finite (h : FinitePinching d) : PowerPinching d := by
  intro x B hB
  obtain ⟨a,b,l,R,hl,hR,hs,ha,hpos⟩ := h x B hB
  let X := ↥(box l R)
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let φ : PowerIndex → C(X,ℝ) := fun i =>
    ⟨fun z => curvature z.val i, (curvature_cont i).comp continuous_subtype_val⟩
  have hone : ∃ c : PowerIndex →₀ ℝ, Finsupp.linearCombination ℝ φ c = 1 := by
    refine ⟨Finsupp.single (0,1,2) (1/2),?_⟩
    rw [Finsupp.linearCombination_single]
    ext z
    change (1/2:ℝ)*curvature z.val (0,1,2) = 1
    norm_num [curvature]
  have hp (c : PowerIndex →₀ ℝ) (hc : 0 ≤ Finsupp.linearCombination ℝ φ c) :
      0 ≤ Finsupp.linearCombination ℝ (defect x B a b) c := by
    apply hpos c
    intro z hz
    have hv : 0 ≤ (Finsupp.linearCombination ℝ φ c) (⟨z,hz⟩ : X) := hc _
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ContinuousMap.sum_apply] at hv
    exact hv
  obtain ⟨μ,hμ,hm⟩ := positive_moments φ (defect x B a b) hone hp
  let ζ := μ.map (fun z : X => z.val)
  have hz : ∀ᵐ z ∂ζ, z ∈ box l R :=
    (ae_map_iff measurable_subtype_coe.aemeasurable
      (show MeasurableSet (box l R) from measurableSet_Icc.prod measurableSet_Icc)).mpr
        (Filter.Eventually.of_forall fun z => z.property)
  refine ⟨⟨a,b,l,R,hl,hR,hs,ha,ζ,inferInstance,hz,?_⟩⟩
  intro s t n
  have he : (∫ z, curvature z (s,t,n) ∂ζ) = defect x B a b (s,t,n) := by
    unfold ζ
    rw [integral_map measurable_subtype_coe.aemeasurable (curvature_cont _).aestronglyMeasurable]
    exact hm _
  simp only [curvature, defect, integral_const_mul] at he
  exact (sub_eq_iff_eq_add'.mp he.symm)

theorem finite_of_powers (h : PowerPinching d) : FinitePinching d := by
  intro x B hB
  obtain ⟨D⟩ := h x B hB
  refine ⟨D.a,D.b,D.l,D.R,D.left,D.right,D.spec,D.atoms,?_⟩
  intro c hc
  have he (i : PowerIndex) : defect x B D.a D.b i = ∫ z, curvature z i ∂D.ζ := by
    rcases i with ⟨s,t,n⟩
    simp only [curvature, defect, D.powers, integral_const_mul]
    ring
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, he] at hc ⊢
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ =>
    (D.compact_int (curvature_cont i).continuousOn).const_mul (c i))]
  exact integral_nonneg_of_ae (D.support.mono fun z hz => hc z hz)

theorem finite_iff_powers (d : ℕ) : FinitePinching d ↔ PowerPinching d :=
  ⟨powers_of_finite,finite_of_powers⟩

theorem general_of_finite (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h : FinitePinching d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_powers d n m hd hn hm H K hH hK (powers_of_finite h)

#check general_of_finite
#print axioms finite_iff_powers
#print axioms general_of_finite
end
end RefinedBMVShift
