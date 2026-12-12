import BetaUniform
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Positive real moments on the unit interval, closed under finite products
and pointwise limits. A single Euler quotient is a mixture of a point
mass at one and a power of a uniform random variable. -/

namespace RefinedBMVShift
open Set Real MeasureTheory Filter Topology
noncomputable section

abbrev Segment := ↥(Icc (0:ℝ) 1)
def UnitMoments (f : ℝ → ℝ) : Prop :=
  ∃ μ : ProbabilityMeasure Segment, ∀ q : ℝ, 0 < q →
    (∫ x, (x.val:ℝ)^q ∂(μ : Measure Segment)) = f q

private def topPoint : Segment := ⟨1, zero_le_one, le_rfl⟩

theorem UnitMoments.one : UnitMoments (fun _ => 1) := by
  refine ⟨⟨Measure.dirac topPoint, inferInstance⟩, fun q _ => ?_⟩
  change (∫ x : Segment, (x.val:ℝ)^q ∂Measure.dirac topPoint) = 1
  rw [integral_dirac]
  exact Real.one_rpow _

private def clip := projIcc (0:ℝ) 1 zero_le_one
private theorem clip_val {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : (clip x).val = x := by
  rw [clip, projIcc_of_mem zero_le_one h]

theorem UnitMoments.mul {f g : ℝ → ℝ} (hf : UnitMoments f) (hg : UnitMoments g) :
    UnitMoments (fun q => f q * g q) := by
  obtain ⟨μ,hμ⟩ := hf
  obtain ⟨ν,hν⟩ := hg
  let m := (μ : Measure Segment).prod (ν : Measure Segment)
  let P := fun z : Segment × Segment => clip (z.1.val * z.2.val)
  have hp : Measurable P := (continuous_projIcc.comp
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))).measurable
  have pm : IsProbabilityMeasure (m.map P) := by
    constructor
    rw [Measure.map_apply hp MeasurableSet.univ, preimage_univ]
    simp [m]
  refine ⟨⟨m.map P, pm⟩, fun q hq => ?_⟩
  change (∫ x : Segment, (x.val:ℝ)^q ∂m.map P) = f q * g q
  have hh : Continuous (fun x : Segment => x.val ^ q) :=
    (Real.continuous_rpow_const hq.le).comp continuous_subtype_val
  rw [integral_map hp.aemeasurable hh.aestronglyMeasurable, ← hμ q hq, ← hν q hq,
    ← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change (clip (z.1.val * z.2.val)).val ^ q = (z.1.val ^ q) * (z.2.val ^ q)
  rw [clip_val ⟨mul_nonneg z.1.property.1 z.2.property.1,
    mul_le_one₀ z.1.property.2 z.2.property.1 z.2.property.2⟩,
    Real.mul_rpow z.1.property.1 z.2.property.1]

theorem UnitMoments.limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, UnitMoments (f n))
    (hg : ∀ q : ℝ, 0 < q → Tendsto (fun n => f n q) atTop (𝓝 (g q))) :
    UnitMoments g := by
  unfold UnitMoments at hf
  choose μ hμ using hf
  obtain ⟨ν,hν⟩ := exists_clusterPt_of_compactSpace (map μ atTop)
  let l := 𝓝 ν ⊓ map μ atTop
  have : NeBot l := hν
  have ht : Tendsto id l (𝓝 ν) := tendsto_id.mono_left inf_le_left
  refine ⟨ν, fun q hq => ?_⟩
  let φ := BoundedContinuousFunction.mkOfCompact
    (⟨fun x : Segment => x.val ^ q, (Real.continuous_rpow_const hq.le).comp
      continuous_subtype_val⟩ : C(Segment, ℝ))
  have hv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht φ
  have hi : Tendsto (fun ρ : ProbabilityMeasure Segment =>
      ∫ x, φ x ∂(ρ : Measure Segment)) (map μ atTop) (𝓝 (g q)) := by
    rw [tendsto_map'_iff]
    exact (hg q hq).congr (fun n => (hμ n q hq).symm)
  exact tendsto_nhds_unique hv (hi.mono_left inf_le_right)

private theorem power_int (μ : Measure Segment) [IsFiniteMeasure μ] {q : ℝ} (hq : 0 < q) :
    Integrable (fun x : Segment => x.val ^ q) μ := by
  have hc : Continuous (fun x : Segment => x.val ^ q) :=
    (Real.continuous_rpow_const hq.le).comp continuous_subtype_val
  refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (rpow_nonneg x.property.1 q)]
  exact rpow_le_one x.property.1 x.property.2 hq.le

theorem UnitMoments.factor {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) :
    UnitMoments (fun q => (1+a*q)/(1+b*q)) := by
  let c := a/b
  have h₁ : 0 ≤ c := div_nonneg ha hb.le
  have h₂ : 0 ≤ 1-c := sub_nonneg.mpr ((div_le_one hb).mpr hab)
  let P := fun t : ℝ => clip (t^b)
  have hP : Measurable P :=
    (continuous_projIcc.comp (Real.continuous_rpow_const hb.le)).measurable
  let ν := (volume.restrict (Ioc (0:ℝ) 1)).map P
  have pn : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [Measure.map_apply hP MeasurableSet.univ, preimage_univ]
    simp
  let μ := ENNReal.ofReal c • Measure.dirac topPoint + ENNReal.ofReal (1-c) • ν
  have pm : IsProbabilityMeasure μ := by
    constructor
    simp [μ, ← ENNReal.ofReal_add h₁ h₂]
  refine ⟨⟨μ,pm⟩, fun q hq => ?_⟩
  have hh : Continuous (fun x : Segment => x.val ^ q) :=
    (Real.continuous_rpow_const hq.le).comp continuous_subtype_val
  have hv : (∫ x : Segment, x.val ^ q ∂ν) = 1/(1+b*q) := by
    unfold ν
    rw [integral_map hP.aemeasurable hh.aestronglyMeasurable]
    have hp : 0 < b*q := mul_pos hb hq
    calc
      _ = ∫ t in Ioc (0:ℝ) 1, t^(b*q) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        change (clip (t^b)).val ^ q = t ^ (b*q)
        rw [clip_val ⟨rpow_nonneg ht.1.le b, rpow_le_one ht.1.le ht.2 hb.le⟩,
          rpow_mul ht.1.le]
      _ = _ := by
        rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
          one_rpow, zero_rpow (by positivity), sub_zero, add_comm]
  change (∫ x : Segment, x.val ^ q ∂μ) = (1+a*q)/(1+b*q)
  unfold μ
  rw [integral_add_measure ((power_int (Measure.dirac topPoint) hq).smul_measure ENNReal.ofReal_ne_top)
      ((power_int ν hq).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, hv, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal h₁, ENNReal.toReal_ofReal h₂, show topPoint.val = 1 from rfl, one_rpow]
  unfold c
  field_simp
  ring

#print axioms UnitMoments.factor
#print axioms UnitMoments.limit
end
end RefinedBMVShift
