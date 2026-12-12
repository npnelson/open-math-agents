import MomentReduction
import PositiveExtension

/-! An algebraic alternative to the planar measure theorem. Positivity
of a finite sum of line powers must imply the corresponding sign for
the normalized trace differences. The coefficients may have either sign. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Set Matrix
noncomputable section
variable {d : ℕ}

def lineMon (q : ℝ × ℕ) (z : ℝ × ℝ) := (q.1*z.1+z.2)^q.2

def traceMoment (e a : ℝ → Fin d → ℝ) (q : ℝ × ℕ) :=
  ((∑ i, e q.1 i^(q.2+2)) - ∑ i, a q.1 i^(q.2+2)) / (((q.2:ℝ)+2)*((q.2:ℝ)+1))

def boxPositive (l R : ℝ) (e a : ℝ → Fin d → ℝ) : Prop :=
  ∀ c : (ℝ × ℕ) →₀ ℝ,
    (∀ z ∈ Icc l R ×ˢ Icc l R, 0 ≤ ∑ q ∈ c.support, c q * lineMon q z) →
    0 ≤ ∑ q ∈ c.support, c q * traceMoment e a q

theorem boxPositive_iff {l R : ℝ} {e a : ℝ → Fin d → ℝ}
    (ht : ∀ s, ∑ i, e s i = ∑ i, a s i) :
    boxPositive l R e a ↔ ∃ ζ : Measure (ℝ × ℝ), IsFiniteMeasure ζ ∧ boxSupport ζ l R ∧
      ∀ s : ℝ, PowerLine ζ s (e s) (a s) := by
  let K := Icc l R ×ˢ Icc l R
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hm (q : ℝ × ℕ) : Continuous (lineMon q) := by unfold lineMon; fun_prop
  constructor
  · intro hp
    let : CompactSpace K := isCompact_iff_compactSpace.mp hc
    let v := fun (q : ℝ × ℕ) (z : K) => lineMon q z.val
    have hv (q : ℝ × ℕ) : Continuous (v q) := (hm q).comp continuous_subtype_val
    have h₀ : ∃ q, ∀ z, v q z = 1 := ⟨(0,0),fun _ => pow_zero _⟩
    obtain ⟨μ,hμ,hvμ⟩ := positive_extension v hv h₀ (traceMoment e a)
      (fun c h => hp c (fun z hz => h ⟨z,hz⟩))
    have hval : Measurable (Subtype.val : K → ℝ × ℝ) := measurable_subtype_coe
    refine ⟨μ.map Subtype.val, inferInstance, ?_, fun s => ⟨ht s, fun n => ?_⟩⟩
    · change ∀ᵐ z ∂μ.map Subtype.val, z ∈ K
      exact (ae_map_iff hval.aemeasurable hc.measurableSet).mpr
        (Filter.Eventually.of_forall fun z => z.property)
    · have he : (∫ z, lineMon (s,n) z ∂μ.map Subtype.val) = traceMoment e a (s,n) := by
        rw [integral_map hval.aemeasurable (hm _).aestronglyMeasurable]
        exact hvμ _
      rw [mul_comm]
      exact (eq_div_iff (by positivity : ((n:ℝ)+2)*((n:ℝ)+1) ≠ 0)).mp he
  · rintro ⟨ζ,hζ,hb,P⟩ c h
    have hi (q : ℝ × ℕ) : Integrable (lineMon q) ζ := by
      have hz := (hm q).continuousOn.integrableOn_compact (μ := ζ) hc
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
        (show ∀ᵐ z ∂ζ, z ∈ K from hb)] at hz
    have he (q : ℝ × ℕ) : traceMoment e a q = ∫ z, lineMon q z ∂ζ := by
      rw [traceMoment, div_eq_iff (by positivity), mul_comm]
      exact ((P q.1).moments q.2).symm
    simp_rw [he, ← integral_const_mul]
    rw [← integral_finsetSum _ (fun q _ => (hi q).const_mul (c q))]
    exact integral_nonneg_of_ae (hb.mono fun z hz => h z hz)

def AlgebraicProjections (d : ℕ) : Prop :=
  ∀ (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ), (∀ i, 0 < V i) →
    ∃ (l R : ℝ) (b : Fin d → ℝ), 0 < l ∧
    (∀ i, Real.exp (x i) ∈ Icc l R) ∧ (∀ i, b i ∈ Icc l R) ∧
    (∀ s, ∑ i, orderedPencil U p x V s i = ∑ i, (s*Real.exp (x i)+b i)) ∧
    boxPositive l R (orderedPencil U p x V) (fun s i => s*Real.exp (x i)+b i)

theorem algebraic_iff : AlgebraicProjections d ↔ SmoothProjections d := by
  rw [← projections_iff]
  constructor
  · intro P U p x V hv
    obtain ⟨l,R,b,hl,hx,hb,ht,hp⟩ := P U p x V hv
    obtain ⟨ζ,hζ,box,lines⟩ := (boxPositive_iff ht).mp hp
    exact ⟨l,R,b,ζ,hl,hx,hb,hζ,box,lines⟩
  · intro P U p x V hv
    obtain ⟨l,R,b,ζ,hl,hx,hb,hζ,box,lines⟩ := P U p x V hv
    refine ⟨l,R,b,hl,hx,hb,fun s => (lines s).trace,?_⟩
    exact (boxPositive_iff (fun s => (lines s).trace)).mpr ⟨ζ,hζ,box,lines⟩

theorem general_of_algebraic (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (geom : AlgebraicProjections d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_smooth d n m hd hn hm H K hH hK (algebraic_iff.mp geom)

#print axioms algebraic_iff
#print axioms general_of_algebraic
end
end RefinedBMVShift
