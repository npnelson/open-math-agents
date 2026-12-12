import GammaGrid
import BetaNormalization
import Mathlib.MeasureTheory.Integral.Prod

/-! Beta factors and independent products on (0,1]. Using all nonnegative
real moments lets us take fractional powers at the end. -/
namespace RefinedBMVShift
open Real ProbabilityTheory MeasureTheory Set
noncomputable section

def unitMoments (f : ℝ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Ioc (0:ℝ) 1) ∧
    ∀ v : ℝ, 0 ≤ v → (∫ x, x^v ∂μ) = exp (f v)

theorem unit_zero : unitMoments (fun _ => 0) := by
  refine ⟨Measure.dirac 1, inferInstance, by simp, ?_⟩
  intro v hv
  simp

theorem unit_beta {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    unitMoments (fun v => gammaDiff v a - gammaDiff v b) := by
  rcases hab.eq_or_lt with he | h
  · subst b
    simpa using unit_zero
  have hp := sub_pos.mpr h
  have hb := ha.trans h
  have hs : a+(b-a) = b := by ring
  have hn : 0 < beta a (b-a) := by
    rw [beta, hs]
    exact div_pos (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hp)) (Gamma_pos_of_pos hb)
  let ρ := fun t : ℝ => t^(a-1)*(1-t)^(b-a-1) / beta a (b-a)
  let μ := (volume.restrict (Ioo (0:ℝ) 1)).withDensity (fun t => ENNReal.ofReal (ρ t))
  have hm : ∀ v : ℝ, 0 ≤ v → (∫ x, x^v ∂μ) = exp (gammaDiff v a - gammaDiff v b) := by
    intro v hv
    have ha' : 0 < a+v := by positivity
    have hb' : 0 < b+v := by positivity
    unfold μ
    rw [integral_withDensity_eq_integral_toReal_smul
        (by unfold ρ; fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    calc
      _ = ∫ t in Ioo (0:ℝ) 1, t^(a+v-1)*(1-t)^(b-a-1) / beta a (b-a) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht₁ := ht.1
        have ht₂ := sub_pos.mpr ht.2
        have ht₃ : 0 ≤ ρ t := by unfold ρ; positivity
        rw [ENNReal.toReal_ofReal ht₃, smul_eq_mul, show a+v-1=a-1+v by ring, rpow_add ht₁]
        unfold ρ
        ring
      _ = _ := by
        rw [integral_div, beta_real_integral ha' hp, gammaDiff, gammaDiff, exp_sub,
          exp_sub, exp_sub, exp_log (Gamma_pos_of_pos ha'), exp_log (Gamma_pos_of_pos ha),
          exp_log (Gamma_pos_of_pos hb'), exp_log (Gamma_pos_of_pos hb), beta, beta,
          hs, show a+v+(b-a)=b+v by ring]
        have hg := (Gamma_pos_of_pos hp).ne'
        have hg₁ := (Gamma_pos_of_pos ha).ne'
        have hg₂ := (Gamma_pos_of_pos hb).ne'
        have hg₃ := (Gamma_pos_of_pos hb').ne'
        field_simp
  refine ⟨μ, ?_, ?_, hm⟩
  · have hh := hm 0 le_rfl
    simp only [rpow_zero, integral_const, smul_eq_mul, mul_one, Measure.real, gammaDiff,
      add_zero, sub_self, exp_zero] at hh
    constructor
    exact lt_top_iff_ne_top.mpr (fun he => by simp [he] at hh)
  · exact ((ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))).mono
      (fun _ ht => Ioo_subset_Ioc_self ht)).filter_mono
      (withDensity_absolutelyContinuous _ (fun t => ENNReal.ofReal (ρ t))).ae_le

theorem unit_add {f g : ℝ → ℝ} (hf : unitMoments f) (hg : unitMoments g) :
    unitMoments (fun v => f v + g v) := by
  obtain ⟨A,hA,a,fa⟩ := hf
  obtain ⟨B,hB,b,fb⟩ := hg
  let P := fun z : ℝ × ℝ => z.1*z.2
  have hP : Measurable P := by unfold P; fun_prop
  have ha := (Measure.quasiMeasurePreserving_fst (ν := B)).ae a
  have hb := (Measure.quasiMeasurePreserving_snd (μ := A)).ae b
  refine ⟨(A.prod B).map P, inferInstance, ?_, ?_⟩
  · apply (ae_map_iff hP.aemeasurable measurableSet_Ioc).mpr
    filter_upwards [ha,hb] with z h₁ h₂
    exact ⟨mul_pos h₁.1 h₂.1, mul_le_one₀ h₁.2 h₂.1.le h₂.2⟩
  · intro v hv
    rw [integral_map hP.aemeasurable (by fun_prop), exp_add, ← fa v hv, ← fb v hv,
        ← integral_prod_mul (fun x => x^v) (fun x => x^v)]
    apply integral_congr_ae
    filter_upwards [ha,hb] with z h₁ h₂
    exact mul_rpow h₁.1.le h₂.1.le

theorem unit_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, unitMoments (f i)) :
    unitMoments (fun v => ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using unit_zero
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using unit_add (hf i) ih

#print axioms unit_beta
#print axioms unit_sum
end
end RefinedBMVShift
