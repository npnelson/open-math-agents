import BetaPrimitive
import DifferenceSwap

/-! The scalar-to-matrix step from a smooth projection. There is no
projection assumption for hinges or for the beta kernel. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter Real
noncomputable section
variable {p u l R : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
  {ζ : Measure (ℝ × ℝ)} [IsFiniteMeasure ζ]

theorem factor_int (p : ℝ) (hl : 0 < l) (hb : boxSupport ζ l R) :
    Integrable (fun z => factor p z.1) ζ := by
  have hc : ContinuousOn (fun z : ℝ × ℝ => factor p z.1) (Icc l R ×ˢ Icc l R) := by
    unfold factor
    have ht := (continuous_fst (Y := ℝ) (X := ℝ)).continuousOn (s := Icc l R ×ˢ Icc l R)
    exact continuous_exp.comp_continuousOn (continuousOn_const.mul
      (ht.log (fun _ hz => (hl.trans_le hz.1.1).ne')))
  have hi := hc.integrableOn_compact (μ := ζ) (isCompact_Icc.prod isCompact_Icc)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ z ∂ζ, z ∈ Icc l R ×ˢ Icc l R from hb)] at hi

private theorem betaJ_ray (hp : -1 < p) (h : BinLaw (1+p) ν) (hu : 0 ≤ u)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun s => betaJ ν p u s (s*a+b)) slopes ∧
    (∫ s, betaJ ν p u s (s*a+b) ∂slopes) = sqLow (factor p a) u b := by
  refine ⟨(outer_integrable (by linarith : 0 < 1+p) h hu (e := fun s => s*a+b)
    (by fun_prop) ⟨a,b,ha,hb,fun _ _ => le_rfl⟩).const_mul _, ?_⟩
  rcases hu.eq_or_lt with he|he
  · subst u
    have hc : 0 ≤ factor p a*b := mul_nonneg (exp_pos _).le hb.le
    simp [betaJ, betaKernel, sqLow, max_eq_right (neg_nonpos.mpr hc)]
  · have hc : factor p a = a^(1+p) := by rw [factor, rpow_def_of_pos ha, mul_comm]
    rw [hc]
    exact square_hinge (by linarith : 0 < 1+p) h ha hb he

variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {e : ℝ → ι → ℝ}

theorem smooth_trace (hp : -1 < p) (h : BinLaw (1+p) ν) (hu : 0 ≤ u)
    (hl : 0 < l) (hb : boxSupport ζ l R) (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < b i)
    (proj : ∀ s, 0 < s → SmoothLine ζ s (e s) (fun i => s*a i+b i))
    (he : Integrable (lineSum (betaJ ν p u) e) slopes) :
    lo (betaKernel ν (1+p)) e u = (∑ i, lowerTest p u (a i,b i)) +
      ∫ z, strictMass (factor p) u z ∂ζ := by
  let J := betaJ ν p u
  let d := fun s i => s*a i+b i
  have hdi (i : ι) := (betaJ_ray hp h hu (ha i) (hd i)).1
  have hds : Integrable (lineSum J d) slopes := integrable_finsetSum _ (fun i _ => hdi i)
  have hei : (∫ s, lineSum J d s ∂slopes) = ∑ i, lowerTest p u (a i,b i) := by
    unfold lineSum J d
    rw [integral_finsetSum _ (fun i _ => hdi i)]
    exact Finset.sum_congr rfl fun i _ => (betaJ_ray hp h hu (ha i) (hd i)).2
  have hint (n : ℕ) : Integrable (Function.uncurry (diffLine J (stepSize n))) (slopes.prod ζ) :=
    diff_integrable (fun _ hc => shifted_integrable hp h hu hl hb hc) (step_pos n)
  have h₁ := smooth_limit proj (fun _ => betaJ_cont hp h u) (fun _ => betaJ_anti hp h u)
    (fun s _ => betaJ_pos ν hp u s) he hds step_pos step_lim hint
  have h₂ := hinge_limit (by unfold factor; fun_prop : Measurable (factor p))
    (fun x => exp_pos _) (factor_int p hl hb) u
  have heq (n : ℕ) : (∫ s, ∫ z, diffLine J (stepSize n) s z ∂ζ ∂slopes) =
      ∫ z, delta2 (stepSize n) (sqLow (factor p z.1) u) z.2 ∂ζ := by
    rw [integral_integral_swap (hint n)]
    apply integral_congr_ae
    filter_upwards [hb] with z hz
    have ha' := hl.trans_le hz.1.1
    have hb' := hl.trans_le hz.2.1
    apply diff_integral (step_pos n)
    · intro c hc
      simp only [add_assoc]
      exact (betaJ_ray hp h hu ha' (by positivity : 0 < z.2+c)).1
    · intro c hc
      simp only [add_assoc]
      exact (betaJ_ray hp h hu ha' (by positivity : 0 < z.2+c)).2
  have ht := tendsto_nhds_unique (h₁.congr' (Eventually.of_forall heq)) h₂
  rw [hei] at ht
  exact (sub_eq_iff_eq_add'.mp ht)

#print axioms smooth_trace
end
end RefinedBMVShift
