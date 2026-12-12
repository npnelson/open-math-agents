import SpectralLimit

/-! From the exact Cauchy weighted determinant equality to its line integral.
Fatou first gives integrability without an a priori integrable majorant.
Then dominated convergence identifies the integral. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology MeasureTheory Matrix Real
noncomputable section
variable {d : ℕ}

theorem remove_weight {h : ℕ → ℝ} (ht : Tendsto h atTop (𝓝 0))
    {f : ℝ → ℝ} (hp : ∀ y, 0 ≤ f y) {a : ℝ}
    (hi : ∀ n, Integrable (fun y => f y / (1 + (h n * y)^2)))
    (ha : Tendsto (fun n => ∫ y, f y / (1 + (h n * y)^2)) atTop (𝓝 a)) :
    Integrable f ∧ (∫ y, f y) = a := by
  let g := fun n y => f y / (1 + (h n * y)^2)
  have hg (n y) : 0 ≤ g n y := div_nonneg (hp y) (by positivity)
  have hv : ∀ᵐ y, Tendsto (fun n => g n y) atTop (𝓝 (f y)) := by
    refine Eventually.of_forall fun y => ?_
    have hh := ((ht.mul_const y).pow 2).const_add (1:ℝ)
    simp only [zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero] at hh
    simpa only [div_one] using! (tendsto_const_nhds (x := f y)).div hh one_ne_zero
  have he : Tendsto (fun n => ∫⁻ y, ‖g n y‖ₑ) atTop (𝓝 (ENNReal.ofReal a)) := by
    refine (ENNReal.tendsto_ofReal ha).congr fun n => ?_
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    simp only [Real.norm_of_nonneg (hg n _),g]
  have hf : Integrable f := integrable_of_tendsto hv (fun n => (hi n).aestronglyMeasurable)
    (he.liminf_eq ▸ ENNReal.ofReal_ne_top)
  refine ⟨hf,tendsto_nhds_unique (tendsto_integral_of_dominated_convergence f
    (fun n => (hi n).aestronglyMeasurable) hf (fun n => ?_) hv) ha⟩
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_of_nonneg (hg n y)]
  exact div_le_self (hp y) (le_add_of_nonneg_right (sq_nonneg _))

def resolventPair (Z : CMatrix d) (h : ℝ) :=
  (1 + (h:ℂ) • Z)⁻¹ * (Z + star Z)

theorem resolventPair_limit (Z : CMatrix d) :
    Tendsto (resolventPair Z) (𝓝 0) (𝓝 (Z + star Z)) := by
  have hi : ContinuousAt Inv.inv (1 : CMatrix d) := by
    apply continuousAt_matrix_inv
    rw [Matrix.det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have hx : Continuous (fun h : ℝ => (1 : CMatrix d) + (h:ℂ) • Z) := by fun_prop
  have ht := hx.tendsto 0
  simp only [Complex.ofReal_zero,zero_smul,add_zero] at ht
  simpa only [inv_one,one_mul] using! (hi.tendsto.comp ht).mul_const (Z + star Z)

def lineLoss (Z : CMatrix d) (y : ℝ) :=
  jensenLoss (Z - (Complex.I * (y:ℂ)) • (1 : CMatrix d)) / π

theorem unweighted_line (Z : CMatrix d) {e : Fin d → ℂ} {v : Fin d → ℝ}
    (hv : rootList (Z + star Z) (fun j => (2:ℂ)*(v j:ℂ)))
    (he : ∑ j, (e j).re = ∑ j, v j)
    {h : ℕ → ℝ} (ht : Tendsto h atTop (𝓝 0)) (hn : ∀ n, h n ≠ 0)
    {r : ℕ → Fin d → ℂ} (hr : ∀ n, rootList (resolventPair Z (h n)) (r n))
    (hi : ∀ n, Integrable (fun y => lineLoss Z y / (1 + (h n * y)^2)))
    (ha : ∀ n, (∫ y, lineLoss Z y / (1 + (h n * y)^2)) = circleExpression (h n) e (r n)) :
    Integrable (lineLoss Z) ∧
    (∫ y, lineLoss Z y) = (∑ j, |v j|) - ∑ j, |(e j).re| := by
  obtain ⟨φ,hφ,hp⟩ := circle_subseq ((resolventPair_limit Z).comp ht) hr ht hn hv he
  exact remove_weight (ht.comp hφ.tendsto_atTop)
    (fun _ => div_nonneg (jensenLoss_nonneg _) pi_pos.le) (fun n => hi (φ n))
    (hp.congr fun n => (ha (φ n)).symm)

#check unweighted_line
#print axioms unweighted_line
end
end RefinedBMVShift
