import CircleWeight

/-! Evaluate the finite-radius averages after factorization of the determinants.
Circle zeros are allowed, including factors whose two coefficients have equal modulus. -/
namespace RefinedBMVShift
open Filter Real Metric Topology Set MeasureTheory
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section

theorem affine_mean {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    circleAverage (fun z => Real.log ‖a+z*b‖) 0 1 = max (Real.log ‖a‖) (Real.log ‖b‖) := by
  have hf : CircleIntegrable (fun z : ℂ => Real.log ‖z+a/b‖) 0 1 :=
    MeromorphicOn.circleIntegrable_log_norm (fun z _ => by fun_prop)
  have hc : CircleIntegrable (fun _ : ℂ => Real.log ‖b‖) 0 1 := by fun_prop
  calc
    _ = circleAverage (fun z => Real.log ‖z+a/b‖ + Real.log ‖b‖) 0 1 := by
      apply circleAverage_congr_codiscreteWithin _ one_ne_zero
      filter_upwards [compl_singleton_mem_codiscreteWithin (-(a/b))] with z hz
      have hn : z + a/b ≠ 0 := by
        apply mt eq_neg_of_add_eq_zero_left
        exact hz
      rw [show a + z*b = (z+a/b)*b by field_simp; ring, norm_mul,
        Real.log_mul (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hb)]
    _ = _ := by
      rw [circleAverage_fun_add hf hc, circleAverage_const, circleAverage_log_norm_add_const_eq_posLog,
        norm_div, Real.posLog, Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
      grind

variable {d : ℕ}

def meanProd (a b : Fin d → ℂ) :=
  circleAverage (fun z => Real.log ‖∏ i, (a i+z*b i)‖) 0 1

theorem meanProd_eq {a b : Fin d → ℂ} (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    meanProd a b = ∑ i, max (Real.log ‖a i‖) (Real.log ‖b i‖) := by
  have he : ∀ᶠ z in codiscreteWithin (sphere (0:ℂ) |(1:ℝ)|), ∀ i, a i+z*b i ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [compl_singleton_mem_codiscreteWithin (-a i/b i)] with z hz
    intro hz'
    exact hz ((eq_div_iff (hb i)).mpr (eq_neg_of_add_eq_zero_right hz'))
  unfold meanProd
  calc
    _ = circleAverage (fun z => ∑ i, Real.log ‖a i+z*b i‖) 0 1 := by
      apply circleAverage_congr_codiscreteWithin _ one_ne_zero
      filter_upwards [he] with z hz
      rw [norm_prod, Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (hz i))]
    _ = _ := by
      rw [circleAverage_fun_sum (f := fun i z => Real.log ‖a i+z*b i‖)
        (fun i _ => MeromorphicOn.circleIntegrable_log_norm (fun z _ => by fun_prop))]
      exact Finset.sum_congr rfl fun i _ => affine_mean (ha i) (hb i)

def plus (h : ℝ) (e : Fin d → ℂ) (i : Fin d) := 1 + (h:ℂ)*e i
def minus (h : ℝ) (e : Fin d → ℂ) (i : Fin d) := 1 - (h:ℂ)*e i

theorem pair_means {h : ℝ} (hh : 0 < h) {e r : Fin d → ℂ}
    (hp : ∀ i, plus h e i ≠ 0) (hm : ∀ i, minus h e i ≠ 0)
    (hr : ∀ i, minus h r i ≠ 0) :
    (meanProd (plus h e) (fun i => -(plus h e i * minus h r i)) -
     meanProd (plus h e) (fun i => -minus h e i)) / h =
      circleExpression h e r := by
  rw [meanProd_eq hp (fun i => neg_ne_zero.mpr (mul_ne_zero (hp i) (hr i))),
      meanProd_eq hp (fun i => neg_ne_zero.mpr (hm i)), sub_div, Finset.sum_div,
      Finset.sum_div, circleExpression, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [norm_neg, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hp i))
      (norm_ne_zero_iff.mpr (hr i)), ← max_div_div_right hh.le]
    simp only [scaledLog, plus, minus, mul_neg, ← sub_eq_add_neg, add_div]
    grind
  · apply Finset.sum_congr rfl
    intro i _
    rw [norm_neg, ← max_div_div_right hh.le]
    simp [scaledLog,plus,minus,sub_eq_add_neg]

/-- The remaining analytic step for the line integral is to perform
the change of variables and to factor the two determinant polynomials. -/
theorem line_of_pair_means (Z : CMatrix d) {e : Fin d → ℂ} {v : Fin d → ℝ}
    (hv : rootList (Z + star Z) (fun j => (2:ℂ)*(v j:ℂ)))
    (he : ∑ j, (e j).re = ∑ j, v j)
    {h : ℕ → ℝ} (ht : Tendsto h atTop (𝓝 0)) (hn : ∀ n, 0 < h n)
    {r : ℕ → Fin d → ℂ} (hr : ∀ n, rootList (resolventPair Z (h n)) (r n))
    (ha : ∀ n i, plus (h n) e i ≠ 0) (hb : ∀ n i, minus (h n) e i ≠ 0)
    (hc : ∀ n i, minus (h n) (r n) i ≠ 0)
    (hi : ∀ n, Integrable (fun y => lineLoss Z y / (1 + (h n * y)^2)))
    (hp : ∀ n, (∫ y, lineLoss Z y / (1 + (h n * y)^2)) =
      (meanProd (plus (h n) e) (fun i => -(plus (h n) e i * minus (h n) (r n) i)) -
       meanProd (plus (h n) e) (fun i => -minus (h n) e i)) / (h n)) :
    Integrable (lineLoss Z) ∧
    (∫ y, lineLoss Z y) = (∑ j, |v j|) - ∑ j, |(e j).re| :=
  unweighted_line Z hv he ht (fun n => (hn n).ne') hr hi
    (fun n => (hp n).trans (pair_means (hn n) (ha n) (hb n) (hc n)))

#print axioms pair_means
#print axioms line_of_pair_means
end
end RefinedBMVShift
