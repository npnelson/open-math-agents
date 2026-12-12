import CircleLimit
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! A multiset proof of the spectral limit for the circle formula.
The intermediate matrices need not be normal. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set Polynomial Matrix
open scoped Matrix.Norms.Operator
noncomputable section
variable {d : ℕ}

def rootList (M : CMatrix d) (r : Fin d → ℂ) :=
  ∀ z : ℂ, (algebraMap ℂ (CMatrix d) z - M).det = ∏ j, (z-r j)

theorem rootList.unique {M : CMatrix d} {r s : Fin d → ℂ}
    (hr : rootList M r) (hs : rootList M s) :
    Finset.univ.val.map r = Finset.univ.val.map s := by
  have he : (∏ j, (X - C (r j))) = ∏ j, (X - C (s j)) := by
    apply Polynomial.funext
    intro z
    simp only [eval_prod, eval_sub, eval_X, eval_C]
    exact (hr z).symm.trans (hs z)
  rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map r), ← roots_multiset_prod_X_sub_C (Finset.univ.val.map s),
    Multiset.map_map, Multiset.map_map]
  exact congrArg Polynomial.roots he

theorem roots_subseq {M : ℕ → CMatrix d} {N : CMatrix d} {r : ℕ → Fin d → ℂ}
    (hm : Tendsto M atTop (𝓝 N)) (hr : ∀ n, rootList (M n) (r n)) :
    ∃ (w : Fin d → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (r ∘ φ) atTop (𝓝 w) ∧ rootList N w := by
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto M hm).exists_norm_le
  have hb (n : ℕ) : r n ∈ Metric.closedBall (0 : Fin d → ℂ) K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hK (M n) ⟨n,rfl⟩))).mpr
    intro j
    have : Nonempty (Fin d) := ⟨j⟩
    have he : r n j ∈ spectrum ℂ (M n) := by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, hr n,
        Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)]
      simp
    exact (spectrum.norm_le_norm_of_mem he).trans (hK (M n) ⟨n,rfl⟩)
  obtain ⟨w,_,φ,hφ,hw⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  refine ⟨w,φ,hφ,hw,fun z => ?_⟩
  have hdet : Continuous (fun T : CMatrix d => (algebraMap ℂ (CMatrix d) z - T).det) :=
    (continuous_const.sub continuous_id).matrix_det
  have hprod : Continuous (fun f : Fin d → ℂ => ∏ i, (z - f i)) := by fun_prop
  exact tendsto_nhds_unique (hdet.continuousAt.tendsto.comp (hm.comp hφ.tendsto_atTop))
    ((hprod.continuousAt.tendsto.comp hw).congr (fun k => (hr (φ k) z).symm))

theorem circle_subseq {M : ℕ → CMatrix d} {N : CMatrix d} {r : ℕ → Fin d → ℂ}
    (hm : Tendsto M atTop (𝓝 N)) (hr : ∀ n, rootList (M n) (r n))
    {h : ℕ → ℝ} (ht : Tendsto h atTop (𝓝 0)) (hn : ∀ n, h n ≠ 0)
    {e : Fin d → ℂ} {v : Fin d → ℝ} (hv : rootList N (fun j => (2:ℂ)*(v j:ℂ)))
    (he : ∑ j, (e j).re = ∑ j, v j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i => circleExpression (h (φ i)) e (r (φ i)))
      atTop (𝓝 ((∑ j, |v j|) - ∑ j, |(e j).re|)) := by
  obtain ⟨w,φ,hφ,hw,hw'⟩ := roots_subseq hm hr
  have hs := hw'.unique hv
  let u := fun j => (w j).re/2
  have hu : Finset.univ.val.map u = Finset.univ.val.map v := by
    have eq := congrArg (Multiset.map (fun a : ℂ => a.re/2)) hs
    simpa [u,Multiset.map_map,Function.comp_def] using eq
  have ha : ∑ j, u j = ∑ j, v j := congrArg Multiset.sum hu
  have hb : ∑ j, |u j| = ∑ j, |v j| := by
    have eq := congrArg (Multiset.map (fun a : ℝ => |a|)) hu
    rw [Multiset.map_map,Multiset.map_map] at eq
    exact congrArg Multiset.sum eq
  have hj (j) : w j = (2:ℂ) * (u j:ℂ) := by
    have hh : w j ∈ Finset.univ.val.map w := Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    rw [hs] at hh
    obtain ⟨k,_,hk⟩ := Multiset.mem_map.mp hh
    unfold u
    rw [← hk]
    simp
  refine ⟨φ,hφ,?_⟩
  rw [← hb]
  refine circleExpression_limit (ht.comp hφ.tendsto_atTop) (Eventually.of_forall fun n =>
    hn (φ n)) e (r := r ∘ φ) (fun j => ?_) (he.trans ha.symm)
  rw [← hj j]
  exact tendsto_pi_nhds.mp hw j

#print axioms circle_subseq
end
end RefinedBMVShift
