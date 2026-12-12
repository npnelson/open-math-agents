import SmoothSplit
import SmoothPowers
import AtomLayers

/-! Recover the word at the base input and choose a common layer cutoff. -/
namespace RefinedBMVShift.SmoothPlanar
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Set Real
noncomputable section
variable {d : ℕ} {U : Rotation d} {p : ℝ} {x V : Fin d → ℝ}

theorem cutoff (D : SmoothPlanar U p x V) (y : Fin d → ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ (∀ i, exp (y i) ≤ T) ∧
    ∀ z ∈ Icc D.l D.R ×ˢ Icc D.l D.R, threshold p z ∈ Icc 0 T := by
  have hc : ContinuousOn (threshold p) (Icc D.l D.R ×ˢ Icc D.l D.R) := by
    unfold threshold factor
    have ht := (continuous_fst (Y := ℝ) (X := ℝ)).continuousOn (s := Icc D.l D.R ×ˢ Icc D.l D.R)
    exact (continuous_exp.comp_continuousOn (continuousOn_const.mul
      (ht.log (fun _ hz => (D.lower.trans_le hz.1.1).ne')))).mul continuous_snd.continuousOn
  obtain ⟨b,hb⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hc
  obtain ⟨a,ha⟩ := (finite_range (fun i => exp (y i))).bddAbove
  refine ⟨max 0 (max a b),le_max_left _ _, fun i =>
    (ha (mem_range_self i)).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro z hz
  exact ⟨mul_nonneg (exp_pos _).le (D.lower.trans_le hz.2.1).le,
    (hb (mem_image_of_mem _ hz)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem layer_upper {n m : ℕ} (hm : 2 ≤ m) (D : SmoothPlanar U (offset n m) x V)
    {T : ℝ} (ht : 0 ≤ T)
    (hs : ∀ z ∈ Icc D.l D.R ×ˢ Icc D.l D.R, threshold (offset n m) z ∈ Icc 0 T) :
    layer m T D.upper = D.W (mon n m) := by
  let p := offset n m
  have hf : (∀ᵐ z ∂D.ζ, threshold p z ∈ Icc 0 T) := D.box.mono (fun z hz => hs z hz)
  have ha : layer m T D.atoms = ∑ i, exp (x i)^n * D.b i^m := by
    unfold atoms
    rw [layer_sum m T (fun i u => upperTest p u (exp (x i),D.b i))
      (by intro i; unfold upperTest; fun_prop)]
    exact Finset.sum_congr rfl fun i _ => layer_atom n m hm (exp (x i),D.b i)
      (exp_pos _) (D.b_pos i) (hs _ ⟨D.fst i,D.snd i⟩).2
  have hb : (∫ z, factor p z.1 * threshold p z^(m-2) ∂D.ζ) =
      ∫ z, z.1^n * z.2^(m-2) ∂D.ζ :=
    integral_congr_ae (D.box.mono fun z hz => threshold_power n m hm z (D.lower.trans_le hz.1.1))
  have hd := D.degrees m (fun t => t^n) (continuous_pow n).continuousOn
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hd
  change layer m T (fun u => D.atoms u + bulk D.ζ p u) =
    atDegree D.W m (fun t => t^n)
  rw [layer_add_parts m T (D.atoms_cont.intervalIntegrable 0 T)
    (bulk_anti D.lower D.box p).intervalIntegrable, ha, bulk_layer D.lower D.box ht hf m hm, hb, hd]

#print axioms layer_upper
end
end RefinedBMVShift.SmoothPlanar
