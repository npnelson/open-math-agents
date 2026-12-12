import CycleSharp
import Positive

/-! With two labels, the total weight of every permutation orbit is
nonnegative. This uses the unrestricted lower bound for the compressed
positive matrices, extended to singular inputs by continuity. -/
namespace SharpBMV
open Finset Matrix NormedSpace RefinedBMVShift Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d m : ℕ} {A B : CMatrix d}

theorem average_nonneg_pd (ha : A.PosDef) (hb : B.PosDef) (n m : ℕ) :
    0 ≤ averageTrace n m A B := by
  let J := (n:ℝ) • cfc Real.log A + (m:ℝ) • cfc Real.log B
  have hx : IsSelfAdjoint (cfc Real.log A) := IsSelfAdjoint.log (a := A)
  have hy : IsSelfAdjoint (cfc Real.log B) := IsSelfAdjoint.log (a := B)
  have hs : IsSelfAdjoint J :=
    ((IsSelfAdjoint.all (n:ℝ)).smul hx).add ((IsSelfAdjoint.all (m:ℝ)).smul hy)
  have hl := positive_all ha hb n m 0
  apply le_trans _ hl.2.1
  refine add_nonneg ?_ hl.1
  change 0 ≤ (cfc Real.exp J).trace.re
  rw [CFC.real_exp_eq_normedSpace_exp hs]
  exact (Complex.nonneg_iff.mp (exp_positive
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr hs)).posSemidef.trace_nonneg).1

theorem average_nonneg (ha : A.PosSemidef) (hb : B.PosSemidef) (n m : ℕ) :
    0 ≤ averageTrace n m A B := by
  let R (X : CMatrix d) (t : ℝ) := t • (1 : CMatrix d) + X
  have hc (X : CMatrix d) : Continuous (R X) := by unfold R; fun_prop
  have ht : Continuous (fun t => averageTrace n m (R A t) (R B t)) := by
    unfold averageTrace
    exact (continuous_finsetSum _ fun s _ =>
      Complex.continuous_re.comp (continuous_word (hc A) (hc B) s).matrix_trace).div_const _
  have hp : 0 ≤ averageTrace n m (R A 0) (R B 0) := by
    apply ge_of_tendsto ((ht.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have he := (show (1 : CMatrix d).PosDef from PosDef.one).smul (show (0:ℝ) < t from ht')
    exact average_nonneg_pd (he.add_posSemidef ha) (he.add_posSemidef hb) n m
  simpa [R] using hp

def sites (f : Fin m → Bool) := univ.filter (fun l => f l = true)

theorem permute {f g : Fin m → Bool} (h : (sites f).card = (sites g).card) :
    ∃ e : Equiv.Perm (Fin m), g ∘ e = f := by
  let p := fun l => f l = true
  let q := fun l => g l = true
  have ht : Fintype.card {l // p l} = Fintype.card {l // q l} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h
  have hf : Fintype.card {l // ¬p l} = Fintype.card {l // ¬q l} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,ht]
  let u := Fintype.equivOfCardEq ht
  let v := Fintype.equivOfCardEq hf
  refine ⟨(Equiv.sumCompl p).symm.trans ((Equiv.sumCongr u v).trans (Equiv.sumCompl q)), ?_⟩
  funext l
  by_cases hl : p l
  · simp only [Function.comp_apply,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hl]
    exact (u ⟨l,hl⟩).property.trans hl.symm
  · simp only [Function.comp_apply,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg hl]
    exact (Bool.eq_false_iff.mpr (v ⟨l,hl⟩).property).trans (Bool.eq_false_iff.mpr hl).symm

theorem orbit_sum (P : Bool → CMatrix d) (hp : ∀ b, (P b).PosSemidef)
    (m n : ℕ) (hn : n ≤ m) :
    0 ≤ ∑ f : Fin m → Bool with (sites f).card = n, cycle P f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have he := bool_mean (P true) (P false) n k
  rw [Complex.div_natCast_re, Complex.re_sum] at he
  have ht := (average_nonneg (hp true) (hp false) n k).trans_eq he.symm
  have hc : (0:ℝ) < (n+k).choose n := by exact_mod_cast Nat.choose_pos (by omega : n ≤ n+k)
  have hh := (le_div_iff₀ hc).mp ht
  rw [zero_mul] at hh
  refine hh.trans_eq (sum_congr rfl fun f _ => ?_)
  have hf (i : Fin (n+k)) : (if f i then P true else P false) = P (f i) := by cases f i <;> rfl
  simp only [cycle,hf]

theorem boolean_positive (P : Bool → CMatrix d) (hp : ∀ b, (P b).PosSemidef) (m : ℕ) :
    PositiveCycles P m := by
  intro w hw he
  have h (f : Fin m → Bool) (_ : f ∈ univ) : (sites f).card ∈ range (m+1) := by
    rw [mem_range,Nat.lt_succ_iff]
    simpa using card_le_univ (sites f)
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_nonneg fun n hn => ?_
  by_cases hh : (univ.filter (fun f : Fin m → Bool => (sites f).card = n)).Nonempty
  · obtain ⟨f,hf⟩ := hh
    refine le_trans (mul_nonneg (hw f) (orbit_sum P hp m n (Nat.le_of_lt_succ (mem_range.mp hn)))) ?_
    rw [mul_sum]
    apply le_of_eq
    refine sum_congr rfl fun g hg => ?_
    obtain ⟨e,hg'⟩ := permute ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm)
    rw [← hg',he]
  · rw [not_nonempty_iff_eq_empty.mp hh,sum_empty]
end
end SharpBMV
#print axioms SharpBMV.boolean_positive
