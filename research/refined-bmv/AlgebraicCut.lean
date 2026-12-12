import PoleExpansion
import SeparateLevels

/-! Both BMV bounds from simple-spectrum coefficient identities alone.
The positivity of the cut moments is proved in AlgebraicSigns. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}
open scoped ComplexOrder

theorem countable_of_cut (h : CutExpansion d) : CountableSigns d := by
  intro a B ha hb
  obtain ⟨p,_,_,hl,hr,ha',hy,hb'⟩ := gram_box ha hb
  let l := leftEnd p / 2
  let R := rightEnd p + 1
  have hp : 0 < l := half_pos hl
  have hbox {x : ℝ} (hx : x ∈ Icc (leftEnd p) (rightEnd p)) : x ∈ Ioo l R := by
    unfold l R
    constructor <;> linarith [hx.1,hx.2]
  refine ⟨l,R,hp,by unfold l R; linarith,fun i => Ioo_subset_Icc_self (hbox (ha' i)),
    fun i => Ioo_subset_Icc_self (hbox (hb' i)),?_⟩
  apply signs_of_distinct (fun i => hbox (ha' i))
  intro b hi hbi
  obtain ⟨c,hc⟩ := h b B hi (fun i => hp.trans (hbi i).1) hb
  let U : Rotation d := hb.1.eigenvectorUnitary
  have he : synth U hb.1.eigenvalues = B := by
    have hh := hb.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hh
    exact hh.symm
  apply hc.signs hp hbi hb.1
  · have ht := synth_psd U hb.1.eigenvalues (fun _ => l) (fun i => (hbox (hy i)).1.le)
    rwa [he,synth_const] at ht
  · have ht := synth_psd U (fun _ => R) hb.1.eigenvalues (fun i => (hbox (hy i)).2.le)
    rwa [he,synth_const] at ht

open NormedSpace in
theorem quantitative_of_cut (rep : CutExpansion d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) := by
  exact quantitative_of_smooth (smooth_of_countable (countable_of_cut rep)) hn h hm F

theorem general_of_cut (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (geom : CutExpansion d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_smooth d n m hd hn hm H K hH hK (smooth_of_countable (countable_of_cut geom))

#check general_of_cut
#print axioms quantitative_of_cut
#print axioms general_of_cut
end
end RefinedBMVShift
