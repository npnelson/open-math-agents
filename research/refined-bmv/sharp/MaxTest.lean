import GapGradient

/-! A maximum coordinate test. A small linear penalty puts the minimum
at the constant lower corner, even if the maximum is attained repeatedly. -/
namespace SharpBMV
open Finset Real Filter Set
open scoped Topology
noncomputable section
variable {m : ℕ}

def move (x : Fin m → ℝ) (i : Fin m) (t : ℝ) (l : Fin m) :=
  x l + if l = i then t else 0

@[simp] theorem move_zero (x : Fin m → ℝ) (i : Fin m) : move x i 0 = x := by
  ext l
  simp [move]

theorem move_sum (x : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    ∑ l, move x i t l = (∑ l, x l) + t := by
  simp [move,sum_add_distrib]

theorem move_dot (x : Fin m → ℝ) (i : Fin m) (t : ℝ) (k : Box m) :
    dot k (move x i t) = dot k x + K k i*t := by
  simp [dot,move,mul_add,sum_add_distrib,mul_ite]

theorem max_test (hm : 0 < m) (F : (Fin m → ℝ) → ℝ) (hc : Continuous F)
    (hd : ∀ (x : Fin m → ℝ) i, (∀ l, x l ≤ x i) →
      ∃ a : ℝ, 0 ≤ a ∧ HasDerivAt (fun t => F (move x i t)) a 0)
    (x : Fin m → ℝ) (b : ℝ) (hb : ∀ i, b ≤ x i) : F (fun _ => b) ≤ F x := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let v : Fin m → ℝ := fun _ => b
  change F v ≤ F x
  by_contra! he
  obtain ⟨ε,hε,hsmall⟩ := exists_pos_mul_lt (sub_pos.mpr he) ((∑ l, x l) - ∑ l, v l)
  let G (y : Fin m → ℝ) := F y + (∑ l, y l)*ε
  have hcont : Continuous G := hc.add ((continuous_finsetSum _ (fun i _ => continuous_apply i)).mul
    continuous_const)
  obtain ⟨y,hy,hymin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc v x).Nonempty from ⟨x,hb,le_rfl⟩) hcont.continuousOn
  have hlt : G y < G v := by
    refine lt_of_le_of_lt (hymin (show x ∈ Icc v x from ⟨hb,le_rfl⟩)) ?_
    unfold G
    linarith
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ y univ_nonempty
  have hmax (l) := hi l (mem_univ _)
  have htop : b < y i := by
    by_contra! h
    have hz : y = v := le_antisymm (fun l => (hmax l).trans h) hy.1
    exact hlt.ne (congrArg G hz)
  obtain ⟨a,ha,hder⟩ := hd y i hmax
  let f (t : ℝ) := G (move y i t)
  have hdf : HasDerivAt f (a+ε) 0 := by
    have hh := hder.add (((hasDerivAt_id' (0:ℝ)).const_add (∑ l, y l)).mul_const ε)
    simpa only [f,G,move_sum,one_mul,Pi.add_def] using hh
  have ht := (hasDerivAt_iff_tendsto_slope.mp hdf).mono_left (nhdsLT_le_nhdsNE _)
  obtain ⟨t,hts,htb⟩ := ((ht.eventually (lt_mem_nhds (by linarith : 0 < a+ε))).and
    (eventually_mem_set.mpr (Ico_mem_nhdsLT (show b-y i < 0 by linarith)))).exists
  have hmoved : move y i t ∈ Icc v x := by
    constructor
    · intro l
      by_cases hl : l = i
      · subst l; simp only [move,v,if_true]; linarith [htb.1]
      · simpa [move,hl] using hy.1 l
    · intro l
      refine le_trans ?_ (hy.2 l)
      simp only [move]
      split <;> linarith [htb.2]
  have hge : f 0 ≤ f t := by
    unfold f
    rw [move_zero]
    exact hymin hmoved
  rw [slope_def_field,sub_zero] at hts
  exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) htb.2.le)) hts

end
end SharpBMV
