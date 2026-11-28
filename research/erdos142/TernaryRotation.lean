import TernaryRigidity

/-! A common rotation and a small exceptional set for internal triples of parallel grids. -/

namespace Erdos142.TernaryRigidity

open Finset MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal

private def bad (r : ℝ) (k : ℤ) : Set UnitAddCircle :=
  (fun α : UnitAddCircle => k • α) ⁻¹' closedBall 0 r

private lemma bad_mass (r : ℝ) {k : ℤ} (kn : k≠0) :
    volume (bad r k) ≤ ENNReal.ofReal (2*r) := by
  change volume ((fun α : UnitAddCircle => k • α) ⁻¹' _) ≤ _
  rw [(measurePreserving_zsmul (volume : Measure UnitAddCircle) kn).measure_preimage
    measurableSet_closedBall.nullMeasurableSet, AddCircle.volume_closedBall]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

private lemma union_mass (D : Finset ℤ) (nz : 0 ∉ D) {r : ℝ} (hr : 0 ≤ r)
    (small : (D.card : ℝ) * (2*r) < 1) : volume (⋃ k ∈ D, bad r k) < 1 := by
  calc
    _ ≤ ∑ k ∈ D, volume (bad r k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ D, ENNReal.ofReal (2*r) := sum_le_sum fun k hk => bad_mass r (fun e => nz (e ▸ hk))
    _ = ENNReal.ofReal ((D.card:ℝ)*(2*r)) := by
      simp only [sum_const]; rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    _ < 1 := by simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (mul_nonneg (Nat.cast_nonneg D.card) (mul_nonneg (by norm_num) hr))).mpr small
/-- Avoid every member of a finite spectrum on the unit circle. -/
theorem avoid_spectrum (D : Finset ℤ) (nz : 0 ∉ D) {r : ℝ} (hr : 0 ≤ r)
    (small : (D.card : ℝ) * (2*r) < 1) :
    ∃ α : UnitAddCircle, ∀ k ∈ D, r < dist (k • α) 0 := by
  classical
  have total := union_mass D nz hr small
  have ne : (⋃ k ∈ D, bad r k) ≠ Set.univ := fun e =>
    total.ne ((congrArg (volume : Set UnitAddCircle → ℝ≥0∞) e).trans UnitAddCircle.measure_univ)
  obtain ⟨α,hα⟩ := Set.nonempty_compl.mpr ne
  refine ⟨α,fun k hk => lt_of_not_ge fun h => ?_⟩
  have hit : α ∈ bad r k := (mem_closedBall.mpr h : k • α ∈ closedBall (0:UnitAddCircle) r)
  exact hα (Set.mem_iUnion₂_of_mem hk hit)

variable {n : ℕ}

private def mark (x : Fin 3) : ℤ := if x=1 then 2 else -1

private lemma digit_midpoint (a b c : Fin 3)
    (eq : ((a.val:ℤ)-1)+((c.val:ℤ)-1)=((b.val:ℤ)-1)+((b.val:ℤ)-1)) :
    let u:=((b.val:ℤ)-1)-((a.val:ℤ)-1)
    (-1≤u ∧ u≤1) ∧ mark b-mark a=3*(if u=0 then (0:ℤ) else 1) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [mark] at *

/-- Three times the number of middle digits, minus the dimension. -/
def score (w : Fin n → Fin 3) : ℤ := ∑ i, mark (w i)

private lemma score_cons (a : Fin 3) (w : Fin n → Fin 3) :
    score (Fin.cons a w)=mark a+score w := by simp [score,Fin.sum_univ_succ]

theorem score_variance (n : ℕ) :
    ∑ w : Fin n → Fin 3, (score w)^2 = 2*(n:ℤ)*3^n := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).sum_comp]
    rw [Fintype.sum_prod_type_right]
    change (∑ w : Fin n → Fin 3, ∑ a : Fin 3, score (Fin.cons a w)^2)=_
    simp only [score_cons,Fin.sum_univ_three]
    have per (s : ℤ) : (mark 0+s)^2+(mark 1+s)^2+(mark 2+s)^2=3*s^2+6 := by
      rw [show mark 0 = -1 by decide, show mark 1 = 2 by decide, show mark 2 = -1 by decide]
      ring
    simp_rw [per]
    rw [sum_add_distrib,← mul_sum,ih]
    simp [pow_succ]; ring

noncomputable def exceptional (n t : ℕ) : Finset (Fin n → Fin 3) :=
  univ.filter (fun w => 3*(t:ℤ) < |2*score w|)

theorem exceptional_bound (n t : ℕ) :
    9*(t:ℤ)^2*((exceptional n t).card:ℤ) ≤ 8*(n:ℤ)*3^n := by
  classical
  have localBound (w : Fin n → Fin 3) (hw : w∈exceptional n t) :
      9*(t:ℤ)^2 ≤ 4*(score w)^2 := by
    have e := (mem_filter.mp hw).2
    have h := sq_le_sq' (by have := abs_nonneg (2*score w); omega : -|2*score w|≤3*(t:ℤ)) e.le
    rw [sq_abs] at h
    nlinarith only [h]
  calc
    _ = ∑ _w ∈ exceptional n t, 9*(t:ℤ)^2 := by simp [mul_comm]
    _ ≤ ∑ w ∈ exceptional n t, 4*(score w)^2 := sum_le_sum localBound
    _ ≤ ∑ w : Fin n → Fin 3, 4*(score w)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ = _ := by rw [← mul_sum,score_variance]; ring

def weight (u : Fin n → ℤ) : ℤ := ∑ i, if u i=0 then (0:ℤ) else 1

noncomputable def smallSteps (h : Fin n → ℤ) (t : ℕ) : Finset ℤ :=
  ((univ.filter (fun w : Fin n → Fin 3 => weight (ternary w) ≤ t)).image
    (fun w => value h (ternary w))).erase 0

private lemma in_smallSteps {h : Fin n → ℤ} {u : Fin n → ℤ} {t : ℕ}
    (box : Box 1 u) (small : weight u ≤ t) (ne : value h u ≠ 0) :
    value h u ∈ smallSteps h t := by
  classical
  let w (i : Fin n) : Fin 3 := ⟨(u i+1).toNat, by have := box i; omega⟩
  have eq : ternary w=u := by funext i; have := box i; dsimp [w,ternary]; omega
  exact mem_erase.mpr ⟨ne,mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _,eq ▸ small⟩,by rw [eq]⟩⟩

/-- The same circle point works in every translate. Either endpoint and the middle
word determine a small step whenever both are outside the exceptional set. -/
theorem rotate_internal {A : Set ℤ} {h : Fin n → ℤ} (hf : FourFree A)
    (nz : ∀ i, h i≠0) (t : ℕ) {r : ℝ} (hr : 0≤r)
    (budget : ((smallSteps h t).card:ℝ)*(2*r)<1) :
    ∃ α : UnitAddCircle, ∀ b, Complete A h b → ∀ x y z : Fin n → Fin 3,
      ∀ k : ℤ, k ≠ 0 →
      value h (ternary y)=value h (ternary x)+k →
      value h (ternary z)=value h (ternary y)+k →
      dist (k • α) 0 ≤ r → x ∈ exceptional n t ∨ y ∈ exceptional n t := by
  classical
  obtain ⟨α,sep⟩ := avoid_spectrum (smallSteps h t) (notMem_erase _ _) hr budget
  refine ⟨α,?_⟩
  intro b core x y z k kn first second close
  by_contra! good
  have boxSum (a b : Fin n → Fin 3) : Box 2 (ternary a+ternary b) := by
    intro i; have := ternary_box a i; have := ternary_box b i
    change -2≤ternary a i+ternary b i ∧ ternary a i+ternary b i≤2
    omega
  have eq := (enlarged_injective hf nz core core (boxSum x z) (boxSum y y)
    (by simp only [map_add]; omega)).2
  let u := ternary y-ternary x
  have coord (i : Fin n) : (-1≤u i ∧ u i≤1) ∧
      mark (y i) - mark (x i)=3*(if u i=0 then (0:ℤ) else 1) := by
    have e := congrFun eq i
    change ternary x i+ternary z i=ternary y i+ternary y i at e
    exact digit_midpoint _ _ _ e
  have delta : score y-score x=3*weight u := by
    rw [score,score,←sum_sub_distrib,weight,mul_sum]
    exact sum_congr rfl fun i _ => (coord i).2
  have goodScore (w : Fin n → Fin 3) (hw : w∉exceptional n t) :
      |2*score w|≤3*(t:ℤ) := by simpa [exceptional] using hw
  have small : weight u ≤ t := by
    have l := (abs_le.mp (goodScore x good.1)).1
    have r' := (abs_le.mp (goodScore y good.2)).2
    omega
  have step : value h u=k := by dsimp [u]; rw [map_sub,first]; omega
  have member := in_smallSteps (h:=h) (fun i => (coord i).1) small (step ▸ kn)
  rw [step] at member
  exact (not_lt_of_ge close) (sep k member)

/-- At the extraction radius, the same exceptional words hit all internal triples
in every parallel grid. At most one word in 72 needs to be removed. -/
theorem internal_cover {A : Set ℤ} {h : Fin n → ℤ} (hf : FourFree A)
    (nz : ∀ i, h i≠0) {t m : ℕ} (hn : 0<n) (dim : 64*n≤t^2)
    (scale : (smallSteps h t).card < 4*m) :
    72*(exceptional n t).card≤3^n ∧
    ∃ α : UnitAddCircle, ∀ b, Complete A h b → ∀ x y z : Fin n → Fin 3,
      ∀ k : ℤ, k ≠ 0 →
      value h (ternary y)=value h (ternary x)+k →
      value h (ternary z)=value h (ternary y)+k →
      dist (k • α) 0 ≤ 1/(8*(m:ℝ)) → x ∈ exceptional n t ∨ y ∈ exceptional n t := by
  constructor
  · have d : 64*(n:ℤ) ≤ (t:ℤ)^2 := by exact_mod_cast dim
    have pos : (0:ℤ)<n := by exact_mod_cast hn
    have tail := exceptional_bound n t
    have le := mul_le_mul_of_nonneg_right d (Int.natCast_nonneg (exceptional n t).card)
    have bound : (n:ℤ)*(72*((exceptional n t).card:ℤ))≤n*(3:ℤ)^n := by
      nlinarith only [le,tail]
    exact_mod_cast le_of_mul_le_mul_left bound pos
  · have hm : 0 < m := by omega
    apply rotate_internal hf nz t (by positivity)
    have s : ((smallSteps h t).card:ℝ)<4*(m:ℝ) := by exact_mod_cast scale
    field_simp
    linarith

end Erdos142.TernaryRigidity
