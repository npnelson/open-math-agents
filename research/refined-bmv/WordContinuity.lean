import WordMoments
import BoxDifferences

/-! Continuity is only needed at each fixed choice of the four degrees. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable {X : Type} [TopologicalSpace X]

theorem continuous_word {A B : X → CMatrix d} (ha : Continuous A) (hb : Continuous B)
    {n : ℕ} (s : Finset (Fin n)) : Continuous (fun x => word (A x) (B x) s) := by
  let f := fun j : Fin n => if j ∈ s then A else B
  have hf (j : Fin n) : Continuous (f j) := by unfold f; split <;> assumption
  have he : (fun x => word (A x) (B x) s) =
      fun x => ((List.ofFn (fun j : Fin n => j)).map (fun j => f j x)).prod := by
    funext x
    rw [word, List.map_ofFn]
    congr 2
    funext j
    unfold f
    simp [ite_apply]
  rw [he]
  exact continuous_list_prod _ (fun i _ => hf i)

theorem continuous_mixed {a : X → Fin d → ℝ} {B : X → CMatrix d}
    (ha : Continuous a) (hb : Continuous B) (j k : ℕ) :
    Continuous (fun x => mixedMoment (a x) (B x) j k) := by
  have hd : Continuous (fun x => diagR (a x)) :=
    (continuous_pi fun i => Complex.continuous_ofReal.comp ((continuous_apply i).comp ha)).matrix_diagonal
  unfold mixedMoment wordLoss averageTrace
  apply Continuous.div_const
  apply Continuous.sub
  · apply Continuous.div_const
    exact continuous_finsetSum _ (fun s _ => Complex.continuous_re.comp (continuous_word hd hb s).matrix_trace)
  · exact continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp ha).pow _).mul ((Complex.continuous_re.comp (hb.matrix_elem i i)).pow _)

def momentCont (M : X → MomentArray) := ∀ j k, Continuous (fun x => M x j k)

theorem momentCont.dx {M : X → MomentArray} {u v : X → ℝ} (h : momentCont M)
    (hu : Continuous u) (hv : Continuous v) (n : ℕ) :
    momentCont (fun x => (RefinedBMVShift.dx (u x) (v x))^[n] (M x)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro j k
    simp only [Function.iterate_succ_apply', RefinedBMVShift.dx]
    exact (hu.mul (ih (j+1) k)).add (hv.mul (ih j k))

theorem momentCont.dy {M : X → MomentArray} {u v : X → ℝ} (h : momentCont M)
    (hu : Continuous u) (hv : Continuous v) (n : ℕ) :
    momentCont (fun x => (RefinedBMVShift.dy (u x) (v x))^[n] (M x)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro j k
    simp only [Function.iterate_succ_apply', RefinedBMVShift.dy]
    exact (hu.mul (ih j (k+1))).add (hv.mul (ih j k))

theorem continuous_test {a : X → Fin d → ℝ} {B : X → CMatrix d} {l R : X → ℝ}
    (ha : Continuous a) (hb : Continuous B) (hl : Continuous l) (hr : Continuous R)
    (α β γ δ : ℕ) :
    Continuous (fun x => differenceTest (mixedMoment (a x) (B x)) (l x) (R x) α β γ δ) := by
  have hm : momentCont (fun x => mixedMoment (a x) (B x)) := continuous_mixed ha hb
  exact ((((hm.dy (continuous_const (y := (-1:ℝ))) hr δ).dy
    (continuous_const (y := (1:ℝ))) hl.neg γ).dx (continuous_const (y := (-1:ℝ))) hr β).dx
    (continuous_const (y := (1:ℝ))) hl.neg α) 0 0

#print axioms continuous_test
end
end RefinedBMVShift
