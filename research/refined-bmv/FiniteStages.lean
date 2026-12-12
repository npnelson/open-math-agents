import GramChart
import DegreeElevation
import RationalGrid
import WordContinuity

/-! A finite stage only evaluates rational expressions in integer digits.
The degree n is lowered *before* passing to the limit on a fixed test. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

open Filter Topology

def chartTest (p : Params d) (α β γ δ : ℕ) :=
  differenceTest (mixedMoment (firstDiag p) (secondGram p)) (leftEnd p) (rightEnd p) α β γ δ

def FiniteStage (d n : ℕ) : Prop :=
  ∀ w : Coord d → Digit n,
    let p := fun i => gridVal n (w i)
    leftEnd p < rightEnd p →
      stage (mixedMoment (firstDiag p) (secondGram p)) (leftEnd p) (rightEnd p) n

theorem continuous_left : Continuous (leftEnd (d := d)) := by
  unfold leftEnd
  fun_prop

theorem continuous_first : Continuous (firstDiag (d := d)) := by
  apply continuous_pi
  intro i
  unfold firstDiag leftEnd
  fun_prop

theorem continuous_gram : Continuous (secondGram (d := d)) := by
  have h : Continuous (gramFactor (d := d)) := by
    apply continuous_matrix
    intro i j
    simp only [gramFactor, Matrix.of_apply]
    fun_prop
  exact (continuous_left.smul continuous_const).add (h.mul h.matrix_conjTranspose)

theorem continuous_right : Continuous (rightEnd (d := d)) := by
  exact ((continuous_const.add continuous_left).add
    (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_first)).add
      (Complex.continuous_re.comp continuous_gram.matrix_trace)

theorem negative_persists (p : Params d) (hr : leftEnd p < rightEnd p) (α β γ δ : ℕ)
    (hn : chartTest p α β γ δ < 0) :
    ∀ᶠ n in atTop, ¬ FiniteStage d n := by
  let q := fun n i => gridVal n (roundDigit n (p i))
  have hm : Tendsto q atTop (𝓝 p) := mesh_limit p
  have h : Continuous (fun z : Params d => chartTest z α β γ δ) :=
    continuous_test continuous_first continuous_gram continuous_left continuous_right α β γ δ
  have hneg : ∀ᶠ n in atTop, chartTest (q n) α β γ δ < 0 :=
    ((h.tendsto _).comp hm).eventually (gt_mem_nhds hn)
  have hbox : ∀ᶠ n in atTop, leftEnd (q n) < rightEnd (q n) :=
    ((continuous_left.tendsto _).comp hm).eventually_lt ((continuous_right.tendsto _).comp hm) hr
  filter_upwards [hneg, hbox, eventually_ge_atTop (α+β), eventually_ge_atTop (γ+δ)]
    with n hx hy ha hb
  intro hs
  exact hx.not_ge ((hs (fun i => roundDigit n (p i)) hy).lower hy α β γ δ ha hb)

#print axioms negative_persists
end
end RefinedBMVShift
