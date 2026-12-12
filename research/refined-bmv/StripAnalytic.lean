import StripEdges
import Mathlib.Analysis.Complex.Hadamard

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Complex.HadamardThreeLines
noncomputable section
variable {d : ℕ}

def Good (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∃ b : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖f z‖ ≤ b

theorem good_const (c : ℂ) : Good (fun _ => c) :=
  ⟨differentiable_const _, ‖c‖, fun _ _ => le_rfl⟩

theorem Good.mul {f g : ℂ → ℂ} (hf : Good f) (hg : Good g) : Good (fun z => f z * g z) := by
  obtain ⟨hf,a,ha⟩ := hf
  obtain ⟨hg,b,hb⟩ := hg
  refine ⟨hf.mul hg, a*b, ?_⟩
  intro z hz
  rw [norm_mul]
  exact mul_le_mul (ha _ hz) (hb _ hz) (norm_nonneg _) ((norm_nonneg _).trans (ha _ hz))

theorem good_sum (f : Fin d → ℂ → ℂ) (h : ∀ i, Good (f i)) :
    Good (fun z => ∑ i, f i z) := by
  choose b hb using fun i => (h i).2
  refine ⟨Differentiable.fun_sum (fun i _ => (h i).1), ∑ i, b i, ?_⟩
  exact fun z hz => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i z hz)

def lineExp (a b : ℝ) (z : ℂ) := Complex.exp (a+z*b)

theorem line_norm (a b : ℝ) (z : ℂ) : ‖lineExp a b z‖ = Real.exp (a+z.re*b) := by
  simp [lineExp, Complex.norm_exp]

theorem good_exp (a b : ℝ) : Good (lineExp a b) := by
  refine ⟨by unfold lineExp; fun_prop, Real.exp (a+|b|), ?_⟩
  intro z hz
  rw [line_norm, Real.exp_le_exp]
  change z.re ∈ Set.Icc (0:ℝ) 1 at hz
  have he := mul_le_mul_of_nonneg_left (le_abs_self b) hz.1
  have he' := mul_le_mul_of_nonneg_right hz.2 (abs_nonneg b)
  linarith

def GoodMatrix (A : ℂ → CMatrix d) := ∀ i j, Good (fun z => A z i j)

theorem good_matrix_const (A : CMatrix d) : GoodMatrix (fun _ => A) :=
  fun _ _ => good_const _

theorem GoodMatrix.mul {A B : ℂ → CMatrix d} (ha : GoodMatrix A) (hb : GoodMatrix B) :
    GoodMatrix (fun z => A z * B z) := by
  intro i j
  simp only [mul_apply]
  exact good_sum (fun k z => A z i k * B z k j) fun k => (ha i k).mul (hb k j)

theorem strip_bound {f : ℂ → ℂ} (hf : Good f) (a b z : ℝ)
    (hz : 0 < z) (hz' : z ≤ 1) (hb : 0 ≤ b)
    (h₀ : ∀ w : ℂ, w.re = 0 → ‖f w‖ ≤ a)
    (h₁ : ∀ w : ℂ, w.re = 1 → ‖f w‖ ≤ b)
    (h : a ≤ ‖f z‖) : a ≤ b := by
  obtain ⟨hd,C,hC⟩ := hf
  have hB : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hC _ hw
  have ht := norm_le_interp_of_mem_verticalClosedStrip₀₁' f
    (show (z:ℂ) ∈ verticalClosedStrip 0 1 from ⟨hz.le,hz'⟩)
    hd.diffContOnCl hB h₀ h₁
  by_contra! hba
  have ha := hb.trans_lt hba
  have he := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hb hba hz)
    (Real.rpow_pos_of_pos ha (1-z))
  rw [← Real.rpow_add ha, sub_add_cancel, Real.rpow_one] at he
  exact (not_lt_of_ge (h.trans ht)) he

#print axioms strip_bound
end
end RefinedBMVShift
