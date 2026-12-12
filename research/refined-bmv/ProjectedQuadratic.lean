import ContinuousMoments

/-! Derive all three quadratic evaluations from positivity and polynomial projections
in the local eigenbasis, with no diagonalization or simplicity assumptions on B. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Real Set
noncomputable section
variable {d : ℕ}

def firstMatrix (x : Fin d → ℝ) := diagR (fun i => exp (x i))
def secondMatrix (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) :=
  diagR (roots p x) * synth U V * diagR (roots p x)

theorem second_matrix_entry (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) (i j : Fin d) :
    secondMatrix U p x V i j = secondEntry U p x V i j := by
  unfold secondMatrix secondEntry
  unfold diagR
  rw [mul_diagonal, diagonal_mul, synth_apply, Complex.ofReal_mul]
  ring

theorem second_hermitian (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) :
    (secondMatrix U p x V).IsHermitian := by
  unfold IsHermitian secondMatrix synth
  have he (y : Fin d → ℝ) : (diagR y)ᴴ = diagR y := by simp [diagR]
  simp only [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose, he, Matrix.mul_assoc]

structure PositiveProjection (W : Functional) (x : Fin d → ℝ) (B : CMatrix d) : Prop where
  lines : powerLines W (firstMatrix x) B
  interval : ∃ l h : ℝ, 0 < l ∧ (∀ i, exp (x i) ∈ Icc l h) ∧
    positiveAt W 0 (Icc l h) ∧ positiveAt W 2 (Icc l h)

theorem projected_quadratic {W : Functional} {x V : Fin d → ℝ} {p : ℝ} {U : Rotation d}
    (hw : PositiveProjection W x (secondMatrix U p x V)) :
    QuadraticRule U p x V W := by
  obtain ⟨l,h,hl,hx,h₀,h₂⟩ := hw.interval
  have hg : ContinuousOn (factor p) (Icc l h) := by
    unfold factor
    have hh : ContinuousOn Real.log (Icc l h) :=
      continuousOn_id.log (fun a ha => (hl.trans_le ha.1).ne')
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hh)
  have hf : ContinuousOn (fun a => 1/factor p a) (Icc l h) :=
    continuousOn_const.div hg (fun _ _ => (exp_pos _).ne')
  constructor
  · rw [zero_continuous hx hw.lines h₀ _ hf]
    apply Finset.sum_congr rfl
    intro i _
    unfold roots rootT factor
    rw [log_exp, one_div, ← Real.exp_neg, pow_two, ← Real.exp_add]
    congr 1
    ring
  · have he := hw.lines 0 1 1
    simpa [trace, Complex.re_sum, second_matrix_entry] using he
  · rw [second_continuous hx (second_hermitian U p x V) hw.lines h₂ _ hg, segEval]
    simp_rw [second_matrix_entry]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    let z := linePt (exp (x i)) (exp (x j)) t
    have hz : 0 < z := by
      unfold z linePt
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr (hx j).1),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (hx i).1)]
    change factor p z = z^(1+p)
    rw [rpow_def_of_pos hz, factor, mul_comm]

#print axioms projected_quadratic
end
end RefinedBMVShift
