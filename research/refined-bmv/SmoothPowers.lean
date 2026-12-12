import SmoothPlanar

/-! Polynomial projections and positivity follow from the same smooth
line data used to transfer the beta kernel. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Set Real Matrix
noncomputable section
variable {d : ℕ} {U : Rotation d} {p : ℝ} {x V : Fin d → ℝ}

private theorem powerJet (c : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun v : ℝ => c*v^n) (c*n*t^(n-1)) t := by
  simpa only [Pi.pow_apply, mul_one, mul_assoc] using
    (((hasDerivAt_id' t).pow n).const_mul c)

private theorem trace_spectrum {A : CMatrix d} (h : A.IsHermitian) (n : ℕ) :
    (A^n).trace.re = ∑ i, h.eigenvalues i ^ n := by
  let U := h.eigenvectorUnitary
  let g := Unitary.conjStarAlgAut ℂ (CMatrix d) U
  have ht (B : CMatrix d) : (g B).trace = B.trace := by
    rw [show g B = (U : CMatrix d) * B * star (U : CMatrix d) from
      Unitary.conjStarAlgAut_apply _ _, Matrix.trace_mul_cycle,
      show star (U : CMatrix d) * (U : CMatrix d) = 1 from U.property.1, Matrix.one_mul]
  have he : A = g (diagR h.eigenvalues) := h.spectral_theorem
  conv_lhs => rw [he, ← map_pow, ht]
  simp [diagR, diagonal_pow, trace_diagonal, Complex.re_sum, ← Complex.ofReal_pow]

namespace SmoothPlanar
variable (D : SmoothPlanar U p x V)

theorem degrees (n : ℕ) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc D.l D.R)) :
    atDegree D.W n f = (∑ i, f (exp (x i))*D.b i^n) +
      (n:ℝ)*((n-1:ℕ):ℝ) * ∫ z, f z.1*z.2^(n-2) ∂D.ζ := by
  let g : Tests := fun z => f z.1*n*z.2^(n-1)
  let j : Tests := fun z => (n:ℝ)*((n-1:ℕ):ℝ)*(f z.1*z.2^(n-2))
  have hj : Integrable j D.ζ := by
    apply D.int_box
    exact continuousOn_const.mul ((hf.comp continuous_fst.continuousOn (fun _ hz => hz.1)).mul
      (continuous_snd.pow _).continuousOn)
  have h₂ (a b : ℝ) : HasDerivAt (fun t => g (a,t)) (j (a,b)) b := by
    have he : j (a,b) = f a*n*((n-1:ℕ):ℝ)*b^(n-1-1) := by unfold j; rw [Nat.sub_sub]; ring
    rw [he]
    exact powerJet (f a*n) (n-1) b
  rw [atDegree, D.evaluate _ g j (fun a b => powerJet (f a) n b) h₂ hj]
  unfold j
  rw [integral_const_mul]

theorem line_power (s : ℝ) (n : ℕ) :
    D.W (fun z => (s*z.1+z.2)^n) = ((localPencil U p x V s)^n).trace.re := by
  let f := fun t : ℝ => t^n
  let g := fun t : ℝ => (n:ℝ)*t^(n-1)
  let j := fun t : ℝ => (n:ℝ)*((n-1:ℕ):ℝ)*t^(n-2)
  have hg (b : ℝ) : HasDerivAt f (g b) b := by
    simpa only [one_mul] using powerJet 1 n b
  have hj (b : ℝ) : HasDerivAt g (j b) b := by
    simpa only [Nat.sub_sub] using powerJet n (n-1) b
  have hc : Continuous j := by unfold j; fun_prop
  have hi : Integrable (fun z : ℝ × ℝ => j (s*z.1+z.2)) D.ζ :=
    D.int_box (by fun_prop)
  have h₁ (a b : ℝ) : HasDerivAt (fun t => f (s*a+t)) (g (s*a+b)) b :=
    (hg _).comp_const_add (s*a) b
  have h₂ (a b : ℝ) : HasDerivAt (fun t => g (s*a+t)) (j (s*a+b)) b :=
    (hj _).comp_const_add (s*a) b
  rw [trace_spectrum (local_hermitian U p x V s),
    D.evaluate _ (fun z => g (s*z.1+z.2)) (fun z => j (s*z.1+z.2)) h₁ h₂ hi,
    D.lines s _ _ _ hg hj hc, add_sub_cancel]
  rfl

theorem positive_degree (n : ℕ) : positiveAt D.W n (Icc D.l D.R) := by
  intro f hf hn
  rw [D.degrees n f hf]
  refine add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hn _ (D.fst i))
    (pow_nonneg (D.b_pos i).le _)) (mul_nonneg (by positivity) (integral_nonneg_of_ae ?_))
  exact D.box.mono fun z hz => mul_nonneg (hn _ hz.1) (pow_nonneg (D.lower.trans_le hz.2.1).le _)

theorem ordinary : PositiveProjection D.W x (secondMatrix U p x V) := by
  refine ⟨?_, D.l,D.R,D.lower,D.fst,D.positive_degree 0,D.positive_degree 2⟩
  intro s t n
  by_cases ht : t = 0
  · subst t
    have he := D.degrees 0 (fun a => (s*a)^n) (by fun_prop)
    simp [atDegree] at he
    simp only [zero_mul, add_zero, zero_smul]
    rw [he, smul_pow, trace_smul]
    rw [Complex.smul_re, smul_eq_mul]
    simp [firstMatrix, diagR, diagonal_pow, trace_diagonal, Complex.re_sum, ← Complex.ofReal_pow,
      mul_pow, Finset.mul_sum, -Complex.ofReal_exp]
  have he : (fun z : ℝ × ℝ => (s*z.1+t*z.2)^n) = t^n • (fun z => (s/t*z.1+z.2)^n) := by
    funext z
    rw [Pi.smul_apply, smul_eq_mul, ← mul_pow, mul_add, ← mul_assoc, mul_div_cancel₀ _ ht]
  have hm : s • firstMatrix x + t • secondMatrix U p x V =
      t • localPencil U p x V (s/t) := by
    rw [localPencil, smul_add, smul_smul, mul_div_cancel₀ _ ht]
  rw [he, map_smul, D.line_power, hm, smul_pow, trace_smul]
  rw [Complex.smul_re]

#print axioms ordinary
end SmoothPlanar
end
end RefinedBMVShift
