import BMVCore

/-! Close the power hypothesis using the algebraic cut construction.
We keep the actual diagonal of B even in repeated eigenspaces of A. -/

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Real Set MeasureTheory Matrix
open scoped ComplexOrder
noncomputable section
variable {d : ℕ}

private theorem all_directions {a b : Fin d → ℝ} {B : CMatrix d}
    (h : ∀ s : ℝ, (s • diagR a + B).IsHermitian)
    {ζ : Measure (ℝ × ℝ)}
    (lines : ∀ s : ℝ, PowerLine ζ s (h s).eigenvalues (fun i => s*a i+b i))
    (s t : ℝ) (k : ℕ) :
    ((s • diagR a + t • B)^k).trace.re = (∑ i, (s*a i+t*b i)^k) +
      (t^2*(k:ℝ)*(k-1:ℝ)) * ∫ z, (s*z.1+t*z.2)^(k-2) ∂ζ := by
  by_cases ht : t = 0
  · subst t
    simp only [zero_smul, add_zero, smul_pow, trace_smul, Complex.smul_re, smul_eq_mul]
    simp [diagR, diagonal_pow, trace_diagonal, Complex.re_sum, ← Complex.ofReal_pow,
      mul_pow, Finset.mul_sum]
  have hm : s • diagR a + t • B = t • ((s/t) • diagR a + B) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ ht]
  have hf (x y : ℝ) (n : ℕ) : (s*x + t*y)^n = t^n * (s/t*x+y)^n := by
    rw [← mul_pow, mul_add, ← mul_assoc, mul_div_cancel₀ _ ht]
  rw [hm, smul_pow, trace_smul, Complex.smul_re, smul_eq_mul, spectral_power (h _)]
  simp_rw [hf]
  rw [← Finset.mul_sum, integral_const_mul]
  rcases k with _ | _ | k
  · simp
  · simpa using congrArg (fun v : ℝ => t * v) (lines (s/t)).trace
  · have he := (lines (s/t)).moments k
    rw [sub_eq_iff_eq_add'.mp he.symm, show k+1+1=k+2 by rfl, Nat.add_sub_cancel, pow_add t]
    push_cast
    ring

/-- Polynomial pinching with explicitly prescribed atoms and no spectrum restrictions. -/
theorem diagonal_power_sheet (x : Fin d → ℝ) (B : CMatrix d) (hB : B.PosDef) :
    ∃ D : PowerSheet x B, D.a = (fun i => exp (x i)) ∧ D.b = (fun i => (B i i).re) := by
  let a := fun i => exp (x i)
  let b := fun i => (B i i).re
  have ha : (diagR a).IsHermitian := by simp [IsHermitian, diagR]
  have h (s : ℝ) : (s • diagR a + B).IsHermitian :=
    (ha.smul (show IsSelfAdjoint s from rfl)).add hB.1
  obtain ⟨l,R,hl,hr,hx,hb,hs⟩ := all_word_signs d a B (fun i => exp_pos _) hB
  have hp : boxPositive l R (fun s => (h s).eigenvalues) (fun s i => s*a i+b i) :=
    positive_of_signs hr ((wordSigns_iff _ _ _).mp hs) (spectral_moments a B h)
  obtain ⟨ζ,hζ,hbox,hline⟩ := (boxPositive_iff
    (e := fun s => (h s).eigenvalues) (a := fun s i => s*a i+b i)
    (fun s => lines_trace a B s (h s))).mp hp
  exact ⟨⟨a,b,l,R,hl,hl.trans hr,hx,fun i => ⟨hx i,hb i⟩,ζ,hζ,hbox,
    all_directions h hline⟩,rfl,rfl⟩

theorem power_pinching (d : ℕ) : PowerPinching d := by
  intro x B hB
  obtain ⟨D,_,_⟩ := diagonal_power_sheet x B hB
  exact ⟨D⟩

theorem finite_pinching (d : ℕ) : FinitePinching d :=
  finite_of_powers (power_pinching d)

/-- The Euler law and one-sided transfer give a second deduction from the cut signs. -/
theorem lower_via_powers (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_powers d n m hd hn hm H K hH hK (power_pinching d)

#check diagonal_power_sheet
#check lower_via_powers
#print axioms diagonal_power_sheet
#print axioms power_pinching
#print axioms finite_pinching
#print axioms lower_via_powers
end
end RefinedBMVShift
