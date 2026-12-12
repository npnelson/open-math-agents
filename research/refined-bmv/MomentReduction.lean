import PolynomialProjection
import SmoothReduction

/-! A second formulation of the remaining input using just ordinary
moments of a compact positive measure. Equivalent to SmoothProjections. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Set Matrix
noncomputable section
variable {d : ℕ}

def PowerProjections (d : ℕ) : Prop :=
  ∀ (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ), (∀ i, 0 < V i) →
    ∃ (l R : ℝ) (b : Fin d → ℝ) (ζ : Measure (ℝ × ℝ)), 0 < l ∧
    (∀ i, Real.exp (x i) ∈ Icc l R) ∧ (∀ i, b i ∈ Icc l R) ∧ IsFiniteMeasure ζ ∧
    boxSupport ζ l R ∧ ∀ s : ℝ, PowerLine ζ s (orderedPencil U p x V s)
      (fun i => s*Real.exp (x i)+b i)

theorem projections_iff : PowerProjections d ↔ SmoothProjections d := by
  constructor
  · intro P U p x V hv
    obtain ⟨l,R,b,ζ,hl,hx,hb,hζ,box,lines⟩ := P U p x V hv
    refine ⟨⟨l,R,hl,b,hx,hb,ζ,hζ,box,fun s => ?_⟩⟩
    obtain ⟨c,t,he,ha,hs⟩ := line_interval box s (orderedPencil U p x V s)
      (fun i => s*Real.exp (x i)+b i)
    exact (lines s).smooth he ha hs
  · intro P U p x V hv
    obtain ⟨D⟩ := P U p x V hv
    refine ⟨D.l,D.R,D.b,D.ζ,D.lower,D.fst,D.snd,D.finite,D.box,fun s => ⟨?_,?_⟩⟩
    · have he := D.lines s (fun t => t) (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_id' t)
        (fun t => hasDerivAt_const t 1) continuous_const
      rw [integral_zero] at he
      exact sub_eq_zero.mp he.symm
    · intro n
      let f := fun t : ℝ => t^(n+2)
      let g := fun t : ℝ => ((n:ℝ)+2)*t^(n+1)
      let j := fun t : ℝ => ((n:ℝ)+2)*((n:ℝ)+1)*t^n
      have hf (t : ℝ) : HasDerivAt f (g t) t := by
        have hs := (hasDerivAt_id' t).pow (n+2)
        simp only [Nat.cast_add, Nat.cast_ofNat, mul_one, show n+2-1=n+1 by omega] at hs
        exact hs
      have hg (t : ℝ) : HasDerivAt g (j t) t := by
        simpa [g,j,mul_assoc] using ((hasDerivAt_id' t).pow (n+1)).const_mul ((n:ℝ)+2)
      rw [← integral_const_mul]
      exact D.lines s f g j hf hg (by unfold j; fun_prop)

theorem general_of_moments (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (geom : PowerProjections d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_smooth d n m hd hn hm H K hH hK (projections_iff.mp geom)

#print axioms projections_iff
#print axioms general_of_moments
end
end RefinedBMVShift
