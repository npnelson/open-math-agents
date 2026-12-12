import SegmentMoments
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! A compact first coordinate makes polynomial moments determining.
The two restricted positivity properties are all we need of W in this step. -/
namespace RefinedBMVShift
open Set
noncomputable section

structure IntervalPositive (I : Set ℝ) (F : (ℝ → ℝ) → ℝ) : Prop where
  add : ∀ f g, ContinuousOn f I → ContinuousOn g I →
    F (fun x => f x + g x) = F f + F g
  scale : ∀ c : ℝ, ∀ f, ContinuousOn f I → F (fun x => c*f x) = c*F f
  mono : ∀ f g, ContinuousOn f I → ContinuousOn g I →
    (∀ t ∈ I, f t ≤ g t) → F f ≤ F g

variable {l h : ℝ} {F G : (ℝ → ℝ) → ℝ}

private theorem same_poly (hf : IntervalPositive (Icc l h) F) (hg : IntervalPositive (Icc l h) G)
    (eq : ∀ n : ℕ, F (fun x => x^n) = G (fun x => x^n)) (p : Polynomial ℝ) :
    F (fun x => p.eval x) = G (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    simp only [Polynomial.eval_add]
    have hp := (p.continuous).continuousOn (s := Icc l h)
    have hq := (q.continuous).continuousOn (s := Icc l h)
    rw [hf.add _ _ hp hq, hg.add _ _ hp hq, ih, jh]
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    have hp : ContinuousOn (fun x : ℝ => x^n) (Icc l h) := (continuous_pow n).continuousOn
    rw [hf.scale _ _ hp, hg.scale _ _ hp, eq]

private theorem moment_le (hf : IntervalPositive (Icc l h) F) (hg : IntervalPositive (Icc l h) G)
    (eq : ∀ n : ℕ, F (fun x => x^n) = G (fun x => x^n))
    (f : ℝ → ℝ) (hc : ContinuousOn f (Icc l h)) : F f ≤ G f := by
  by_contra! hlt
  let M := G (fun _ => 1)
  let e := (F f - G f)/(2*(|M|+1))
  have he : 0 < e := div_pos (sub_pos.mpr hlt) (by positivity)
  have heq : e*(2*(|M|+1)) = F f-G f := div_mul_cancel₀ _ (by positivity)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn l h f hc e he
  let q := p + Polynomial.C e
  have hq (x : ℝ) : q.eval x = p.eval x + e := by simp [q]
  have h₁ := hf.mono f (fun x => q.eval x) hc q.continuous.continuousOn (by
    intro t ht
    rw [hq]
    linarith [(abs_lt.mp (hp t ht)).1])
  have h₂ := hg.mono (fun x => q.eval x) (fun t => f t + 2*e*1)
    q.continuous.continuousOn (hc.add continuousOn_const) (by
      intro t ht
      rw [hq]
      linarith [(abs_lt.mp (hp t ht)).2])
  rw [same_poly hf hg eq q] at h₁
  rw [hg.add f (fun _ => 2*e*1) hc continuousOn_const,
      hg.scale (2*e) (fun _ => 1) continuousOn_const] at h₂
  change _ ≤ G f + 2*e*M at h₂
  linarith [mul_le_mul_of_nonneg_left (le_abs_self M) he.le]

theorem moment_unique (hf : IntervalPositive (Icc l h) F) (hg : IntervalPositive (Icc l h) G)
    (eq : ∀ n : ℕ, F (fun x => x^n) = G (fun x => x^n))
    (f : ℝ → ℝ) (hc : ContinuousOn f (Icc l h)) : F f = G f :=
  le_antisymm (moment_le hf hg eq f hc) (moment_le hg hf (fun n => (eq n).symm) f hc)

def atDegree (W : Functional) (k : ℕ) (f : ℝ → ℝ) := W (fun z => f z.1*z.2^k)

def positiveAt (W : Functional) (k : ℕ) (I : Set ℝ) :=
  ∀ f : ℝ → ℝ, ContinuousOn f I → (∀ x ∈ I, 0 ≤ f x) → 0 ≤ atDegree W k f

theorem degree_positive {W : Functional} {k : ℕ} {I : Set ℝ} (hp : positiveAt W k I) :
    IntervalPositive I (atDegree W k) where
  add f g _ _ := by
    unfold atDegree
    rw [← map_add]
    congr 1
    funext z
    simp [add_mul]
  scale c f _ := by
    unfold atDegree
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    funext z
    simp [mul_assoc]
  mono f g hf hg h := by
    have h₁ := hp (fun x => g x - f x) (hg.sub hf) (fun t ht => sub_nonneg.mpr (h t ht))
    apply sub_nonneg.mp
    unfold atDegree at *
    rw [← map_sub]
    simpa only [sub_mul, Pi.sub_def] using h₁

#print axioms moment_unique
end
end RefinedBMVShift
