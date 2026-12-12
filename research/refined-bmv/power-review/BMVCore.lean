import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Distributions.Beta
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.ProperSpace

/- General refined BMV lower bound, equality, and reductions for the power proof.
   Assembled from 163 local modules. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
   Proofs developed by OpenAI Codex, operated by npnelson.
   Word definitions and target follow lefttosolve2/open-math-agents#217870. -/

-- RootBarrier.lean
section AssembledRootBarrier

/-! Root persistence for families of polynomials of bounded degree. No
control on leading coefficients, multiplicities or derivatives is needed. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section

private theorem product_bound (z w : ℂ) (s : Multiset ℂ)
    (h : ∀ a ∈ s, ‖w-z‖ ≤ ‖z-a‖) :
    ‖(s.map (w - ·)).prod‖ ≤ 2^s.card * ‖(s.map (z - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : ‖w-a‖ ≤ 2*‖z-a‖ := by
      linarith [norm_sub_le_norm_sub_add_norm_sub w z a, h a (by simp)]
    have ht := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul]
    refine le_trans (mul_le_mul ha ht (norm_nonneg _) (by positivity)) ?_
    exact le_of_eq (by ring)

/-- A dramatic change of value within a ball forces a nearby zero. -/
theorem root_barrier (p : ℂ[X]) {N : ℕ} (hn : p.natDegree ≤ N) {z w : ℂ}
    (h : 2^N * ‖p.eval z‖ < ‖p.eval w‖) :
    ∃ a : ℂ, ‖z-a‖ < ‖w-z‖ ∧ p.eval a = 0 := by
  by_contra! hbad
  have hs : ∀ a ∈ p.roots, ‖w-z‖ ≤ ‖z-a‖ :=
    fun a ha => le_of_not_gt (fun e => hbad a e (isRoot_of_mem_roots ha))
  apply h.not_ge
  have h1 := product_bound z w p.roots hs
  have h2 : (2:ℝ)^p.roots.card ≤ 2^N :=
    pow_le_pow_right₀ (by norm_num) ((card_roots' p).trans hn)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots w, (IsAlgClosed.splits p).eval_eq_prod_roots z,
    norm_mul, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
    (norm_nonneg _)

/-- With a nonzero witness inside the chosen ball, every sufficiently
small perturbation has a root in that same ball. -/
theorem root_persists (p : ℂ → ℂ[X]) {N : ℕ} (hn : ∀ y, (p y).natDegree ≤ N)
    (hc : ∀ z, Continuous (fun y => (p y).eval z)) {z w b : ℂ}
    (hz : (p b).eval z = 0) (hw : (p b).eval w ≠ 0) :
    ∀ᶠ y in 𝓝 b, ∃ a : ℂ, ‖z-a‖ < ‖w-z‖ ∧ (p y).eval a = 0 := by
  have h : (2:ℝ)^N * ‖(p b).eval z‖ < ‖(p b).eval w‖ := by
    rw [hz, norm_zero, mul_zero]
    exact norm_pos_iff.mpr hw
  filter_upwards [((continuous_const.mul (hc z).norm).tendsto b).eventually_lt
    ((hc w).norm.tendsto b) h] with y hy
  exact root_barrier _ (hn y) hy

end
end RefinedBMVShift
end AssembledRootBarrier

-- AlgebraicMinimum.lean
section AssembledAlgebraicMinimum

/-! A half-plane minimum principle from the fundamental theorem of algebra.
A branch is specified by a locally isolated graph, with a bounded degree
polynomial in the *input* for each fixed output. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section

def closedUpper : Set ℂ := {z | 0 ≤ z.im}

def localSheet (f : ℂ → ℂ) (z : ℂ) :=
  ∃ (p : ℂ → ℂ[X]) (N : ℕ) (r : ℝ), 0 < r ∧
    (∀ y, (p y).natDegree ≤ N) ∧ (∀ w, Continuous (fun y => (p y).eval w)) ∧
    (p (f z)).eval z = 0 ∧
    ∀ w y, ‖w-z‖ < r → ‖y-f z‖ < r → (p y).eval w = 0 → f w = y

theorem localSheet.propagate {f : ℂ → ℂ} {z : ℂ} (h : localSheet f z)
    (hz : 0 < z.im) (hmin : ∀ w : ℂ, 0 < w.im → (f z).im ≤ (f w).im) :
    ∃ w : ℂ, z.im < w.im ∧ f w = f z := by
  obtain ⟨p,N,r,hr,hn,hc,h0,hu⟩ := h
  let t := min r z.im / 2
  have ht : 0 < t := by unfold t; positivity
  have htr : t < r := by unfold t; linarith [min_le_left r z.im]
  have htz : t < z.im := by unfold t; linarith [min_le_right r z.im]
  let w := z + (t:ℂ)*Complex.I
  have hw : ‖w-z‖ = t := by simp [w, abs_of_pos ht]
  refine ⟨w, by simp [w,ht], hu w _ (hw ▸ htr) (by simpa) ?_⟩
  by_contra hne
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (root_persists p hn hc h0 hne)
  let s := min r δ / 2
  have hs : 0 < s := by unfold s; positivity
  let y := f z - (s:ℂ)*Complex.I
  have hy : ‖y-f z‖ = s := by simp [y, abs_of_pos hs]
  obtain ⟨a,ha,hp⟩ := hd (y := y) (by
    rw [dist_eq_norm, hy]; unfold s; linarith [min_le_right r δ])
  rw [hw] at ha
  have ha' : 0 < a.im := by
    have h' := Complex.im_le_norm (z-a)
    rw [Complex.sub_im] at h'
    linarith
  have he := hu a y (by rw [norm_sub_rev]; exact ha.trans htr)
    (by rw [hy]; unfold s; linarith [min_le_left r δ]) hp
  have hbad := hmin a ha'
  rw [he] at hbad
  simp [y] at hbad
  linarith

theorem algebraic_minimum {f : ℂ → ℂ} (hf : ∀ z : ℂ, 0 < z.im → localSheet f z)
    (hc : ContinuousOn (fun z => (f z).im) closedUpper)
    (hb : ∀ z : ℂ, z.im = 0 → 0 ≤ (f z).im)
    (hinf : ∀ b : ℝ, b < 0 → ∃ R : ℝ, ∀ z ∈ closedUpper, R < ‖z‖ → b < (f z).im)
    (z : ℂ) (hz : z ∈ closedUpper) : 0 ≤ (f z).im := by
  by_contra! h
  obtain ⟨R,hR⟩ := hinf _ h
  have hu : IsClosed closedUpper := isClosed_le continuous_const Complex.continuous_im
  let g := fun w => (f w).im
  let K := closedUpper ∩ g ⁻¹' Iic (g z)
  have hk : IsCompact K := by
    apply (isCompact_closedBall (0:ℂ) R).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed hu isClosed_Iic)
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt (fun e => (hR w hw.1 e).not_ge hw.2)
  obtain ⟨u,hu',hm⟩ := hk.exists_isMinOn ⟨z,hz,le_refl (g z)⟩ (hc.mono inter_subset_left)
  have hmin (w : ℂ) (hw : w ∈ closedUpper) : g u ≤ g w := by
    rcases le_total (g w) (g z) with hw'|hw'
    · exact hm (show w ∈ K from ⟨hw,hw'⟩)
    · exact le_trans (show g u ≤ g z from hu'.2) hw'
  let L := closedUpper ∩ g ⁻¹' {g u}
  have hl : IsCompact L := by
    apply hk.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hu isClosed_singleton)
    intro w hw
    exact ⟨hw.1, (show g w = g u from hw.2).le.trans hu'.2⟩
  obtain ⟨a,ha,hmax⟩ := hl.exists_isMaxOn ⟨u,hu'.1,rfl⟩ Complex.continuous_im.continuousOn
  have he : g a = g u := ha.2
  have ha' : 0 < a.im := lt_of_le_of_ne ha.1 (fun e =>
    ((he.le.trans (hmin z hz)).trans_lt h).not_ge (hb a e.symm))
  obtain ⟨w,hw,hw'⟩ := (hf a ha').propagate ha' (fun w e => he.le.trans (hmin w e.le))
  exact hw.not_ge (hmax (show w ∈ L from ⟨(ha'.trans hw).le,
    (show g w = g a from congrArg Complex.im hw').trans he⟩))

end
end RefinedBMVShift
end AssembledAlgebraicMinimum

-- BivariateRoot.lean
section AssembledBivariateRoot

/-! Two-variable elimination. Coefficients use Y, the outer variable is Z. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section

abbrev BiPoly := Polynomial (Polynomial ℂ)
def specAt (z y : ℂ) : BiPoly →+* ℂ :=
  (evalRingHom z).comp (mapRingHom (evalRingHom y))

@[simp] theorem specAt_map (z y : ℂ) (p : ℂ[X]) :
    specAt z y (p.map C) = p.eval z := by
  have e : (evalRingHom y).comp C = RingHom.id ℂ := by ext x; simp
  simp [specAt, Polynomial.map_map, e]

@[simp] theorem specAt_Y (z y : ℂ) :
    specAt z y (C X) = y := by simp [specAt]

theorem specAt_cont (p : BiPoly) :
    Continuous (fun u : ℂ × ℂ => specAt u.1 u.2 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n a =>
    change Continuous (fun u : ℂ × ℂ => eval u.1 (((monomial n) a).map (evalRingHom u.2)))
    simp only [map_monomial, eval_monomial]
    exact ((a.continuous.comp continuous_snd).mul (continuous_fst.pow n))

/-- Encode the entire subset product as one symmetric polynomial. -/
def sumsProduct (d : ℕ) (u v : BiPoly) : MvPolynomial (Fin d) BiPoly :=
  ∏ S : Finset (Fin d), (MvPolynomial.C u - MvPolynomial.C v * ∑ i ∈ S, MvPolynomial.X i)

theorem sums_symmetric (d : ℕ) (u v : BiPoly) : (sumsProduct d u v).IsSymmetric := by
  intro e
  unfold sumsProduct
  rw [map_prod]
  refine Fintype.prod_equiv e.finsetCongr _ _ (fun S => ?_)
  rw [map_sub, map_mul, map_sum]
  change _ = MvPolynomial.C u - MvPolynomial.C v * ∑ i ∈ S.map e.toEmbedding, MvPolynomial.X i
  simp [Finset.sum_map]

def VietaFamily {d : ℕ} (r : ℂ → Fin d → ℂ) :=
  ∀ i : Fin d, ∃ p : ℂ[X], ∀ z, p.eval z =
    (Finset.univ.val.map (r z)).esymm (i.val+1)

theorem eliminate_sums {d : ℕ} {r : ℂ → Fin d → ℂ} (hr : VietaFamily r)
    (G H : ℂ[X]) :
    ∃ p : BiPoly, ∀ z y : ℂ, specAt z y p =
      ∏ S : Finset (Fin d), (y + H.eval z - G.eval z * ∑ i ∈ S, r z i) := by
  choose b hb using hr
  let u : BiPoly := C X + H.map C
  let v : BiPoly := G.map C
  obtain ⟨q,hq⟩ := MvPolynomial.esymmAlgHom_surjective BiPoly
    (show Fintype.card (Fin d) ≤ d by simp) ⟨sumsProduct d u v, sums_symmetric d u v⟩
  have he : MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm (Fin d) BiPoly (i.val+1)) q =
      sumsProduct d u v := by
    rw [← MvPolynomial.esymmAlgHom_apply]
    exact congrArg Subtype.val hq
  refine ⟨MvPolynomial.eval (fun i => (b i).map C) q, fun z y => ?_⟩
  let f := MvPolynomial.eval₂Hom (specAt z y) (r z)
  have hcomp : ∀ a : MvPolynomial (Fin d) BiPoly,
      specAt z y (MvPolynomial.eval (fun i => (b i).map C) a) =
        f (MvPolynomial.aeval (fun i : Fin d => MvPolynomial.esymm (Fin d) BiPoly (i.val+1)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => simp [f]
    | add a b ha hb' => simp only [map_add, ha, hb']
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, map_mul, ha, MvPolynomial.eval_X,
        MvPolynomial.aeval_X, specAt_map, hb]
      rw [Finset.esymm_map_val]
      simp [f, MvPolynomial.esymm]
  rw [hcomp, he]
  simp [sumsProduct, f, u, v]

end
end RefinedBMVShift
end AssembledBivariateRoot

-- RootTuples.lean
section AssembledRootTuples

/-! Work with unordered tuples. This avoids choosing locally analytic
labels for the individual roots even at multiple eigenvalues. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
variable {d : ℕ} {r : ℂ → Fin d → ℂ}

def entries (v : Fin d → ℂ) := Finset.univ.val.map v

theorem entries_card (v : Fin d → ℂ) : (entries v).card = d := by
  simp only [entries, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]

theorem entries_ext {v w : Fin d → ℂ}
    (h : ∀ i : Fin d, (entries v).esymm (i.val+1) = (entries w).esymm (i.val+1)) :
    entries v = entries w := by
  have he : ((entries v).map (fun a => X - C a)).prod =
      ((entries w).map (fun a => X - C a)).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm,
      entries_card, entries_card]
    refine Finset.sum_congr rfl fun j hj => ?_
    cases j with
    | zero => simp only [entries, Finset.esymm_map_val, Finset.powersetCard_zero]; simp
    | succ j =>
      have hj' : j < d := by rw [Finset.mem_range] at hj; omega
      have hh : (entries v).esymm (j+1) = (entries w).esymm (j+1) := h ⟨j,hj'⟩
      rw [hh]
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots he

theorem entries_esymm_cont (d n : ℕ) :
    Continuous (fun v : Fin d → ℂ => (entries v).esymm n) := by
  simp only [entries, Finset.esymm_map_val]
  fun_prop

theorem VietaFamily.closed (hr : VietaFamily r) :
    IsClosed {p : ℂ × (Fin d → ℂ) | entries p.2 = entries (r p.1)} := by
  choose b hb using hr
  have he : {p : ℂ × (Fin d → ℂ) | entries p.2 = entries (r p.1)} =
      ⋂ i : Fin d, {p : ℂ × (Fin d → ℂ) | (entries p.2).esymm (i.val+1) = (b i).eval p.1} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, hb]
    exact ⟨fun h i => congrArg (fun m : Multiset ℂ => m.esymm (i.val+1)) h, entries_ext⟩
  rw [he]
  exact isClosed_iInter fun i => isClosed_eq
    ((entries_esymm_cont d _).comp continuous_snd) ((b i).continuous.comp continuous_fst)

def tupleBound (r : ℂ → Fin d → ℂ) :=
  ∀ z, ∃ R : ℝ, ∀ᶠ w in 𝓝 z, ∀ i, ‖r w i‖ ≤ R

theorem tuple_lift (hr : VietaFamily r) (hb : tupleBound r)
    {X : Type} [TopologicalSpace X] {z : X} {e : X → ℂ} (hc : Continuous e)
    {P : X → (Fin d → ℂ) → Prop}
    (h : ∀ v, entries v = entries (r (e z)) →
      ∀ᶠ p : X × (Fin d → ℂ) in 𝓝 (z,v), P p.1 p.2) :
    ∀ᶠ w in 𝓝 z, P w (r (e w)) := by
  obtain ⟨R,hR⟩ := hb (e z)
  let K : Set (Fin d → ℂ) := {v | ∀ i, v i ∈ Metric.closedBall (0:ℂ) R}
  have hk : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  have h1 : ∀ᶠ w in 𝓝 z, ∀ v ∈ K, entries v = entries (r (e w)) → P w v := by
    apply hk.eventually_forall_of_forall_eventually
    intro v _
    by_cases he : entries v = entries (r (e z))
    · filter_upwards [h v he] with p hp _
      exact hp
    · have hc' : Continuous (fun p : X × (Fin d → ℂ) => (e p.1,p.2)) := by fun_prop
      have ht := (hr.closed.preimage hc').isOpen_compl.eventually_mem (x := (z,v)) he
      filter_upwards [ht] with p hp hq
      exact (hp hq).elim
  filter_upwards [h1,(hc.tendsto z).eventually hR] with w hw hw'
  exact hw (r (e w)) (fun i => by rw [Metric.mem_closedBall, dist_zero_right]; exact hw' i) rfl

end
end RefinedBMVShift
end AssembledRootTuples

-- UpperSelect.lean
section AssembledUpperSelect

/-! The sum with largest imaginary part among all subsets is strict when
there are no real roots. The sum itself is invariant under relabelling. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
variable {d : ℕ} {r : ℂ → Fin d → ℂ}

def upperPart (x : ℂ) := if 0 < x.im then x else 0
def upperSum (v : Fin d → ℂ) := ∑ i, upperPart (v i)
def upperSet (v : Fin d → ℂ) := Finset.univ.filter (fun i => 0 < (v i).im)

theorem sum_of_entries {v w : Fin d → ℂ} (h : entries v = entries w) :
    upperSum v = upperSum w := by
  have he := congrArg (fun s : Multiset ℂ => (s.map upperPart).sum) h
  simp only [entries, Multiset.map_map] at he
  exact he

theorem entries_property {v w : Fin d → ℂ} (h : entries v = entries w)
    {P : ℂ → Prop} (hp : ∀ i, P (w i)) (i : Fin d) : P (v i) := by
  have he : v i ∈ entries v := Multiset.mem_map.mpr ⟨i, Finset.mem_univ i,rfl⟩
  rw [h] at he
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp he
  rw [← hj]
  exact hp j

theorem upper_eq (v : Fin d → ℂ) : upperSum v = ∑ i ∈ upperSet v, v i := by
  simp only [upperSet, Finset.sum_filter, upperSum, upperPart]

theorem upper_unique {v : Fin d → ℂ} (hn : ∀ i, (v i).im ≠ 0)
    {S : Finset (Fin d)} (he : upperSum v = ∑ i ∈ S, v i) : S = upperSet v := by
  have hi := congrArg Complex.im he
  have ht : (∑ i ∈ S, v i) = ∑ i, if i ∈ S then v i else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [upperSum, ht, Complex.im_sum, Complex.im_sum] at hi
  have hle (i : Fin d) (_ : i ∈ Finset.univ) :
      (if i ∈ S then v i else (0:ℂ)).im ≤ (upperPart (v i)).im := by
    unfold upperPart
    split_ifs <;> simp_all only [Complex.zero_im] <;> linarith
  have hh := (Finset.sum_eq_sum_iff_of_le hle).mp hi.symm
  ext i
  have h := hh i (Finset.mem_univ _)
  have hz := hn i
  simp only [upperSet, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold upperPart at h
  split_ifs at h <;> simp_all only [Complex.zero_im]
  tauto

theorem stable_set {v : Fin d → ℂ} (hn : ∀ i, (v i).im ≠ 0) :
    ∀ᶠ w in 𝓝 v, upperSet w = upperSet v := by
  have h : ∀ᶠ w in 𝓝 v, ∀ i, 0 < (w i).im ↔ 0 < (v i).im := by
    apply eventually_all.mpr
    intro i
    have hc := (Complex.continuous_im.comp (continuous_apply i)).tendsto v
    rcases (hn i).lt_or_gt with e|e
    · filter_upwards [hc.eventually (gt_mem_nhds e)] with w hw
      exact iff_of_false (not_lt.mpr (le_of_lt hw)) (not_lt.mpr e.le)
    · filter_upwards [hc.eventually (lt_mem_nhds e)] with w hw
      exact iff_of_true hw e
  filter_upwards [h] with w hw
  exact Finset.ext fun i => by simp [upperSet, hw i]

end
end RefinedBMVShift
end AssembledUpperSelect

-- WordMean.lean
section AssembledWordMean

/-!
Definitions from proposed statement lefttosolve2/open-math-agents#217870.
General lower bound of the refined Bessis–Moussa–Villani conjecture.
https://lefttosolve.com/physics/p/refined-bmv-general-lower-bound
-/

namespace OMA.Physics.refined_bmv_general_lower_bound

open scoped BigOperators

abbrev CMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Multiply in increasing order of position. The chosen sites carry A. -/
noncomputable def word {d len : ℕ} (A B : CMatrix d) (sites : Finset (Fin len)) :
    CMatrix d :=
  (List.ofFn (fun j : Fin len => if j ∈ sites then A else B)).prod

/-- Each n-element subset chooses one formal word of n copies of A and m of B. -/
noncomputable def averageTrace {d : ℕ} (n m : ℕ) (A B : CMatrix d) : ℝ :=
  (∑ s ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard n,
    ((word A B s).trace).re) / (Nat.choose (n + m) n : ℝ)

open NormedSpace

variable {d : ℕ}

theorem exchange (n m : ℕ) (A B : CMatrix d) :
    averageTrace n m A B = averageTrace m n B A := by
  unfold averageTrace
  rw [Nat.add_comm m n, Nat.choose_symm_add]
  congr 1
  refine Finset.sum_nbij' (fun s => sᶜ) (fun s => sᶜ) ?_ ?_
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
  · intro s hs
    simp only [Finset.mem_powersetCard] at hs ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hs.2]; omega⟩
  · intro s hs
    simp only [Finset.mem_powersetCard] at hs ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hs.2]; omega⟩
  · intro s _
    simp [word, ite_not]

theorem single_pair (A B : CMatrix d) : averageTrace 1 1 A B = (A * B).trace.re := by
  unfold averageTrace
  rw [Finset.powersetCard_one, Finset.sum_map, Fin.sum_univ_two]
  simp [word, List.ofFn_succ, Matrix.trace_mul_comm B A]

private theorem exp_list (l : List (CMatrix d))
    (h : ∀ a ∈ l, ∀ b ∈ l, Commute a b) :
    (l.map exp).prod = exp l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : Commute a l.sum :=
      Commute.list_sum_right _ _ (fun b hb => h _ (by simp) b (by simp [hb]))
    have hl : ∀ b ∈ l, ∀ c ∈ l, Commute b c :=
      fun b hb c hc => h _ (by simp [hb]) _ (by simp [hc])
    rw [List.map_cons, List.prod_cons, ih hl, List.sum_cons, Matrix.exp_add_of_commute _ _ ha]

private theorem commuting_word (H K : CMatrix d) (h : Commute H K)
    (n m : ℕ) (s : Finset (Fin (n+m))) (hs : s.card = n) :
    word (exp H) (exp K) s = exp (n • H + m • K) := by
  let f := fun j : Fin (n+m) => if j ∈ s then H else K
  have hc : ∀ a ∈ List.ofFn f, ∀ b ∈ List.ofFn f, Commute a b := by
    intro a ha b hb
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' f a).mp ha
    obtain ⟨j,rfl⟩ := (List.mem_ofFn' f b).mp hb
    unfold f
    split <;> split <;> first | exact Commute.refl _ | exact h | exact h.symm
  have hf (i : Fin (n+m)) :
      f i = (if i ∈ s then H else 0) + (if i ∈ sᶜ then K else 0) := by
    by_cases hi : i ∈ s <;> simp [f, hi]
  have he : word (exp H) (exp K) s = ((List.ofFn f).map exp).prod := by
    rw [List.map_ofFn]
    simp [word, f, Function.comp_def, apply_ite exp]
  rw [he, exp_list _ hc, Fin.sum_ofFn]
  simp_rw [hf, Finset.sum_add_distrib]
  rw [Finset.sum_ite_mem_eq s (fun _ => H), Finset.sum_ite_mem_eq sᶜ (fun _ => K),
      Finset.sum_const, Finset.sum_const, Finset.card_compl, Fintype.card_fin, hs,
      Nat.add_sub_cancel_left]

/-- An unconditional equality case of the proposed conjecture. -/
theorem commuting (H K : CMatrix d) (h : Commute H K) (n m : ℕ) :
    averageTrace n m (exp H) (exp K) = (exp (n • H + m • K)).trace.re := by
  unfold averageTrace
  have he := fun s (hs : s ∈ (Finset.univ : Finset (Fin (n+m))).powersetCard n) =>
    congrArg (fun W : CMatrix d => W.trace.re)
      (commuting_word H K h n m s (Finset.mem_powersetCard.mp hs).2)
  rw [Finset.sum_congr rfl he, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ (by
        exact_mod_cast (Nat.choose_pos (show n ≤ n+m by omega)).ne')]

end OMA.Physics.refined_bmv_general_lower_bound
end AssembledWordMean

-- GeneralChecks.lean
section AssembledGeneralChecks

/- Local algebra in the argument of General.md. This file does not formalize
the analytic integral formula, pinching measure, or full matrix theorem. -/
namespace RefinedBMVShift

open Real

theorem tangent (x y : ℝ) :
    exp y * (1 + (x - y)) ≤ exp x := by
  calc
    _ ≤ exp y * exp (x - y) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos y).le
      linarith only [Real.add_one_le_exp (x - y)]
    _ = exp x := by rw [← exp_add, show y + (x - y) = x by ring]

/-- (10) after taking logarithms of both positive eigenvalues. -/
theorem pair_loss (m l k : ℝ) (hm : 2 ≤ m) :
    (m-1)*exp (m*l) - m*exp ((m-1)*l+k) + exp (m*k) ≤
      (m-1)*(exp (m*l/2) - exp (m*k/2))^2 := by
  have h₁ := mul_le_mul_of_nonneg_left
    (tangent ((m-1)*l+k) (m*l/2 + m*k/2)) (show 0 ≤ m by linarith)
  have h₂ := mul_le_mul_of_nonneg_left
    (tangent (m*k) (m*l/2 + m*k/2)) (sub_nonneg.mpr hm)
  rw [exp_add] at h₁ h₂
  have h₃ : exp (m*l) = exp (m*l/2)^2 := by
    rw [pow_two, ← exp_add, show m*l/2 + m*l/2 = m*l by ring]
  have h₄ : exp (m*k) = exp (m*k/2)^2 := by
    rw [pow_two, ← exp_add, show m*k/2 + m*k/2 = m*k by ring]
  rw [h₃, h₄]
  rw [h₄] at h₂
  linarith only [h₁, h₂]

/-- Earlier, weaker variant of (11), given the harmonic-mean lower bound from Jensen's inequalities.
Here u,v are the two square roots of eigenvalues of T. -/
theorem gram_bound (p u v R : ℝ) (hp : 0 ≤ p) (hu : 0 < u)
    (hR : 2*p*u^2*v^2 ≤ (u^2+v^2)*R) :
    p*(u^2+v^2)-2*R ≤ 2*p*(u-v)^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < u^2+v^2 by positivity)
  have h := mul_nonneg hp (show 0 ≤ (u-v)^4 by positivity)
  linarith only [hR, h]

/-- The interpolation coefficient in (8), after clearing denominators. -/
theorem kernel_algebra (a b x y : ℝ) :
    (a-b)*(x+y) - (a*x-b*y) = a*y-b*x := by ring

/-- Real polarization of the clipping step with nonpositive cross term. -/
theorem clipping (upper lower total qPos qNeg cross goal : ℝ)
    (hsum : upper + lower = total)
    (hclip : lower ≤ qNeg)
    (hsplit : total = qPos + qNeg - 2*cross)
    (hsign : cross ≤ 0) (hpos : goal ≤ qPos) :
    goal ≤ upper := by linarith

/-- Earlier absorption estimate, before strengthening (11). -/
theorem absorption (p m r e loss : ℝ) (hr : 1 ≤ r) (he : 0 ≤ e)
    (hp : (m-1)*p = 1)
    (h : 2*(1+r)*loss ≤ (m-1)*(2*p*e)) :
    loss ≤ e/2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1+r) by linarith)
  have h₁ := mul_le_mul_of_nonneg_right hr he
  have h₂ := congrArg (fun t : ℝ => 2*t*e) hp
  linarith only [h, h₁, h₂]


end RefinedBMVShift
end AssembledGeneralChecks

-- SharpKernel.lean
section AssembledSharpKernel

/-! The strengthened estimate (11), by a direct hyperbolic argument.
Write the two positive spectral values as exp(s+x), exp(s-x), x ≥ 0.
This proof avoids differentiating a measure-valued representation. -/

namespace RefinedBMVShift
open Real

private theorem from_zero {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hz : f 0 = 0) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun y _ => (h y).continuousAt.continuousWithinAt)
      (fun y _ => (h y).hasDerivWithinAt)
      (fun y hy => hg y (Set.mem_Ici.mp (interior_subset hy)))
  simpa only [hz] using hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx

private theorem cosh_support (x y : ℝ) :
    cosh x + sinh x * (y - x) ≤ cosh y := by
  rw [cosh_eq, cosh_eq, sinh_eq]
  linarith only [tangent y x, tangent (-y) (-x)]

set_option maxHeartbeats 800000 in
private theorem aux_sinh (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (p+2)*(p+3)*sinh (p*x) + p*(1-p)*sinh ((p+2)*x) - 4*p*(p+2)*sinh x := by
  let a := (p+2)*(p+3)
  let b := p*(1-p)
  let c := 4*p*(p+2)
  let f0 := fun y : ℝ => a * sinh (p*y) + b * sinh ((p+2)*y) - c * sinh y
  let f1 := fun y : ℝ => a * p * cosh (p*y) + b * (p+2) * cosh ((p+2)*y) - c * cosh y
  let f2 := fun y : ℝ => a * p * p * sinh (p*y) + b * (p+2) * (p+2) * sinh ((p+2)*y) - c * sinh y
  let f3 := fun y : ℝ => a * p * p * p * cosh (p*y) + b * (p+2) * (p+2) * (p+2) * cosh ((p+2)*y) - c * cosh y
  have d0 : ∀ y, HasDerivAt f0 (f1 y) y := by
    intro y
    have h := (((((hasDerivAt_id' y).const_mul p).sinh).const_mul (a)).add
      ((((hasDerivAt_id' y).const_mul (p+2)).sinh).const_mul (b))).sub
        ((Real.hasDerivAt_sinh y).const_mul c)
    convert h using 1 <;> first | rfl | (unfold f1; ring)
  have d1 : ∀ y, HasDerivAt f1 (f2 y) y := by
    intro y
    have h := (((((hasDerivAt_id' y).const_mul p).cosh).const_mul (a * p)).add
      ((((hasDerivAt_id' y).const_mul (p+2)).cosh).const_mul (b * (p+2)))).sub
        ((Real.hasDerivAt_cosh y).const_mul c)
    convert h using 1 <;> first | rfl | (unfold f2; ring)
  have d2 : ∀ y, HasDerivAt f2 (f3 y) y := by
    intro y
    have h := (((((hasDerivAt_id' y).const_mul p).sinh).const_mul (a * p * p)).add
      ((((hasDerivAt_id' y).const_mul (p+2)).sinh).const_mul (b * (p+2) * (p+2)))).sub
        ((Real.hasDerivAt_sinh y).const_mul c)
    convert h using 1 <;> first | rfl | (unfold f3; ring)
  have t : ∀ y, 0 ≤ y → 0 ≤ f3 y := by
    intro y hy
    have hl := mul_le_mul_of_nonneg_left (cosh_support y (p*y))
      (show 0 ≤ a * p * p * p by unfold a; positivity)
    have hu := mul_le_mul_of_nonneg_left (cosh_support y ((p+2)*y))
      (show 0 ≤ b * (p+2) * (p+2) * (p+2) by
        have : 0 ≤ 1-p := sub_nonneg.mpr hp'
        unfold b
        positivity)
    have : 0 ≤ 1-p := sub_nonneg.mpr hp'
    have hs : 0 ≤ p*(1-p)*(p+2)*(2*p^2+8*p+4)*y*sinh y := by positivity
    dsimp [f3, a, b, c] at *
    linarith only [hl, hu, hs]
  have t2 := from_zero d2 (by simp [f2]) t
  have t1 := from_zero d1 (by simp [f1, a, b, c]; ring) t2
  exact from_zero d0 (by simp [f0]) t1 x hx

/-- Normalized divided-difference inequality, valid for every real p in (0,1]. -/
theorem sinh_gap (p x : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (hx : 0 < x) :
    3*(1+p)*(p - sinh (p*x) / sinh x) ≤ p*(1-p)*(cosh ((1+p)*x)-1) := by
  have h := aux_sinh p hp hp' x hx.le
  have he : sinh ((p+2)*x) - sinh (p*x) = 2*sinh x*cosh ((1+p)*x) := by
    rw [show (p+2)*x = (1+p)*x+x by ring, show p*x = (1+p)*x-x by ring,
        sinh_add, sinh_sub]
    ring
  apply le_of_mul_le_mul_right _ (sinh_pos_iff.mpr hx)
  rw [mul_assoc _ (p - _), sub_mul, div_mul_cancel₀ _ (sinh_pos_iff.mpr hx).ne']
  linarith only [h, congrArg (fun t => p*(1-p)*t) he]


noncomputable def rootT (p x : ℝ) := exp (-(1+p)*x/2)

/-- R of section 6, evaluated at e^x and e^y. -/
noncomputable def resolventGram (p x y : ℝ) :=
  if x = y then p * rootT p x ^ 2 else (exp (-p*y)-exp (-p*x))/(exp x-exp y)

private theorem sharp_ordered (p x y : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (h : y < x) :
    3*(1+p)*(p*(rootT p x ^ 2 + rootT p y ^ 2)-2*resolventGram p x y) ≤
      2*p*(2+p)*(rootT p x-rootT p y)^2 := by
  let s := (x+y)/2
  let t := (x-y)/2
  let w := exp (-(1+p)*s)
  have ht : 0 < t := by unfold t; linarith
  have he : resolventGram p x y = w * (sinh (p*t) / sinh t) := by
    have hn : exp (-p*y)-exp (-p*x) = exp (-p*s) * (2*sinh (p*t)) := by
      rw [sinh_eq, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), mul_sub,
          ← exp_add, ← exp_add, show -p*s+p*t = -p*y by unfold s t; ring,
          show -p*s + -(p*t) = -p*x by unfold s t; ring]
    have hd : exp x-exp y = exp s * (2*sinh t) := by
      rw [sinh_eq, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), mul_sub,
          ← exp_add, ← exp_add, show s+t = x by unfold s t; ring,
          show s + -t = y by unfold s t; ring]
    unfold resolventGram
    rw [if_neg h.ne', hn, hd, mul_div_mul_comm, ← exp_sub,
        mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0),
        show -p*s-s = -(1+p)*s by ring]
  have hsum : rootT p x ^ 2 + rootT p y ^ 2 = 2*w*cosh ((1+p)*t) := by
    unfold rootT w
    rw [cosh_eq, pow_two, pow_two, ← exp_add, ← exp_add,
        show -(1+p)*x/2 + -(1+p)*x/2 = -(1+p)*s + -((1+p)*t) by unfold s t; ring,
        show -(1+p)*y/2 + -(1+p)*y/2 = -(1+p)*s + (1+p)*t by unfold s t; ring,
        exp_add, exp_add]
    ring
  have hmul : rootT p x * rootT p y = w := by
    unfold rootT w s
    rw [← exp_add]
    congr 1
    ring
  have hs := mul_le_mul_of_nonneg_left (sinh_gap p t hp hp' ht) (show 0 ≤ w from (exp_pos _).le)
  rw [he, hsum, show (rootT p x-rootT p y)^2 = 2*w*cosh ((1+p)*t)-2*w by
    linarith only [hsum, hmul]]
  linarith only [hs]

/-- The improved (11), including repeated eigenvalues. -/
theorem sharp_kernel (p x y : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    3*(1+p)*(p*(rootT p x ^ 2 + rootT p y ^ 2)-2*resolventGram p x y) ≤
      2*p*(2+p)*(rootT p x-rootT p y)^2 := by
  rcases lt_trichotomy y x with h | h | h
  · exact sharp_ordered p x y hp hp' h
  · subst y
    simp [resolventGram]
    linarith
  · have he : resolventGram p x y = resolventGram p y x := by
      unfold resolventGram
      rw [if_neg h.ne, if_neg h.ne', ← neg_sub (exp (-p*x)), ← neg_sub (exp y), neg_div_neg_eq]
    rw [he, add_comm (rootT p x ^ 2), sub_sq_comm]
    exact sharp_ordered p y x hp hp' h

end RefinedBMVShift
end AssembledSharpKernel

-- LoewnerGram.lean
section AssembledLoewnerGram

/-! A scalar Loewner matrix including the diagonal. Use the integral of
the pointwise supporting lines to obtain a supporting line for x^p.
Its slope must be the derivative, without differentiating the integral. -/

namespace RefinedBMVShift
open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section

def loewner (p x y : ℝ) :=
  if x = y then p * x ^ (p-1) else (x^p-y^p)/(x-y)

def positiveForm {ι : Type} [Fintype ι] (K : ι → ι → ℝ) : Prop :=
  ∀ z : ι → ℝ, 0 ≤ ∑ i, ∑ j, K i j * z i * z j

private def dk (p x y t : ℝ) := t^p / ((t+x)*(t+y))

private theorem dk_diff {x y t p : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    rpowIntegrand₀₁ p t x - rpowIntegrand₀₁ p t y = (x-y)*dk p x y t := by
  unfold rpowIntegrand₀₁ dk
  field_simp
  ring

private theorem gram_data {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∃ μ : Measure ℝ, (∀ᵐ t ∂μ, 0 < t) ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      Integrable (dk p x y) μ ∧ loewner p x y = ∫ t, dk p x y t ∂μ := by
  obtain ⟨ν,hν⟩ := exists_measure_rpow_eq_integral_rpowIntegrand₀₁ hp
  let μ := ν.restrict (Ioi 0)
  have ht : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hi (x : ℝ) (hx : 0 < x) : Integrable (fun t => rpowIntegrand₀₁ p t x) μ :=
    (hν x hx.le).1
  have hd (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      Integrable (dk p x y) μ := by
    apply ((hi x hx).div_const x).mono' (by apply Measurable.aestronglyMeasurable; unfold dk; fun_prop)
    filter_upwards [ht] with t h
    rw [Real.norm_of_nonneg (show 0 ≤ dk p x y t by unfold dk; positivity)]
    unfold dk rpowIntegrand₀₁
    field_simp
    linarith only [mul_pos hx hy]
  have he (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      x^p-y^p = (x-y)*(∫ t, dk p x y t ∂μ) := by
    rw [(hν x hx.le).2, (hν y hy.le).2, ← integral_sub (hi x hx) (hi y hy),
      ← integral_const_mul]
    exact integral_congr_ae (ht.mono fun _ h => dk_diff hx hy h)
  refine ⟨μ, ht, fun x y hx hy => ⟨hd x y hx hy, ?_⟩⟩
  unfold loewner
  split
  · next h =>
    subst y
    let d := ∫ t, dk p x x t ∂μ
    have hmax : IsLocalMax (fun y => y^p - y*d) x := by
      filter_upwards [lt_mem_nhds hx] with y hy
      change y^p - y*d ≤ x^p - x*d
      have hi' : (y-x)*(∫ t, dk p y x t ∂μ) ≤ (y-x)*d := by
        unfold d
        rw [← integral_const_mul, ← integral_const_mul]
        apply integral_mono_ae ((hd y x hy hx).const_mul _) ((hd x x hx hx).const_mul _)
        filter_upwards [ht] with t h
        unfold dk
        have hh : 0 < y := hy
        field_simp
        linarith only [sq_nonneg (y-x)]
      linarith only [hi', he y x hy hx]
    have hd' := hmax.hasDerivAt_eq_zero
      ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).sub
        ((hasDerivAt_id' x).mul_const d))
    change _ = d
    linarith only [hd']
  · next h =>
    exact (div_eq_iff (sub_ne_zero.mpr h)).2 ((he x y hx hy).trans (mul_comm _ _))


variable {ι : Type} [Fintype ι]

/-- Positivity for every real power in [0,1], with arbitrary repetitions. -/
theorem loewner_positive {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    positiveForm (fun i j => loewner p (x i) (x j)) := by
  intro z
  rcases hp.eq_or_lt with h|h
  · subst p
    simp [loewner]
  rcases hp'.eq_or_lt with h'|h'
  · subst p
    have he (i j) : loewner 1 (x i) (x j) = 1 := by
      unfold loewner
      split
      · simp
      · next hn => simp [div_self (sub_ne_zero.mpr hn)]
    simp only [he, one_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_self_nonneg _
  obtain ⟨μ,ht,hμ⟩ := gram_data (show p ∈ Ioo 0 1 from ⟨h,h'⟩)
  let f := fun i j t => dk p (x i) (x j) t * z i * z j
  have hi (i j) : Integrable (f i j) μ :=
    (((hμ _ _ (hx i) (hx j)).1.mul_const _).mul_const _)
  have he (i j) : loewner p (x i) (x j) * z i * z j = ∫ t, f i j t ∂μ := by
    unfold f
    rw [(hμ _ _ (hx i) (hx j)).2, integral_mul_const, integral_mul_const]
  have hi' (i) : Integrable (fun t => ∑ j, f i j t) μ :=
    integrable_finsetSum _ fun j _ => hi i j
  simp_rw [he, ← integral_finsetSum _ (fun j _ => hi _ j)]
  rw [← integral_finsetSum _ (fun i _ => hi' i)]
  apply integral_nonneg_of_ae
  filter_upwards [ht] with t hpos
  have hh : 0 ≤ t^p * (∑ i, z i / (t+x i))^2 := by positivity
  refine le_of_le_of_eq hh ?_
  symm
  rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold f dk
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

end
end RefinedBMVShift
end AssembledLoewnerGram

-- BasisTransfer.lean
section AssembledBasisTransfer

/-! Transport a real quadratic form on the entries of Hermitian matrices
to a second complex orthonormal basis. The only identities needed about
this basis are the off-diagonal row and column relations. -/

namespace RefinedBMVShift
open Real
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [Fintype ι]

def innerR (z w : ℂ) : ℝ := z.re*w.re + z.im*w.im

def proj (U : ι → ι → ℂ) (i j k : ι) := U i k * conj (U j k)

structure BasisRelations (U : ι → ι → ℂ) : Prop where
  rows : ∀ i j, i ≠ j → ∑ k, proj U i j k = 0
  cols : ∀ k l, k ≠ l → ∑ i, U i k * conj (U i l) = 0

def component (U : ι → ι → ℂ) (v : ι → ℝ) (i j : ι) :=
  ∑ k, proj U i j k * (v k : ℂ)

def entryForm (U : ι → ι → ℂ) (L : ι → ι → ℝ) (v : ι → ℝ) :=
  ∑ i, ∑ j, L i j * Complex.normSq (component U v i j)

def weight (U : ι → ι → ℂ) (L : ι → ι → ℝ) (k l : ι) :=
  ∑ i, ∑ j, L i j * innerR (proj U i j k) (proj U i j l)

def spectralForm (U : ι → ι → ℂ) (L f : ι → ι → ℝ) :=
  ∑ k, ∑ l, weight U L k l * f k l

def avg (v : ι → ℝ) (i j : ι) := (v i ^ 2 + v j ^ 2)/2

private theorem inner_sum (z : ℂ) (w : ι → ℂ) :
    (∑ i, innerR z (w i)) = innerR z (∑ i, w i) := by
  simp [innerR, Complex.re_sum, Complex.im_sum, Finset.mul_sum, Finset.sum_add_distrib]

private theorem inner_flip (a b c d : ℂ) :
    innerR (a*conj b) (c*conj d) = innerR (a*conj c) (b*conj d) := by
  simp [innerR, Complex.mul_re, Complex.mul_im]
  ring

theorem weight_pos {G : ι → ι → ℝ} (hG : positiveForm G)
    (U : ι → ι → ℂ) (k l : ι) : 0 ≤ weight U G k l := by
  let z := fun i => U i k * conj (U i l)
  have h (i j) : innerR (proj U i j k) (proj U i j l) = innerR (z i) (z j) :=
    inner_flip _ _ _ _
  unfold weight
  simp_rw [h, innerR, mul_add, ← mul_assoc, Finset.sum_add_distrib]
  exact add_nonneg (hG fun i => (z i).re) (hG fun i => (z i).im)

private theorem sum_zero {z : ι → ℂ} (hz : ∑ i, z i = 0) (a : ι → ℝ) :
    (∑ i, ∑ j, a i * innerR (z i) (z j)) = 0 := by
  simp_rw [← Finset.mul_sum, inner_sum, hz]
  simp [innerR]

theorem weight_avg {U : ι → ι → ℂ} (hu : BasisRelations U) (a : ι → ℝ)
    (k l : ι) (hne : k ≠ l) : weight U (avg a) k l = 0 := by
  let z := fun i => U i k * conj (U i l)
  have h (i j) : avg a i j * innerR (proj U i j k) (proj U i j l) =
      (a i ^ 2/2)*innerR (z i) (z j) + (a j ^ 2/2)*innerR (z j) (z i) := by
    rw [show innerR (proj U i j k) (proj U i j l) = innerR (z i) (z j) from inner_flip _ _ _ _]
    unfold avg innerR
    ring
  have hz : ∑ i, z i = 0 := hu.cols k l hne
  unfold weight
  simp_rw [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (a j ^ 2/2)*innerR (z j) (z i)),
    sum_zero hz (fun i => a i ^ 2/2), add_zero]

theorem spectral_swap (U : ι → ι → ℂ) (L f : ι → ι → ℝ) :
    spectralForm U L f = ∑ i, ∑ j, L i j *
      ∑ k, ∑ l, innerR (proj U i j k) (proj U i j l) * f k l := by
  unfold spectralForm weight
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have swap (g : ι → ι → ι → ι → ℝ) :
      (∑ k, ∑ l, ∑ i, ∑ j, g k l i j) = ∑ i, ∑ j, ∑ k, ∑ l, g k l i j := by
    calc
      _ = ∑ k, ∑ i, ∑ l, ∑ j, g k l i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ l, ∑ j, g k l i j := Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ j, ∑ l, g k l i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  exact swap (fun k l i j => L i j * (innerR (proj U i j k) (proj U i j l) * f k l))

theorem entry_eq (U : ι → ι → ℂ) (L : ι → ι → ℝ) (v : ι → ℝ) :
    spectralForm U L (fun k l => v k * v l) = entryForm U L v := by
  rw [spectral_swap]
  unfold entryForm
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simp only [component, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_add, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  unfold innerR
  ring

private theorem mean_zero (w : ι → ℂ) (hw : ∑ i, w i = 0) (v : ι → ℝ) :
    (∑ k, ∑ l, innerR (w k) (w l) * avg v k l) = 0 := by
  have h (k l) : innerR (w k) (w l) * avg v k l =
      (v k ^ 2/2)*innerR (w k) (w l) + (v l ^ 2/2)*innerR (w l) (w k) := by
    unfold innerR avg
    ring
  simp_rw [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k l => (v l ^ 2/2)*innerR (w l) (w k)),
    sum_zero hw (fun k => v k ^ 2/2), add_zero]

theorem diagonal_transfer {U : ι → ι → ℂ} (hu : BasisRelations U) (L : ι → ι → ℝ)
    (a v : ι → ℝ) (hd : ∀ i, L i i = a i ^ 2) :
    spectralForm U L (avg v) = entryForm U (avg a) v := by
  calc
    _ = spectralForm U (avg a) (avg v) := by
      rw [spectral_swap, spectral_swap]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j
        rw [hd, show avg a i i = a i ^ 2 by unfold avg; ring]
      · rw [mean_zero _ (hu.rows i j h), mul_zero, mul_zero]
    _ = spectralForm U (avg a) (fun k l => v k * v l) := by
      unfold spectralForm
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : k = l
      · subst l
        unfold avg
        ring
      · rw [weight_avg hu a k l h, zero_mul, zero_mul]
    _ = _ := entry_eq U (avg a) v

end
end RefinedBMVShift
end AssembledBasisTransfer

-- KernelSigns.lean
section AssembledKernelSigns

/-! The two signs of the off-diagonal spectral weights. We use p=r-1
for both count orders after putting the smaller count first. -/
namespace RefinedBMVShift
open Real
noncomputable section
variable {ι : Type} [Fintype ι]

def roots (p : ℝ) (x : ι → ℝ) := fun i => rootT p (x i)

def L (p : ℝ) (x : ι → ℝ) (i j : ι) :=
  (2*avg (roots p x) i j + resolventGram p (x i) (x j))/(2+p)

omit [Fintype ι] in
theorem L_diag (p : ℝ) (hp : -1 < p) (x : ι → ℝ) (i : ι) :
    L p x i i = roots p x i ^ 2 := by
  unfold L avg roots resolventGram
  rw [if_pos rfl, div_eq_iff (show 2+p ≠ 0 by linarith)]
  ring

private theorem flip_gram (p x y : ℝ) :
    resolventGram p x y = loewner p (exp (-x)) (exp (-y)) * exp (-x) * exp (-y) := by
  unfold resolventGram loewner
  by_cases h : x = y
  · subst y
    rw [if_pos rfl, if_pos rfl, ← exp_mul, rootT, pow_two, ← exp_add,
      mul_assoc p, ← exp_add, mul_assoc p, ← exp_add]
    congr 2
    ring
  · have hne : exp (-x) ≠ exp (-y) := fun he => h (neg_injective (exp_injective he))
    rw [if_neg h, if_neg hne, ← exp_mul, ← exp_mul, show -x*p = -p*x by ring,
      show -y*p = -p*y by ring, exp_neg x, exp_neg y]
    have hx := (exp_pos x).ne'
    have hy := (exp_pos y).ne'
    have he := sub_ne_zero.mpr (show exp x ≠ exp y from fun e => h (exp_injective e))
    have ha : (exp x)⁻¹ - (exp y)⁻¹ = -(exp x - exp y)/(exp x * exp y) := by
      field_simp
      ring
    rw [ha, div_div_eq_mul_div, div_neg, ← neg_div, ← neg_mul, neg_sub]
    field_simp

private theorem neg_gram (p x y : ℝ) :
    resolventGram p x y = -loewner (-p) (exp x) (exp y) := by
  unfold resolventGram loewner
  by_cases h : x = y
  · subst y
    rw [if_pos rfl, if_pos rfl, ← exp_mul, rootT, pow_two, ← exp_add,
        neg_mul p, neg_neg]
    congr 2
    ring
  · rw [if_neg h, if_neg (fun e => h (exp_injective e)), ← exp_mul, ← exp_mul,
      show x * -p = -p*x by ring, show y * -p = -p*y by ring, ← neg_div, neg_sub]

theorem signed_weight {U : ι → ι → ℂ} (hu : BasisRelations U)
    (p : ℝ) (hp : -1 < p) (x : ι → ℝ) (k l : ι) (hne : k ≠ l) :
    (2+p)*weight U (L p x) k l = weight U (fun i j => resolventGram p (x i) (x j)) k l := by
  have he (i j : ι) (c : ℝ) :
      (2+p)*(L p x i j*c) = 2*(avg (roots p x) i j*c) + resolventGram p (x i) (x j)*c := by
    unfold L
    rw [← mul_assoc, mul_div_cancel₀ _ (show 2+p ≠ 0 by linarith)]
    ring
  unfold weight
  simp only [Finset.mul_sum, he, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  rw [show (∑ i, ∑ j, avg (roots p x) i j * innerR (proj U i j k) (proj U i j l)) = 0
    from weight_avg hu _ k l hne, mul_zero, zero_add]

theorem equal_sign {U : ι → ι → ℂ} (hu : BasisRelations U)
    (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (x : ι → ℝ) (k l : ι) (hne : k ≠ l) :
    0 ≤ weight U (L p x) k l := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2+p by linarith)
  rw [signed_weight hu p (by linarith) x k l hne]
  apply weight_pos
  intro z
  have h := loewner_positive hp.le hp' (fun i => exp (-x i)) (fun _ => exp_pos _)
    (fun i => exp (-x i)*z i)
  refine le_of_le_of_eq h ?_
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [flip_gram]
  ring

theorem unequal_sign {U : ι → ι → ℂ} (hu : BasisRelations U)
    (p : ℝ) (hp : -1 < p) (hp' : p ≤ 0) (x : ι → ℝ) (k l : ι) (hne : k ≠ l) :
    weight U (L p x) k l ≤ 0 := by
  apply le_of_mul_le_mul_left _ (show 0 < 2+p by linarith)
  rw [signed_weight hu p hp x k l hne, mul_zero]
  have h := weight_pos (loewner_positive (neg_nonneg.mpr hp') (show -p ≤ 1 by linarith)
    (fun i => exp (x i)) (fun _ => exp_pos _)) U k l
  simp only [weight, neg_gram, neg_mul, Finset.sum_neg_distrib]
  exact neg_nonpos.mpr h

end
end RefinedBMVShift
end AssembledKernelSigns

-- FiniteComparison.lean
section AssembledFiniteComparison

/-! The finite stage of the proof, starting with the integrated right
side of (6). x and y are the logarithms of the spectra of A and C.
The sum is over ordered pairs, so no multiplicity factors are implicit. -/
namespace RefinedBMVShift
open Real
noncomputable section
variable {ι : Type} [Fintype ι]

def halfPowers (m : ℝ) (y : ι → ℝ) := fun k => exp (m*y k/2)

def pairMoment (m l k : ℝ) :=
  (m*exp ((m-1)*l+k) - (m-2)*exp (m*l))/2

def integrated (m : ℝ) (y : ι → ℝ) (k l : ι) :=
  pairMoment m (max (y k) (y l)) (min (y k) (y l))

def middle (U : ι → ι → ℂ) (a v : ι → ℝ) :=
  entryForm U (fun i j => a i * a j) v

def energy (U : ι → ι → ℂ) (a v : ι → ℝ) :=
  entryForm U (fun i j => (a i - a j)^2) v

private theorem pair_bounds (m l k : ℝ) (hm : 2 ≤ m) :
    let a := exp (m*l/2)
    let b := exp (m*k/2)
    let d := (a^2+b^2)/2
    d+(m-1)*(a*b-d) ≤ pairMoment m l k ∧ pairMoment m l k ≤ d := by
  dsimp only
  have h₁ : exp (m*l) = exp (m*l/2)^2 := by
    rw [pow_two, ← exp_add, show m*l/2+m*l/2 = m*l by ring]
  have h₂ : exp (m*k) = exp (m*k/2)^2 := by
    rw [pow_two, ← exp_add, show m*k/2+m*k/2 = m*k by ring]
  have h₃ := mul_le_mul_of_nonneg_left (tangent (m*l) ((m-1)*l+k))
    (show 0 ≤ m-1 by linarith)
  have h₄ := tangent (m*k) ((m-1)*l+k)
  have h₅ := pair_loss m l k hm
  unfold pairMoment
  rw [h₁] at h₃ ⊢
  rw [h₂] at h₄
  rw [h₁, h₂] at h₅
  constructor
  · linarith only [h₅]
  · linarith only [h₃, h₄]

omit [Fintype ι] in
private theorem sorted_bounds (m : ℝ) (hm : 2 ≤ m) (y : ι → ℝ) (k l : ι) :
    let v := halfPowers m y
    avg v k l + (m-1)*(v k*v l-avg v k l) ≤ integrated m y k l ∧
      integrated m y k l ≤ avg v k l := by
  unfold integrated avg halfPowers
  rcases le_total (y l) (y k) with h|h
  · rw [max_eq_left h, min_eq_right h]
    exact pair_bounds m _ _ hm
  · rw [max_eq_right h, min_eq_left h]
    dsimp only
    rw [add_comm (exp (m*y k/2)^2), mul_comm (exp (m*y k/2))]
    exact pair_bounds m _ _ hm

private theorem interpolate {U : ι → ι → ℂ} (hu : BasisRelations U)
    (p m b : ℝ) (hp : -1 < p) (hm : 2 ≤ m) (x y : ι → ℝ)
    (hb : (p ≤ 0 ∧ b = 0) ∨ (0 < p ∧ p ≤ 1 ∧ b = m-1)) :
    let a := roots p x
    let v := halfPowers m y
    entryForm U (avg a) v + b*(entryForm U (L p x) v - entryForm U (avg a) v) ≤
      spectralForm U (L p x) (integrated m y) := by
  let v := halfPowers m y
  have hd := diagonal_transfer hu (L p x) (roots p x) v (L_diag p hp x)
  change entryForm U (avg (roots p x)) v + b * (entryForm U (L p x) v - _) ≤ _
  rw [← hd, ← entry_eq]
  unfold spectralForm
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro l _
  have h := sorted_bounds m hm y k l
  dsimp only at h
  by_cases hkl : k = l
  · subst l
    have he : integrated m y k k = avg v k k := by
      have ha : v k * v k = avg v k k := by unfold avg; ring
      change avg v k k + (m-1)*(v k*v k-avg v k k) ≤ _ ∧ _ ≤ avg v k k at h
      rw [ha, sub_self, mul_zero, add_zero] at h
      exact le_antisymm h.2 h.1
    rw [he, show v k*v k = avg v k k by unfold avg; ring]
    linarith
  rcases hb with ⟨hn, hb⟩ | ⟨he,hp',hb⟩
  · rw [hb, zero_mul, add_zero]
    exact mul_le_mul_of_nonpos_left h.2 (unequal_sign hu p hp hn x k l hkl)
  · rw [hb]
    have ht := mul_le_mul_of_nonneg_left h.1 (equal_sign hu p he hp' x k l hkl)
    change weight U (L p x) k l * (avg v k l + (m-1)*(v k*v l-avg v k l)) ≤ _ at ht
    linarith only [ht]

private theorem charge (U : ι → ι → ℂ) (a v : ι → ℝ) (D : ι → ι → ℝ) (b c : ℝ)
    (h : ∀ i j, a i*a j+c*(a i-a j)^2 ≤ avg a i j+b*(D i j-avg a i j)) :
    middle U a v + c*energy U a v ≤
      entryForm U (avg a) v + b*(entryForm U D v - entryForm U (avg a) v) := by
  unfold middle energy entryForm
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  linarith only [mul_le_mul_of_nonneg_right (h i j) (Complex.normSq_nonneg (component U v i j))]

/-- Section 5 after moment integration, including r = 1. -/
theorem unequal_finite {U : ι → ι → ℂ} (hu : BasisRelations U)
    (p m : ℝ) (hp : -1 < p) (hp' : p ≤ 0) (hm : 2 ≤ m) (x y : ι → ℝ) :
    middle U (roots p x) (halfPowers m y) + (1/2)*energy U (roots p x) (halfPowers m y) ≤
      spectralForm U (L p x) (integrated m y) := by
  refine le_trans (charge U _ _ (L p x) 0 _ ?_)
    (interpolate hu p m 0 hp hm x y (.inl ⟨hp',rfl⟩))
  intro i j
  unfold avg
  exact le_of_eq (by ring)

/-- Section 6 with the improved constant, before the trace comparison. -/
theorem equal_finite {U : ι → ι → ℂ} (hu : BasisRelations U)
    (p m : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (hm : 2 ≤ m) (hpm : (m-1)*p = 1)
    (x y : ι → ℝ) :
    middle U (roots p x) (halfPowers m y) +
      ((m+2)/(6*m))*energy U (roots p x) (halfPowers m y) ≤
      spectralForm U (L p x) (integrated m y) := by
  refine le_trans (charge U _ _ (L p x) (m-1) _ ?_)
    (interpolate hu p m (m-1) (by linarith) hm x y (.inr ⟨hp,hp',rfl⟩))
  intro i j
  have hs := sharp_kernel p (x i) (x j) hp hp'
  have h₁ : m*p = 1+p := by linarith only [hpm]
  have hh : 3*m*(avg (roots p x) i j - L p x i j) ≤
      (roots p x i - roots p x j)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*p*(2+p) by positivity)
    unfold L
    rw [show ∀ a R : ℝ, 2*p*(2+p)*(3*m*(a-(2*a+R)/(2+p))) = 6*(m*p)*(p*a-R) by
      intro a R
      field_simp
      ring, h₁]
    unfold avg roots
    linarith only [hs]
  apply le_of_mul_le_mul_left _ (show 0 < 6*m by linarith)
  have ht := mul_le_mul_of_nonneg_left hh (show 0 ≤ m-1 by linarith)
  rw [mul_add, ← mul_assoc (6*m) ((m+2)/(6*m)), mul_div_cancel₀ _ (show 6*m ≠ 0 by linarith)]
  unfold avg at ht ⊢
  linarith only [ht]

end
end RefinedBMVShift
end AssembledFiniteComparison

-- LayerIntegral.lean
section AssembledLayerIntegral

/-! Integrate the *difference* in (6) on a common finite support.
At m=2 the layer operator is evaluation at zero. -/

namespace RefinedBMVShift
open Real MeasureTheory
noncomputable section

def layer (m : ℕ) (R : ℝ) (f : ℝ → ℝ) : ℝ :=
  if m = 2 then f 0 else
    (m : ℝ)*(m-1:ℝ)*(m-2:ℝ)/2 * ∫ u in (0:ℝ)..R, u^(m-3) * f u

def clippedPair (X Y u : ℝ) :=
  (X-u)*(Y-u) - max (u-X) 0 * max (u-Y) 0

private theorem poly_integral (d : ℕ) (X Y : ℝ) :
    (∫ u in (0:ℝ)..X, u^d * ((X-u)*(Y-u))) =
      X*Y*(X^(d+1)/(d+1:ℝ)) - (X+Y)*(X^(d+2)/(d+2:ℝ)) + X^(d+3)/(d+3:ℝ) := by
  have he (u : ℝ) : u^d * ((X-u)*(Y-u)) =
      (X*Y)*u^d - (X+Y)*u^(d+1) + u^(d+2) := by
    rw [pow_succ, pow_succ, pow_succ]
    ring
  have h₁ : Continuous (fun u : ℝ => X*Y*u^d) := by fun_prop
  have h₂ : Continuous (fun u : ℝ => (X+Y)*u^(d+1)) := by fun_prop
  have h₃ : Continuous (fun u : ℝ => u^(d+2)) := by fun_prop
  have h₄ : Continuous (fun u : ℝ => X*Y*u^d - (X+Y)*u^(d+1)) := h₁.sub h₂
  simp_rw [he]
  rw [intervalIntegral.integral_add (h₄.intervalIntegrable _ _)
    (h₃.intervalIntegrable _ _), intervalIntegral.integral_sub (h₁.intervalIntegrable _ _)
    (h₂.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

private theorem clipped_integral (d : ℕ) (R X Y : ℝ) (hx : 0 ≤ X) (hxy : Y ≤ X) (hr : X ≤ R) :
    (∫ u in (0:ℝ)..R, u^d * clippedPair X Y u) =
      X*Y*(X^(d+1)/(d+1:ℝ)) - (X+Y)*(X^(d+2)/(d+2:ℝ)) + X^(d+3)/(d+3:ℝ) := by
  have hc : Continuous (fun u : ℝ => u^d * clippedPair X Y u) := by unfold clippedPair; fun_prop
  have hz : (∫ u in X..R, u^d * clippedPair X Y u) = ∫ _ in X..R, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hr
    intro u hu
    dsimp only [clippedPair]
    rw [max_eq_left (sub_nonneg.mpr hu.1.le), max_eq_left (sub_nonneg.mpr (hxy.trans hu.1.le))]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 X)
    (hc.intervalIntegrable X R), hz, intervalIntegral.integral_zero, add_zero, ← poly_integral]
  apply intervalIntegral.integral_congr_Ioo_of_le hx
  intro u hu
  dsimp only [clippedPair]
  rw [max_eq_right (sub_nonpos.mpr hu.2.le), zero_mul, sub_zero]

set_option maxHeartbeats 800000 in
private theorem ordered_moment (m : ℕ) (hm : 2 ≤ m) (R l k : ℝ)
    (hk : k ≤ l) (hr : exp l ≤ R) :
    layer m R (clippedPair (exp l) (exp k)) = pairMoment m l k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  cases d with
  | zero =>
    norm_num [layer, clippedPair, pairMoment, max_eq_right (neg_nonpos.mpr (exp_pos l).le),
      exp_add]
  | succ d =>
    rw [show 2 + d.succ = d+3 by omega]
    unfold layer pairMoment
    rw [if_neg (by omega), Nat.add_sub_cancel, clipped_integral d _ _ _
        (exp_pos l).le (exp_le_exp.mpr hk) hr,
        show ((↑(d+3 : ℕ) : ℝ)-1) = ↑(d+2 : ℕ) by push_cast; ring,
        exp_add, exp_nat_mul, exp_nat_mul]
    push_cast
    rw [show exp l ^ (d+3) = exp l ^ (d+1) * exp l * exp l by rw [pow_succ, pow_succ],
        show exp l ^ (d+2) = exp l ^ (d+1) * exp l by rw [pow_succ]]
    field_simp
    ring

theorem pair_integral (m : ℕ) (hm : 2 ≤ m) (R l k : ℝ) (hl : exp l ≤ R) (hk : exp k ≤ R) :
    layer m R (clippedPair (exp l) (exp k)) = pairMoment m (max l k) (min l k) := by
  rcases le_total k l with h|h
  · rw [max_eq_left h, min_eq_right h]
    exact ordered_moment m hm R l k h hl
  · rw [max_eq_right h, min_eq_left h,
        show clippedPair (exp l) (exp k) = clippedPair (exp k) (exp l) by
          funext u; unfold clippedPair; ring]
    exact ordered_moment m hm R k l h hk

end
end RefinedBMVShift
end AssembledLayerIntegral

-- ClippingIntegral.lean
section AssembledClippingIntegral

/-! Clipping and finite summation. The analytic inputs are the two
quadratic identities, positivity at the clipped input, and monotonicity
of the lower tail from the real integral. -/
namespace RefinedBMVShift
open Real MeasureTheory
noncomputable section
variable {ι : Type} [Fintype ι]

theorem layer_mono (m : ℕ) (hm : 2 ≤ m) (R : ℝ) (hr : 0 ≤ R)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : IntervalIntegrable g volume 0 R)
    (h : ∀ u, 0 ≤ u → u ≤ R → f u ≤ g u) : layer m R f ≤ layer m R g := by
  unfold layer
  split
  · exact h 0 le_rfl hr
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : (0:ℝ) ≤ (m:ℝ)-1 := by linarith
  have h₂ : (0:ℝ) ≤ (m:ℝ)-2 := by linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc (g : ℝ → ℝ) (hg : Continuous g) :
      Continuous (fun u : ℝ => u^(m-3) * g u) := by fun_prop
  apply intervalIntegral.integral_mono_on hr ((hc _ hf).intervalIntegrable _ _)
    (hg.continuousOn_mul (show ContinuousOn (fun u : ℝ => u^(m-3)) _ from
      (continuous_id.pow _).continuousOn))
  exact fun u hu => mul_le_mul_of_nonneg_left (h u hu.1 hu.2) (pow_nonneg hu.1 _)

theorem layer_sum (m : ℕ) (R : ℝ) (f : ι → ℝ → ℝ) (h : ∀ i, Continuous (f i)) :
    layer m R (fun u => ∑ i, f i u) = ∑ i, layer m R (f i) := by
  unfold layer
  by_cases hm : m = 2
  · simp only [if_pos hm]
  simp only [if_neg hm, Finset.mul_sum]
  have hi (i : ι) : Continuous (fun u : ℝ => u^(m-3) * f i u) :=
    (continuous_id.pow _).mul (h i)
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hi i).intervalIntegrable 0 R),
      Finset.mul_sum]

theorem layer_const (m : ℕ) (R a : ℝ) (f : ℝ → ℝ) :
    layer m R (fun u => a * f u) = a * layer m R f := by
  unfold layer
  split
  · rfl
  simp_rw [mul_left_comm (_ ^ (m-3)) a]
  rw [intervalIntegral.integral_const_mul]
  ring

def rhs (U : ι → ι → ℂ) (D : ι → ι → ℝ) (y : ι → ℝ) (u : ℝ) :=
  spectralForm U D (fun k l => clippedPair (exp (y k)) (exp (y l)) u)

theorem integrate_rhs (U : ι → ι → ℂ) (D : ι → ι → ℝ) (y : ι → ℝ)
    (m : ℕ) (hm : 2 ≤ m) (R : ℝ) (hr : ∀ k, exp (y k) ≤ R) :
    layer m R (rhs U D y) = spectralForm U D (integrated m y) := by
  let f := fun k l u => weight U D k l * clippedPair (exp (y k)) (exp (y l)) u
  have hc (k l) : Continuous (f k l) := by unfold f clippedPair; fun_prop
  have hd (k) : Continuous (fun u => ∑ l, f k l u) := by fun_prop
  change layer m R (fun u => ∑ k, ∑ l, f k l u) = _
  rw [layer_sum m R _ hd]
  unfold spectralForm
  apply Finset.sum_congr rfl
  intro k _
  rw [layer_sum m R _ (hc k)]
  apply Finset.sum_congr rfl
  intro l _
  unfold f integrated
  rw [layer_const, pair_integral m hm R _ _ (hr k) (hr l)]

def shifted (y : ι → ℝ) (u : ℝ) (k : ι) := exp (y k)-u
def negativePart (y : ι → ℝ) (u : ℝ) (k : ι) := max (u-exp (y k)) 0

theorem rhs_diff (U : ι → ι → ℂ) (D : ι → ι → ℝ) (y : ι → ℝ) (u : ℝ) :
    rhs U D y u = entryForm U D (shifted y u) - entryForm U D (negativePart y u) := by
  rw [← entry_eq, ← entry_eq]
  simp only [rhs, spectralForm, clippedPair, shifted, negativePart,
    mul_sub, Finset.sum_sub_distrib]

/-- The same D applies to both inputs. lo₀ and up₀ are taken at the
clipped input. At u=0 one uses the limiting split with both terms zero. -/
structure TailData (U : ι → ι → ℂ) (D : ι → ι → ℝ) (y : ι → ℝ) (R : ℝ) where
  upper : ℝ → ℝ
  lower : ℝ → ℝ
  up₀ : ℝ → ℝ
  lo₀ : ℝ → ℝ
  intUpper : IntervalIntegrable upper volume 0 R
  total : ∀ u, 0 ≤ u → u ≤ R → upper u + lower u = entryForm U D (shifted y u)
  clipped : ∀ u, 0 ≤ u → u ≤ R → up₀ u + lo₀ u = entryForm U D (negativePart y u)
  pos : ∀ u, 0 ≤ u → u ≤ R → 0 ≤ up₀ u
  mono : ∀ u, 0 ≤ u → u ≤ R → lower u ≤ lo₀ u

theorem integrate_clip {U : ι → ι → ℂ} {D : ι → ι → ℝ} {y : ι → ℝ} {R : ℝ}
    (data : TailData U D y R) (m : ℕ) (hm : 2 ≤ m) (hR : 0 ≤ R)
    (hr : ∀ k, exp (y k) ≤ R) :
    spectralForm U D (integrated m y) ≤ layer m R data.upper := by
  rw [← integrate_rhs U D y m hm R hr]
  have hc : Continuous (rhs U D y) := by unfold rhs spectralForm clippedPair; fun_prop
  apply layer_mono m hm R hR hc data.intUpper
  intro u h₀ h₁
  rw [rhs_diff, ← data.total u h₀ h₁, ← data.clipped u h₀ h₁]
  linarith only [data.pos u h₀ h₁, data.mono u h₀ h₁]

end
end RefinedBMVShift
end AssembledClippingIntegral

-- LayerMeasure.lean
section AssembledLayerMeasure

/-! Push the density part forward by (a,b) ↦ a^r b with weight 2a^r.
An atom (a,b) contributes density 2 a^(-r) (a^r b-z)₊ on z>0.
Consequently all the upper tails are ordinary tails of a single measure.
This file handles the moment calculation for any such measure. -/
namespace RefinedBMVShift
open MeasureTheory Set
noncomputable section

def tail (μ : Measure ℝ) (u : ℝ) := μ.real (Ici u)

theorem tail_int (μ : Measure ℝ) [IsFiniteMeasure μ] (R : ℝ) :
    IntervalIntegrable (tail μ) volume 0 R := by
  have h : Antitone (tail μ) := fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
  exact h.intervalIntegrable

private theorem tail_swap (μ : Measure ℝ) [IsFiniteMeasure μ] (R : ℝ) (hR : 0 ≤ R)
    (hs : ∀ᵐ z ∂μ, z ∈ Icc 0 R) (d : ℕ) :
    (∫ u in (0:ℝ)..R, u^d * tail μ u) = (∫ z, z^(d+1) ∂μ)/(d+1:ℝ) := by
  let ν := volume.restrict (Ioc (0:ℝ) R)
  let F := fun u z : ℝ => if u ≤ z then u^d else 0
  have hi : Integrable (Function.uncurry F) (ν.prod μ) := by
    have h₁ : Integrable (fun u : ℝ => u^d) ν :=
      ((continuous_pow d).intervalIntegrable 0 R).1
    have h₂ : Integrable (fun z : ℝ × ℝ => z.1^d * (1:ℝ)) (ν.prod μ) :=
      h₁.mul_prod (integrable_const (1:ℝ))
    have he : Function.uncurry F =
        {z : ℝ × ℝ | z.1 ≤ z.2}.indicator (fun z => z.1^d * (1:ℝ)) := by
      funext z
      simp [Function.uncurry, F, Set.indicator]
    rw [he]
    exact h₂.indicator (show MeasurableSet {z : ℝ × ℝ | z.1 ≤ z.2} from
        measurableSet_le measurable_fst measurable_snd)
  have h₁ (u : ℝ) : u^d * tail μ u = ∫ z, F u z ∂μ := by
    have he : F u = (Ici u).indicator (fun _ => u^d) := by ext; simp [F, Set.indicator]
    rw [he, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]
    rfl
  have h₂ (z : ℝ) (hz : z ∈ Icc 0 R) : (∫ u, F u z ∂ν) = z^(d+1)/(d+1:ℝ) := by
    have he : (fun u => F u z) = (Iic z).indicator (fun u => u^d) := by
      ext; simp [F, Set.indicator]
    rw [he, integral_indicator measurableSet_Iic]
    unfold ν
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le hz.2,
        ← intervalIntegral.integral_of_le hz.1, integral_pow, zero_pow (Nat.succ_ne_zero _),
        sub_zero]
  rw [intervalIntegral.integral_of_le hR]
  simp_rw [h₁]
  rw [integral_integral_swap hi, ← integral_div]
  exact integral_congr_ae (hs.mono fun z hz => h₂ z hz)

def weightedMoment (μ : Measure ℝ) (m : ℕ) :=
  (m:ℝ)*(m-1:ℝ)/2 * ∫ z, z^(m-2) ∂μ

theorem layer_tail (μ : Measure ℝ) [IsFiniteMeasure μ] (R : ℝ) (hR : 0 ≤ R)
    (hs : ∀ᵐ z ∂μ, z ∈ Icc 0 R) (m : ℕ) (hm : 2 ≤ m) :
    layer m R (tail μ) = weightedMoment μ m := by
  unfold layer weightedMoment
  split
  · next h =>
    subst m
    have h₀ : tail μ 0 = ∫ _ : ℝ, (1:ℝ) ∂μ := by
      unfold tail
      rw [← integral_indicator_one measurableSet_Ici]
      exact integral_congr_ae (hs.mono fun z hz => Set.indicator_of_mem
        (show z ∈ Ici 0 from hz.1) (1 : ℝ → ℝ))
    norm_num [h₀]
  · next h =>
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
    rw [show m = d+3 by omega, Nat.add_sub_cancel, tail_swap μ R hR hs,
        show d+3-2 = d+1 by omega]
    push_cast
    field_simp
    ring

end
end RefinedBMVShift
end AssembledLayerMeasure

-- PencilComparison.lean
section AssembledPencilComparison

/-! The real-integral interface. For fixed H, U and r, W varies over
positive eigenvalues of C in the basis U. pencil W s lists the ordered
eigenvalues of sA + T^(1/2) U diag(W) U* T^(1/2). A common kernel K
represents the scalar lower hinge. These analytic data still have to be
constructed. This file proves the order argument from the data. -/

namespace RefinedBMVShift
open MeasureTheory Set Real
noncomputable section
variable {ι : Type} [Fintype ι]

def pencilSum (K : ℝ → ℝ → ℝ → ℝ) (e : ℝ → ι → ℝ) (u s : ℝ) :=
  ∑ i, 2 * ∫ t in Ioi (e s i), K u s t

def lo (K : ℝ → ℝ → ℝ → ℝ) (e : ℝ → ι → ℝ) (u : ℝ) :=
  ∫ s in Ioi (0:ℝ), pencilSum K e u s

structure LowerKernel (ι : Type) [Fintype ι] where
  K : ℝ → ℝ → ℝ → ℝ
  pencil : (ι → ℝ) → ℝ → ι → ℝ
  pos : ∀ u s t, 0 ≤ u → 0 < s → 0 ≤ K u s t
  zero : ∀ s t, K 0 s t = 0
  ordered : ∀ (V W : ι → ℝ), (∀ i, 0 < V i) → V ≤ W → ∀ s, 0 < s → ∀ i, pencil V s i ≤ pencil W s i
  innerInt : ∀ u s w, 0 ≤ u → 0 < s → IntegrableOn (K u s) (Ioi w) volume
  outerInt : ∀ u (W : ι → ℝ), 0 ≤ u → (∀ i, 0 < W i) → IntegrableOn (pencilSum K (pencil W) u) (Ioi 0) volume

structure PencilData (U : ι → ι → ℂ) (D : ι → ι → ℝ) (y : ι → ℝ) (R : ℝ)
    extends LowerKernel ι where
  radius : 0 ≤ R
  bound : ∀ i, exp (y i) ≤ R
  μ : (ι → ℝ) → Measure ℝ
  finite : ∀ W, IsFiniteMeasure (μ W)
  support : ∀ᵐ z ∂(μ (fun i => exp (y i))), z ∈ Icc 0 R
  split : ∀ u (W : ι → ℝ), 0 ≤ u → u ≤ R → (∀ i, 0 < W i) → W ≤ (fun i => exp (y i)) →
    tail (μ W) u + lo K (pencil W) u = entryForm U D (fun i => W i-u)

variable {U : ι → ι → ℂ} {D : ι → ι → ℝ} {y : ι → ℝ} {R : ℝ}

theorem LowerKernel.mono (P : LowerKernel ι) (u : ℝ) (hu : 0 ≤ u)
    (V W : ι → ℝ) (hv : ∀ i, 0 < V i) (h : V ≤ W) :
    lo P.K (P.pencil W) u ≤ lo P.K (P.pencil V) u := by
  apply setIntegral_mono_on (P.outerInt u W hu (fun i => (hv i).trans_le (h i)))
    (P.outerInt u V hu hv) measurableSet_Ioi
  intro s hs
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact setIntegral_mono_set (P.innerInt u s _ hu hs)
    (Filter.Eventually.of_forall fun t => P.pos u s t hu hs)
    (Filter.Eventually.of_forall fun _ ht => Ioi_subset_Ioi (P.ordered V W hv h s hs i) ht)

theorem lower_mono (P : PencilData U D y R) (u : ℝ) (hu : 0 ≤ u)
    (V W : ι → ℝ) (hv : ∀ i, 0 < V i) (h : V ≤ W) :
    lo P.K (P.pencil W) u ≤ lo P.K (P.pencil V) u :=
  P.toLowerKernel.mono u hu V W hv h

theorem entry_neg (U : ι → ι → ℂ) (D : ι → ι → ℝ) (v : ι → ℝ) :
    entryForm U D (fun i => -v i) = entryForm U D v := by
  rw [← entry_eq, ← entry_eq]
  simp only [neg_mul_neg]

/-- The lower tail at the original input is bounded by the clipped form.
For u=0 no singular clipped matrix is needed. -/
theorem lower_clip (P : PencilData U D y R) (u : ℝ) (hu : 0 ≤ u) (hr : u ≤ R) :
    lo P.K (P.pencil (fun i => exp (y i))) u ≤ entryForm U D (negativePart y u) := by
  rcases hu.eq_or_lt with h|h
  · subst u
    have hn : negativePart y 0 = fun _ => 0 := by
      funext i
      simp [negativePart, max_eq_right (neg_nonpos.mpr (exp_pos (y i)).le)]
    simp [hn, lo, pencilSum, P.zero, entryForm, component]
  let V := fun i => min (exp (y i)) u
  have hv : ∀ i, 0 < V i := fun i => lt_min (exp_pos _) h
  have hl : V ≤ (fun i => exp (y i)) := fun _ => min_le_left _ _
  have he : (fun i => V i-u) = fun i => -negativePart y u i := by
    funext i
    unfold V negativePart
    rcases le_total (exp (y i)) u with hi|hi
    · rw [min_eq_left hi, max_eq_left (sub_nonneg.mpr hi), neg_sub]
    · rw [min_eq_right hi, max_eq_right (sub_nonpos.mpr hi), neg_zero, sub_self]
  have hq := P.split u V hu hr hv hl
  rw [he, entry_neg] at hq
  exact (lower_mono P u hu V _ hv hl).trans
    (le_of_le_of_eq (le_add_of_nonneg_left measureReal_nonneg) hq)

theorem pencil_comparison (P : PencilData U D y R) (m : ℕ) (hm : 2 ≤ m) :
    spectralForm U D (integrated m y) ≤ weightedMoment (P.μ (fun i => exp (y i))) m := by
  let W := fun i => exp (y i)
  let _ := P.finite W
  let F := tail (P.μ W)
  let G := lo P.K (P.pencil W)
  let Q := fun u => entryForm U D (negativePart y u)
  let data : TailData U D y R :=
    { upper := F, lower := G, up₀ := fun u => Q u - G u, lo₀ := G
      intUpper := tail_int (P.μ W) R
      total := fun u hu hr => P.split u W hu hr (fun i => exp_pos _) le_rfl
      clipped := fun u _ _ => sub_add_cancel _ _
      pos := fun u hu hr => sub_nonneg.mpr (lower_clip P u hu hr)
      mono := fun _ _ _ => le_rfl }
  rw [← layer_tail (P.μ W) R P.radius P.support m hm]
  exact integrate_clip data m hm P.radius P.bound

end
end RefinedBMVShift
end AssembledPencilComparison

-- SpectralFrame.lean
section AssembledSpectralFrame

/-! Spectral frames and concrete matrices for the statement in WordMean. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {d : ℕ}

abbrev Rotation (d : ℕ) := unitary (CMatrix d)

def diagR (a : Fin d → ℝ) : CMatrix d := diagonal fun i => (a i : ℂ)
def synth (U : Rotation d) (a : Fin d → ℝ) : CMatrix d :=
  (U : CMatrix d) * diagR a * star (U : CMatrix d)

theorem rotation_relations (U : Rotation d) : BasisRelations (U : CMatrix d) where
  rows := by
    intro i j h
    have hu : (U : CMatrix d) * (U : CMatrix d)ᴴ = 1 := U.property.2
    simpa only [mul_apply, conjTranspose_apply, one_apply_ne h, proj,
      Complex.star_def] using congrArg (fun A : CMatrix d => A i j) hu
  cols := by
    intro k l h
    have hu : (U : CMatrix d)ᴴ * (U : CMatrix d) = 1 := U.property.1
    simpa only [mul_apply, conjTranspose_apply, Complex.star_def, one_apply_ne h.symm,
      mul_comm] using congrArg (fun A : CMatrix d => A l k) hu

theorem synth_apply (U : Rotation d) (a : Fin d → ℝ) (i j : Fin d) :
    synth U a i j = component (U : CMatrix d) a i j := by
  unfold synth diagR
  rw [mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_diagonal, star_eq_conjTranspose, conjTranspose_apply, Complex.star_def]
  unfold proj
  ring

theorem middle_trace (U : Rotation d) (a v : Fin d → ℝ) :
    middle (U : CMatrix d) a v = ((diagR a * synth U v)^2).trace.re := by
  have hh (j i : Fin d) : synth U v j i = conj (synth U v i j) := by
    rw [synth_apply, synth_apply]
    simp only [component, proj, map_sum, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold middle entryForm
  rw [pow_two, trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply, mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold diagR
  rw [diagonal_mul, diagonal_mul, hh j i, ← synth_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

theorem exp_diag (x : Fin d → ℝ) :
    exp (diagR x) = diagR (fun i => Real.exp (x i)) := by
  unfold diagR
  rw [Matrix.exp_diagonal, Pi.exp_def]
  congr 1
  funext i
  rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

theorem scaled_spectral {H : CMatrix d} (h : H.IsHermitian) (t : ℝ) :
    let V : CMatrix d := h.eigenvectorUnitary
    star V * exp (t • H) * V = diagR (fun i => Real.exp (t * h.eigenvalues i)) := by
  let V : CMatrix d := h.eigenvectorUnitary
  have hV : IsUnit V := Unitary.isUnit_coe
  have he : V⁻¹ = star V := Matrix.inv_eq_left_inv h.eigenvectorUnitary.property.1
  have hd : star V * H * V = diagR h.eigenvalues := by
    have h₀ := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h₀
    exact h₀
  change star V * exp (t • H) * V = _
  rw [← he, ← Matrix.exp_conj' V _ hV, he, Matrix.mul_smul, Matrix.smul_mul, hd]
  have hscale : t • diagR h.eigenvalues = diagR (fun i => t * h.eigenvalues i) := by
    ext i j
    by_cases hij : i = j <;> simp [diagR, hij, Complex.real_smul]
  rw [hscale, exp_diag]

theorem exp_positive {K : CMatrix d} (h : K.IsHermitian) : (exp K).PosDef := by
  let B := exp ((1/2:ℝ) • K)
  have hb : B.IsHermitian := (h.smul (show IsSelfAdjoint (1/2:ℝ) from rfl)).exp
  have he : Bᴴ * B = exp K := by
    rw [hb.eq]
    unfold B
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul,
      show (1/2:ℝ)+1/2=1 by norm_num, one_smul]
  rw [← he]
  exact PosDef.conjTranspose_mul_self B (mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_exp _))

def boost (p : ℝ) (x : Fin d → ℝ) := fun i => Real.exp ((1+p)*x i/2)

structure Frame (H K : CMatrix d) (p : ℝ) where
  V : Rotation d
  U : Rotation d
  x : Fin d → ℝ
  y : Fin d → ℝ
  basis : ∀ t : ℝ, star (V : CMatrix d) * exp (t • H) * (V : CMatrix d) =
    diagR (fun i => Real.exp (t * x i))
  product : star (V : CMatrix d) * exp K * (V : CMatrix d) =
    diagR (roots p x) * synth U (fun i => Real.exp (y i)) * diagR (roots p x)

theorem frame_exists (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian) (p : ℝ) :
    Nonempty (Frame H K p) := by
  let V : CMatrix d := hH.eigenvectorUnitary
  let x := hH.eigenvalues
  let D := diagR (boost p x)
  let T := diagR (roots p x)
  have hs : Dᴴ = D := by
    simp [D, diagR]
  have ht : T * D = 1 := by
    unfold T D diagR
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul]
    simp only [roots, rootT, boost, ← Real.exp_add, show -(1+p)*x i/2+(1+p)*x i/2 = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  have hV : IsUnit V := Unitary.isUnit_coe
  have hD : IsUnit D := ⟨⟨D, T, mul_eq_one_comm.mp ht, ht⟩, rfl⟩
  let A := star V * exp K * V
  have ha : A.PosDef := (exp_positive hK).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr hV)
  have hc : (D * A * D).PosDef := by
    simpa only [hs] using ha.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hD)
  let y := fun i => Real.log (hc.1.eigenvalues i)
  refine ⟨hH.eigenvectorUnitary, hc.1.eigenvectorUnitary, x, y, scaled_spectral hH, ?_⟩
  have he : D * A * D = synth hc.1.eigenvectorUnitary (fun i => Real.exp (y i)) := by
    have hz := hc.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hz
    simp only [y, Real.exp_log (hc.eigenvalues_pos _)]
    exact hz
  change A = T * _ * T
  rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ht, Matrix.one_mul,
    Matrix.mul_assoc, mul_eq_one_comm.mp ht, Matrix.mul_one]

end
end RefinedBMVShift
end AssembledSpectralFrame

-- ProductLimit.lean
section AssembledProductLimit

/-! A local inverse of exp gives the product formula for any differentiable
curve through 1 in a real Banach algebra. No matrix logarithm is assumed. -/
namespace RefinedBMVShift
open NormedSpace Filter
open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A]

theorem power_limit {f : ℝ → A} {X : A} (h₀ : f 0 = 1) (h : HasDerivAt f X 0) :
    Tendsto (fun j : ℕ => (f (j:ℝ)⁻¹)^j) atTop (𝓝 (exp X)) := by
  let I := ContinuousLinearEquiv.refl ℝ A
  have he : HasStrictFDerivAt exp (I : A →L[ℝ] A) 0 := hasStrictFDerivAt_exp_zero
  let g := he.localInverse exp I 0
  have hz : f 0 = exp (0:A) := by rw [h₀, exp_zero]
  have hg : g (f 0) = 0 := by rw [hz]; exact he.localInverse_apply_image
  have hd : HasDerivAt (g ∘ f) X 0 :=
    he.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq _ h hz.symm
  have ht : Tendsto (fun j : ℕ => (j:ℝ)⁻¹) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun j : ℕ => (j:ℝ) • g (f (j:ℝ)⁻¹)) atTop (𝓝 X) := by
    simpa only [Function.comp_def, zero_add, hg, sub_zero, inv_inv] using
      hd.tendsto_slope_zero_right.comp ht
  have hf := h.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
  rw [hz] at hf
  apply ((exp_continuous.tendsto _).comp hs).congr'
  filter_upwards [hf.eventually he.eventually_right_inverse] with j hj
  change exp ((j:ℝ) • g (f (j:ℝ)⁻¹)) = _
  rw [Nat.cast_smul_eq_nsmul, exp_nsmul]
  exact congrArg (fun v : A => v ^ j) hj

theorem symmetric_product_limit (X Y : A) :
    Tendsto (fun j : ℕ =>
      (exp ((j:ℝ)⁻¹ • X) * exp ((j:ℝ)⁻¹ • Y) * exp ((j:ℝ)⁻¹ • X))^j)
      atTop (𝓝 (exp (X+Y+X))) := by
  apply power_limit (f := fun t : ℝ => exp (t • X) * exp (t • Y) * exp (t • X))
  · simp
  have hx := hasDerivAt_exp_smul_const X (0:ℝ)
  have hy := hasDerivAt_exp_smul_const Y (0:ℝ)
  simpa only [zero_smul, exp_zero, one_mul, mul_one, Pi.mul_def] using (hx.mul hy).mul hx

end RefinedBMVShift
end AssembledProductLimit

-- TraceStep.lean
section AssembledTraceStep

/-! Use one trace inequality twice. ALT below is the spectral form of
Araki–Lieb–Thirring with positive integer outer powers, in the direction
needed here. Araki.lean discharges this hypothesis. The limiting argument is proved. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace Filter
open scoped Topology
noncomputable section
variable {d : ℕ}

def SpectralPath (X : ℝ → CMatrix d) : Prop :=
  ∃ (U : Rotation d) (x : Fin d → ℝ), ∀ t, X t = synth U (fun i => Real.exp (t*x i))

def ALT (d : ℕ) : Prop :=
  ∀ (X Y : ℝ → CMatrix d), SpectralPath X → SpectralPath Y →
    ∀ (M Q : ℕ) (z : ℝ), 0 < Q → Q ≤ M → (M:ℝ)*z = Q →
      ((X z * Y z * X z)^M).trace.re ≤ ((X 1 * Y 1 * X 1)^Q).trace.re

def testProduct (H K : CMatrix d) (n m : ℕ) :=
  let E := exp (((n:ℝ)/(2*m:ℝ)) • H)
  ((E * exp K * E)^m).trace.re

theorem hermitian_path {H : CMatrix d} (h : H.IsHermitian) :
    SpectralPath (fun t : ℝ => exp (t • H)) := by
  refine ⟨h.eigenvectorUnitary,h.eigenvalues, fun t => ?_⟩
  let V : CMatrix d := h.eigenvectorUnitary
  have hu : V * star V = 1 := h.eigenvectorUnitary.property.2
  unfold synth
  rw [← scaled_spectral h t]
  change _ = V * (star V * _ * V) * star V
  rw [← Matrix.mul_assoc V (star V * _) V, ← Matrix.mul_assoc V (star V), hu,
    Matrix.one_mul, Matrix.mul_assoc, hu, Matrix.mul_one]

open scoped Matrix.Norms.Operator in
theorem exp_le_product (alt : ALT d) {H K : CMatrix d} (hH : H.IsHermitian)
    (hK : K.IsHermitian) (n m : ℕ) (hm : 0 < m) :
    (exp (n • H + m • K)).trace.re ≤ testProduct H K n m := by
  let a := (n:ℝ)/(2*m:ℝ)
  let X := a • H
  have hx : X.IsHermitian := hH.smul (show IsSelfAdjoint a from rfl)
  have hs : m • (X+K+X) = n • H + m • K := by
    have h₁ : (m:ℝ)*a + (m:ℝ)*a = n := by
      unfold a
      field_simp
      ring
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ n,
        ← Nat.cast_smul_eq_nsmul ℝ m K, smul_add, smul_add, add_right_comm]
    unfold X
    rw [smul_smul, ← add_smul, h₁]
  have ht := (symmetric_product_limit X K).pow m
  erw [← NormedSpace.exp_nsmul m (X+K+X), hs] at ht
  have hc : Continuous (fun A : CMatrix d => A.trace.re) := by
    simp only [Matrix.trace, diag_apply]
    fun_prop
  refine le_of_tendsto ((hc.tendsto _).comp ht) ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hj' : (0:ℝ) < (j:ℝ) := by exact_mod_cast hj
  have hz : (↑(j*m) : ℝ)*(j:ℝ)⁻¹ = m := by rw [Nat.cast_mul]; field_simp
  have h := alt _ _ (hermitian_path hx) (hermitian_path hK) (j*m) m (j:ℝ)⁻¹ hm
    (Nat.le_mul_of_pos_left _ hj) hz
  simp only [one_smul, pow_mul] at h
  exact h

theorem product_single (H K : CMatrix d) :
    testProduct H K 1 1 = (exp H * exp K).trace.re := by
  let a : ℝ := (↑(1:ℕ) : ℝ)/(2*(↑(1:ℕ) : ℝ))
  change ((exp (a • H) * exp K * exp (a • H))^1).trace.re = _
  rw [pow_one, Matrix.trace_mul_cycle, ← Matrix.exp_add_of_commute _ _ (Commute.refl _),
    ← add_smul, show a+a = 1 by unfold a; norm_num, one_smul]

end
end RefinedBMVShift
end AssembledTraceStep

-- MiddleStep.lean
section AssembledMiddleStep

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace
noncomputable section
variable {d : ℕ}

private theorem diag_path (v : Fin d → ℝ) :
    SpectralPath (fun t => diagR (fun i => Real.exp (t * v i))) := by
  refine ⟨1, v, fun t => ?_⟩
  simp [synth]

private theorem trace_square (X Z : CMatrix d) :
    ((X * Z * X)^2).trace = ((X * X * Z)^2).trace := by
  rw [pow_two, pow_two, ← Matrix.mul_assoc _ (X * Z) X, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

private theorem change_basis (V : Rotation d) (A B : CMatrix d) (m : ℕ) :
    ((A * B * A)^m).trace =
    (((star (V : CMatrix d) * A * (V : CMatrix d)) *
      (star (V : CMatrix d) * B * (V : CMatrix d)) *
      (star (V : CMatrix d) * A * (V : CMatrix d)))^m).trace := by
  let g := Unitary.conjStarAlgAut ℂ (CMatrix d) (star V)
  have he (M : CMatrix d) : g M = star (V : CMatrix d) * M * (V : CMatrix d) :=
    Unitary.conjStarAlgAut_star_apply _ _
  rw [← he, ← he, ← map_mul, ← map_mul, ← map_pow, he, Matrix.trace_mul_cycle,
    show (V : CMatrix d) * star (V : CMatrix d) = 1 from V.property.2, Matrix.one_mul]

def offset (n m : ℕ) : ℝ := (n:ℝ)/((m:ℝ)-1)-1

private theorem scale_diag (n m : ℕ) (hm : 2 ≤ m) (x : Fin d → ℝ) :
    let p := offset n m
    diagR (fun i => Real.exp (((n:ℝ)/(2*m:ℝ))*x i)) * diagR (roots p x) =
      diagR (fun i => Real.exp ((2/(m:ℝ)) * (-(1+p)*x i/4))) := by
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ : (0:ℝ) < m := by linarith
  have h₂ : (0:ℝ) < (m:ℝ)-1 := by linarith
  dsimp only [diagR, roots, rootT, offset]
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  field_simp
  ring

private theorem sandwich (A T Z : CMatrix d) (h : A*T = T*A) :
    A * (T * Z * T) * A = (A*T) * Z * (A*T) := by
  calc
    _ = (A*T) * Z * (T*A) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]

set_option maxHeartbeats 650000 in
theorem product_le_middle (alt : ALT d) {H K : CMatrix d} (n m : ℕ) (hm : 2 ≤ m)
    (F : Frame H K (offset n m)) :
    testProduct H K n m ≤ middle (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) := by
  let p := offset n m
  let x := fun i => -(1+p)*F.x i/4
  let y := fun i => (m:ℝ)*F.y i/2
  let X := fun t : ℝ => diagR (fun i => Real.exp (t*x i))
  let Y := fun t : ℝ => synth F.U (fun i => Real.exp (t*y i))
  let z := 2/(m:ℝ)
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  have hz : (m:ℝ)*z = (↑(2:ℕ) : ℝ) := by unfold z; push_cast; field_simp
  have h := alt X Y (diag_path x) ⟨F.U,y,fun _ => rfl⟩ m 2 z (by decide) hm hz
  have hy : Y z = synth F.U (fun i => Real.exp (F.y i)) := by
    unfold Y z y
    congr 1
    funext i
    congr 1
    field_simp
  have hx : X 1 * X 1 = diagR (roots p F.x) := by
    unfold X x diagR
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    unfold roots rootT
    congr 2
    ring
  have h₁ : Y 1 = synth F.U (halfPowers m F.y) := by
    simp only [Y, one_mul]
    rfl
  rw [trace_square, hx, h₁, hy] at h
  let E := exp (((n:ℝ)/(2*m:ℝ)) • H)
  change ((E * exp K * E)^m).trace.re ≤ _
  rw [change_basis F.V E (exp K) m]
  unfold E
  rw [F.basis, F.product, middle_trace F.U]
  have hc (a b : Fin d → ℝ) : diagR a * diagR b = diagR b * diagR a := by
    unfold diagR
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  rw [sandwich _ _ _ (hc _ _), scale_diag n m hm]
  exact h

end
end RefinedBMVShift
end AssembledMiddleStep

-- SingularTrace.lean
section AssembledSingularTrace

/-! Elementary singular-value factorization and trace powers for invertible
square matrices. s indexes the logarithms of the singular values. -/

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Real
open scoped ComplexOrder
noncomputable section
variable {d : ℕ}

def scales (s : Fin d → ℝ) := diagR (fun i => exp (s i))
def mass (q : ℝ) (s : Fin d → ℝ) := ∑ i, exp (2*q*s i)

theorem scales_star (s : Fin d → ℝ) : star (scales s) = scales s := by
  rw [star_eq_conjTranspose]
  simp [scales, diagR, -Complex.ofReal_exp]

theorem scales_mul (s t : Fin d → ℝ) :
    scales s * scales t = scales (fun i => s i + t i) := by
  unfold scales diagR
  rw [diagonal_mul_diagonal]
  simp only [exp_add, Complex.ofReal_mul]

theorem scales_inv (s : Fin d → ℝ) : scales (-s) * scales s = 1 := by
  rw [scales_mul]
  simp [scales, diagR]

theorem scales_unit (s : Fin d → ℝ) : IsUnit (scales s) :=
  ⟨⟨_,_,mul_eq_one_comm.mp (scales_inv s),scales_inv s⟩,rfl⟩

theorem svd {A : CMatrix d} (h : IsUnit A) :
    ∃ (U V : Rotation d) (s : Fin d → ℝ),
      A = (U : CMatrix d) * scales s * (V : CMatrix d) := by
  have hp : (star A * A).PosDef :=
    PosDef.conjTranspose_mul_self A (mulVec_injective_iff_isUnit.mpr h)
  let V : CMatrix d := hp.1.eigenvectorUnitary
  let s := fun i => log (hp.1.eigenvalues i) / 2
  have hv : V * star V = 1 := hp.1.eigenvectorUnitary.property.2
  have hd : star V * (star A * A) * V = scales s * scales s := by
    have he := hp.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at he
    rw [scales_mul]
    have hh (i) : exp (s i+s i) = hp.1.eigenvalues i := by
      rw [show s i + s i = log (hp.1.eigenvalues i) by unfold s; ring,
        exp_log (hp.eigenvalues_pos i)]
    simp only [scales, hh]
    exact he
  let U := A * V * scales (-s)
  have hu : star U * U = 1 := by
    unfold U
    rw [star_mul, star_mul, scales_star]
    calc
      _ = scales (-s) * (star V * (star A * A) * V) * scales (-s) := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hd, ← Matrix.mul_assoc, scales_inv, Matrix.one_mul, mul_eq_one_comm.mp (scales_inv s)]
  refine ⟨⟨U,hu,mul_eq_one_comm.mp hu⟩, star hp.1.eigenvectorUnitary, s, ?_⟩
  change A = (A * V * scales (-s)) * scales s * star V
  rw [Matrix.mul_assoc (A*V), scales_inv, Matrix.mul_one, Matrix.mul_assoc, hv, Matrix.mul_one]

theorem mass_trace (U V : Rotation d) (s : Fin d → ℝ) (q : ℕ) :
    let A := (U : CMatrix d) * scales s * (V : CMatrix d)
    ((star A * A)^q).trace.re = mass q s := by
  let g := Unitary.conjStarAlgAut ℂ (CMatrix d) (star V)
  have hv : (V : CMatrix d) * star (V : CMatrix d) = 1 := V.property.2
  have hg (M : CMatrix d) : g M = star (V : CMatrix d) * M * (V : CMatrix d) :=
    Unitary.conjStarAlgAut_star_apply _ _
  have ht (M : CMatrix d) : (g M).trace = M.trace := by
    rw [hg, Matrix.trace_mul_cycle, hv, Matrix.one_mul]
  let A := (U : CMatrix d) * scales s * (V : CMatrix d)
  have he : star A * A = g (scales s * scales s) := by
    unfold A
    rw [star_mul, star_mul, scales_star, hg]
    have hu : star (U : CMatrix d) * (U : CMatrix d) = 1 := U.property.1
    calc
      _ = star (V : CMatrix d) * (scales s * (star (U : CMatrix d) * (U : CMatrix d)) *
          scales s) * (V : CMatrix d) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.mul_one]
  change ((star A * A)^q).trace.re = _
  rw [he, ← map_pow, ht, scales_mul]
  unfold scales diagR mass
  rw [diagonal_pow, trace_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.pow_apply]
  rw [← Complex.ofReal_pow, Complex.ofReal_re, ← exp_nat_mul]
  congr 1
  ring

end
end RefinedBMVShift
end AssembledSingularTrace

-- StripEdges.lean
section AssembledStripEdges

/-! Trace duality at the edges of a strip, using just doubly stochastic
coefficients and the exponential tangent inequality. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Real
open scoped ComplexConjugate
noncomputable section
variable {d : ℕ}

private theorem row_norm (U : Rotation d) (i : Fin d) :
    ∑ j, ‖(U : CMatrix d) i j‖^2 = 1 := by
  have hu : (U : CMatrix d) * (U : CMatrix d)ᴴ = 1 := U.property.2
  have h := congrArg (fun M : CMatrix d => (M i i).re) hu
  simpa only [mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq, one_apply_eq, Complex.one_re] using h

private theorem col_norm (U : Rotation d) (i : Fin d) :
    ∑ j, ‖(U : CMatrix d) j i‖^2 = 1 := by
  have h := row_norm (star U) i
  change (∑ j, ‖(U : CMatrix d)ᴴ i j‖^2) = 1 at h
  simpa only [conjTranspose_apply, Complex.star_def, Complex.norm_conj] using h

private theorem diagonal_norm (U : Rotation d) (i : Fin d) :
    ‖(U : CMatrix d) i i‖ ≤ 1 := by
  have h := Finset.single_le_sum
    (f := fun j => ‖(U : CMatrix d) i j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [row_norm] at h
  nlinarith [sq_nonneg (‖(U : CMatrix d) i i‖ - 1)]

def pairing (w : Fin d → ℂ) (A : CMatrix d) := ∑ i, w i * A i i

theorem left_edge (w : Fin d → ℂ) (A : CMatrix d) (h : A ∈ unitary (CMatrix d)) :
    ‖pairing w A‖ ≤ ∑ i, ‖w i‖ := by
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (diagonal_norm ⟨A,h⟩ i)

private def mix (U V : Rotation d) (i j : Fin d) :=
  (‖(U : CMatrix d) i j‖^2 + ‖(V : CMatrix d) j i‖^2)/2

private theorem mix_sum (U V : Rotation d) (a b : Fin d → ℝ) :
    (∑ i, ∑ j, (a i+b j)*mix U V i j) = (∑ i, a i) + ∑ j, b j := by
  have hr (i) : (∑ j, mix U V i j) = 1 := by
    unfold mix
    rw [← Finset.sum_div, Finset.sum_add_distrib, row_norm, col_norm]
    norm_num
  have hc (j) : (∑ i, mix U V i j) = 1 := by
    unfold mix
    rw [← Finset.sum_div, Finset.sum_add_distrib, col_norm, row_norm]
    norm_num
  simp only [add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => b j * mix U V i j)]
  simp only [← Finset.mul_sum, hc, hr, mul_one]

theorem edge_bound (w : Fin d → ℂ) (U V : Rotation d) (t a b : Fin d → ℝ)
    (h : ∀ i j, ‖w i‖ * exp (t j) ≤ a i+b j) :
    ‖pairing w ((U : CMatrix d)*scales t*(V : CMatrix d))‖ ≤ (∑ i, a i) + ∑ j, b j := by
  rw [← mix_sum U V]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [mul_apply, Finset.mul_sum]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro j _
  unfold scales diagR
  rw [mul_diagonal, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  have hh : 0 ≤ mix U V i j := by unfold mix; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i j) hh)
  have hs : ‖(U : CMatrix d) i j‖*‖(V : CMatrix d) j i‖ ≤ mix U V i j := by
    unfold mix
    linarith only [sq_nonneg (‖(U : CMatrix d) i j‖-‖(V : CMatrix d) j i‖)]
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ ‖w i‖ * exp (t j) by positivity)]

private theorem young_exp (q m a b : ℝ) (hq : 1 ≤ q) :
    exp ((2*m-m/q)*a) * exp b ≤
      (1-1/(2*q))*exp (2*m*a) + (1/(2*q))*exp (2*q*b) := by
  have hp : 0 < q := by linarith
  let c := (2*m-m/q)*a+b
  have he : (2*q-1)*(2*m*a-c)+(2*q*b-c) = 0 := by
    unfold c
    field_simp
    ring
  rw [← exp_add]
  apply le_of_mul_le_mul_left _ (show 0 < 2*q by positivity)
  rw [show 2*q * ((1-1/(2*q))*exp (2*m*a) + 1/(2*q)*exp (2*q*b)) =
      (2*q-1)*exp (2*m*a) + exp (2*q*b) by field_simp]
  change 2*q*exp c ≤ _
  linarith only [mul_le_mul_of_nonneg_left (tangent (2*m*a) c) (show 0 ≤ 2*q-1 by linarith),
    tangent (2*q*b) c, congrArg (fun u => exp c * u) he]

theorem right_edge (q m : ℝ) (hq : 1 ≤ q) (s t : Fin d → ℝ)
    (w : Fin d → ℂ) (hw : ∀ i, ‖w i‖ = exp ((2*m-m/q)*s i)) (U V : Rotation d) :
    ‖pairing w ((U : CMatrix d)*scales t*(V : CMatrix d))‖ ≤
      (1-1/(2*q))*mass m s + (1/(2*q))*mass q t := by
  unfold mass
  rw [Finset.mul_sum, Finset.mul_sum]
  apply edge_bound
  intro i j
  rw [hw]
  exact young_exp _ _ _ _ hq

end
end RefinedBMVShift
end AssembledStripEdges

-- StripAnalytic.lean
section AssembledStripAnalytic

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

end
end RefinedBMVShift
end AssembledStripAnalytic

-- StripCurve.lean
section AssembledStripCurve

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix
noncomputable section
variable {d : ℕ}

def curve (U : Rotation d) (x : Fin d → ℝ) (z : ℂ) : CMatrix d :=
  (U : CMatrix d) * diagonal (fun i => lineExp 0 (x i) z) * star (U : CMatrix d)

theorem good_curve (U : Rotation d) (x : Fin d → ℝ) : GoodMatrix (curve U x) := by
  have hd : GoodMatrix (fun z => diagonal fun i => lineExp 0 (x i) z) := by
    intro i j
    by_cases h : i = j
    · subst j
      simp only [diagonal_apply_eq]
      exact good_exp _ _
    · simp only [diagonal_apply_ne _ h]
      exact good_const _
  exact ((good_matrix_const (U : CMatrix d)).mul hd).mul (good_matrix_const _)

theorem curve_real (U : Rotation d) (x : Fin d → ℝ) (r : ℝ) :
    curve U x (r : ℂ) = synth U (fun i => Real.exp (r*x i)) := by
  simp only [curve, synth, diagR, lineExp, Complex.ofReal_zero, zero_add,
    Complex.ofReal_exp, Complex.ofReal_mul]

theorem curve_add (U : Rotation d) (x : Fin d → ℝ) (z w : ℂ) :
    curve U x (z+w) = curve U x z * curve U x w := by
  let g := Unitary.conjStarAlgAut ℂ (CMatrix d) U
  have he (u : ℂ) : curve U x u = g (diagonal fun i => lineExp 0 (x i) u) := rfl
  rw [he, he, he, ← map_mul, diagonal_mul_diagonal]
  simp only [lineExp, Complex.ofReal_zero, zero_add, add_mul, Complex.exp_add]

theorem curve_zero (U : Rotation d) (x : Fin d → ℝ) : curve U x 0 = 1 := by
  simp only [curve, lineExp, zero_mul, Complex.ofReal_zero, zero_add, Complex.exp_zero,
    diagonal_one, Matrix.mul_one]
  exact U.property.2

theorem curve_unit (U : Rotation d) (x : Fin d → ℝ) (z : ℂ) : IsUnit (curve U x z) := by
  exact ⟨⟨curve U x z, curve U x (-z),
    by rw [← curve_add, add_neg_cancel, curve_zero],
    by rw [← curve_add, neg_add_cancel, curve_zero]⟩,rfl⟩

theorem curve_imag (U : Rotation d) (x : Fin d → ℝ) (z : ℂ) (hz : z.re = 0) :
    curve U x z ∈ unitary (CMatrix d) := by
  apply (curve_unit U x z).mem_unitary_of_star_mul_self
  let g := Unitary.conjStarAlgAut ℂ (CMatrix d) U
  let v := fun i => lineExp 0 (x i) z
  have he : curve U x z = g (diagonal v) := rfl
  have hv (i) : star (v i) * v i = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp [v, line_norm, hz]
  have hd : star (diagonal v) = diagonal (fun i => star (v i)) := by
    ext i j
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  rw [he, ← map_star, ← map_mul, hd, diagonal_mul_diagonal]
  simp only [hv, diagonal_one, map_one]

theorem curve_self (U : Rotation d) (x : Fin d → ℝ) (r : ℝ) :
    star (curve U x (r:ℂ)) = curve U x (r:ℂ) := by
  rw [curve_real]
  change star ((U : CMatrix d) * scales (fun i => r*x i) * star (U : CMatrix d)) = _
  rw [star_mul, star_mul, star_star, scales_star, ← Matrix.mul_assoc]
  rfl

def lineProduct (U V : Rotation d) (x y : Fin d → ℝ) (z : ℂ) :=
  curve V (fun i => y i/2) z * curve U x z

theorem line_trace (U V : Rotation d) (x y : Fin d → ℝ) (r : ℝ) (n : ℕ) :
    let X := synth U (fun i => Real.exp (r*x i))
    let Y := synth V (fun i => Real.exp (r*y i))
    let A := lineProduct U V x y (r:ℂ)
    ((X * Y * X)^n).trace.re = ((star A * A)^n).trace.re := by
  let b := fun i => y i / 2
  have he : curve V b (r:ℂ) * curve V b (r:ℂ) = synth V (fun i => Real.exp (r*y i)) := by
    rw [← curve_add, ← Complex.ofReal_add, curve_real]
    congr 1
    funext i
    congr 1
    unfold b
    ring
  dsimp only [lineProduct]
  rw [star_mul, curve_self, curve_self, Matrix.mul_assoc (curve U _ _),
      ← Matrix.mul_assoc (curve V _ _), he, curve_real, Matrix.mul_assoc]

end
end RefinedBMVShift
end AssembledStripCurve

-- Araki.lean
section AssembledAraki

/-! Schatten interpolation. Pair with the singular vectors at the
interior point. No choice of analytic singular vectors is required.
The bound on the right edge is affine in the two trace powers. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Real
noncomputable section
variable {d : ℕ}

private def dual (m q : ℝ) (s : Fin d → ℝ) (z : ℂ) (i : Fin d) :=
  lineExp (2*m*s i) (-(m/q)*s i) z

private theorem dual_center (m q r : ℝ) (hq : 1 ≤ q) (hr : m*r = q) (s : Fin d → ℝ) :
    pairing (dual m q s r) (scales s) = (mass m s : ℂ) := by
  have hp : 0 < q := by linarith
  unfold pairing mass scales diagR
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : 2*m*s i+r*(-(m/q)*s i)+s i = 2*m*s i := by
    field_simp
    linarith only [congrArg (fun t => t*s i) hr]
  rw [diagonal_apply_eq]
  unfold dual lineExp
  rw [← Complex.ofReal_mul r, ← Complex.ofReal_add, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, ← exp_add, he]

private theorem interpolate_mass (m q r : ℝ) (hq : 1 ≤ q) (hr : m*r = q)
    (hp : 0 < r) (hr' : r ≤ 1) (s t : Fin d → ℝ) (G : ℂ → CMatrix d)
    (hg : GoodMatrix G) (hcenter : G r = scales s)
    (hleft : ∀ z : ℂ, z.re = 0 → G z ∈ unitary (CMatrix d))
    (hright : ∀ z : ℂ, z.re = 1 → ∃ A B : Rotation d,
      G z = (A : CMatrix d) * scales t * (B : CMatrix d)) :
    mass m s ≤ mass q t := by
  let f := fun z : ℂ => pairing (dual m q s z) (G z)
  have hf : Good f :=
    good_sum (fun i z => dual m q s z i * G z i i)
      (fun i => (good_exp _ _).mul (hg i i))
  have h₀ (z : ℂ) (hz : z.re = 0) : ‖f z‖ ≤ mass m s := by
    apply le_trans (left_edge _ _ (hleft z hz))
    simp only [dual, line_norm, hz, zero_mul, add_zero, mass, le_refl]
  have h₁ (z : ℂ) (hz : z.re = 1) : ‖f z‖ ≤
      (1-1/(2*q))*mass m s + (1/(2*q))*mass q t := by
    obtain ⟨A,B,h⟩ := hright z hz
    unfold f
    rw [h]
    apply right_edge q m hq s t
    intro i
    rw [dual, line_norm, hz]
    congr 1
    ring
  have ha : 0 ≤ mass m s := Finset.sum_nonneg fun _ _ => (exp_pos _).le
  have hb : 0 ≤ mass q t := Finset.sum_nonneg fun _ _ => (exp_pos _).le
  have hh : mass m s ≤ ‖f r‖ := by
    unfold f
    rw [hcenter, dual_center m q r hq hr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  have hq' : 0 < q := by linarith
  have hw : 0 ≤ 1-1/(2*q) := sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2*q)).mpr
    (by linarith))
  have h := strip_bound hf (mass m s) ((1-1/(2*q))*mass m s + (1/(2*q))*mass q t) r hp hr' (by positivity) h₀ h₁ hh
  apply le_of_mul_le_mul_left _ (show 0 < 1/(2*q) by positivity)
  linarith only [h]

theorem gram_interpolation (F : ℂ → CMatrix d) (hf : GoodMatrix F)
    (hunit : ∀ z, IsUnit (F z))
    (h₀ : ∀ z : ℂ, z.re = 0 → F z ∈ unitary (CMatrix d))
    (h₁ : ∀ z : ℂ, z.re = 1 → ∃ A B : Rotation d, F z = (A : CMatrix d) * F 1 * (B : CMatrix d))
    (m q : ℕ) (r : ℝ) (hq : 0 < q) (hm : q ≤ m) (hr : (m:ℝ)*r = q) :
    ((star (F r) * F r)^m).trace.re ≤ ((star (F 1) * F 1)^q).trace.re := by
  obtain ⟨A,B,s,hs⟩ := svd (hunit r)
  obtain ⟨C,D,t,ht⟩ := svd (hunit 1)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hm' : (q:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0:ℝ) < m := by linarith
  have hp : 0 < r := pos_of_mul_pos_right (by linarith : 0 < (m:ℝ)*r) hm₀.le
  have hr' : r ≤ 1 := le_of_mul_le_mul_left (by linarith : (m:ℝ)*r ≤ (m:ℝ)*1) hm₀
  let G := fun z => star (A : CMatrix d) * F z * star (B : CMatrix d)
  rw [hs, ht, mass_trace, mass_trace]
  apply interpolate_mass m q r hq' hr hp hr' s t G
  · exact ((good_matrix_const _).mul hf).mul (good_matrix_const _)
  · unfold G
    rw [hs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show star (A : CMatrix d)*A = 1 from A.property.1,
      Matrix.one_mul, Matrix.mul_assoc, show (B : CMatrix d)*star (B : CMatrix d) = 1 from B.property.2,
      Matrix.mul_one]
  · intro z hz
    exact (unitary (CMatrix d)).mul_mem
      ((unitary (CMatrix d)).mul_mem (star A).property (h₀ z hz)) (star B).property
  · intro z hz
    obtain ⟨L,R,he⟩ := h₁ z hz
    refine ⟨star A * L * C, D * R * star B, ?_⟩
    unfold G
    rw [he, ht]
    simp only [Submonoid.coe_mul, Unitary.coe_star, Matrix.mul_assoc]

theorem alt_proved (d : ℕ) : ALT d := by
  intro X Y hx hy m q r hq hm hr
  obtain ⟨U,x,hx⟩ := hx
  obtain ⟨V,y,hy⟩ := hy
  rw [hx, hy, hx 1, hy 1, line_trace, line_trace]
  simp only [Complex.ofReal_one]
  let b := fun i => y i/2
  apply gram_interpolation (lineProduct U V x y) _ _ _ _ m q r hq hm hr
  · exact (good_curve V b).mul (good_curve U x)
  · intro z
    exact (curve_unit V b z).mul (curve_unit U x z)
  · intro z hz
    exact (unitary (CMatrix d)).mul_mem (curve_imag V b z hz) (curve_imag U x z hz)
  · intro z hz
    have hi : (z-1).re = 0 := by simp [hz]
    refine ⟨⟨curve V b (z-1),curve_imag _ _ _ hi⟩,
      ⟨curve U x (z-1),curve_imag _ _ _ hi⟩, ?_⟩
    have hl : curve V b z = curve V b (z-1) * curve V b 1 := by
      rw [← curve_add, sub_add_cancel]
    have hu : curve U x z = curve U x 1 * curve U x (z-1) := by
      rw [← curve_add, add_comm, sub_add_cancel]
    change curve V b z * curve U x z = curve V b (z-1) * (curve V b 1 * curve U x 1) * curve U x (z-1)
    rw [hl, hu]
    simp only [Matrix.mul_assoc]

end
end RefinedBMVShift
end AssembledAraki

-- Reduction.lean
section AssembledReduction

/-! A conditional reduction to one analytic input, stated as a hypothesis. The word and matrix definitions are those of the
proposed statement in lefttosolve2/open-math-agents#217870. -/

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace
noncomputable section
variable {d : ℕ}

/-- The missing representation step. See PencilComparison for the precise
quadratic identity required for each smaller positive spectrum, and
LayerMeasure for the pushforward convention. This has no conclusion comparing
the word mean to a matrix power, trace exponential or spectral lower bound. -/
def WordRepresentation (d : ℕ) : Prop :=
  ∀ (n m : ℕ), 0 < n → n ≤ m → 2 ≤ m → ∀ (H K : CMatrix d),
    H.IsHermitian → K.IsHermitian →
    ∀ F : Frame H K (offset n m),
    ∃ (R : ℝ) (P : PencilData (F.U : CMatrix d) (L (offset n m) F.x) F.y R),
      weightedMoment (P.μ (fun i => Real.exp (F.y i))) m = averageTrace n m (exp H) (exp K)

def gap (n m : ℕ) := if n < m then (1/2:ℝ) else ((m:ℝ)+2)/(6*m:ℝ)

private theorem cases_offset {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m) :
    (n < m ∧ -1 < offset n m ∧ offset n m ≤ 0) ∨
    (n = m ∧ 0 < offset n m ∧ offset n m ≤ 1 ∧ ((m:ℝ)-1)*offset n m = 1) := by
  have h₁ : (0:ℝ) < n := by exact_mod_cast hn
  have h₂ : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h₃ : (0:ℝ) < (m:ℝ)-1 := by linarith
  unfold offset
  rcases h.eq_or_lt with he|hl
  · subst n
    right
    have hp : (m:ℝ)/((m:ℝ)-1)-1 = 1/((m:ℝ)-1) := by field_simp; ring
    rw [hp]
    exact ⟨rfl, by positivity, (div_le_iff₀ h₃).mpr (by linarith),
      mul_div_cancel₀ _ h₃.ne'⟩
  · have h₄ : (n:ℝ)+1 ≤ m := by exact_mod_cast hl
    left
    exact ⟨hl, by linarith only [div_pos h₁ h₃],
      sub_nonpos.mpr ((div_le_iff₀ h₃).mpr (by linarith))⟩

/-- Both a measure on thresholds and a direct layer integral can supply
the same finite comparison. -/
def IntegratedBound (d : ℕ) : Prop :=
  ∀ (n m : ℕ), 0 < n → n ≤ m → 2 ≤ m → ∀ (H K : CMatrix d),
    H.IsHermitian → K.IsHermitian → ∀ F : Frame H K (offset n m),
    spectralForm (F.U : CMatrix d) (L (offset n m) F.x) (integrated m F.y) ≤
      averageTrace n m (exp H) (exp K)

theorem WordRepresentation.integrated_bound (rep : WordRepresentation d) :
    IntegratedBound d := by
  intro n m hn h hm H K hH hK F
  obtain ⟨R,P,hP⟩ := rep n m hn h hm H K hH hK F
  exact (pencil_comparison P m hm).trans_eq hP

/-- The quantitative product bound retains all the slack from section 6. -/
theorem quantitative_of_integrated (rep : IntegratedBound d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) := by
  have hu := rotation_relations F.U
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  refine le_trans (add_le_add (product_le_middle (alt_proved d) n m hm F) (le_refl _)) ?_
  refine le_trans ?_ (rep n m hn h hm H K hH hK F)
  unfold gap
  rcases cases_offset hn h hm with ⟨hl,hp,hp'⟩|⟨he,hp,hp',hpm⟩
  · rw [if_pos hl]
    exact unequal_finite hu _ _ hp hp' hm' F.x F.y
  · rw [if_neg (not_lt.mpr he.ge)]
    exact equal_finite hu _ _ hp hp' hm' hpm F.x F.y

theorem ordered_of_integrated (rep : IntegratedBound d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m)
    {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    (exp (n • H + m • K)).trace.re ≤ averageTrace n m (exp H) (exp K) := by
  apply le_trans (exp_le_product (alt_proved d) hH hK n m (hn.trans_le h))
  by_cases hm : 2 ≤ m
  · obtain ⟨F⟩ := frame_exists H K hH hK (offset n m)
    refine le_trans (le_add_of_nonneg_right ?_) (quantitative_of_integrated rep hn h hm hH hK F)
    apply mul_nonneg
    · unfold gap
      split <;> positivity
    · unfold energy entryForm
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  · have hn' : n = 1 := by omega
    have hm' : m = 1 := by omega
    subst n m
    rw [product_single, single_pair]

/-- The proposed target, conditional on IntegratedBound. -/
theorem general_of_integrated (d n m : ℕ) (_hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (rep : IntegratedBound d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) := by
  rcases le_total n m with h|h
  · exact ordered_of_integrated rep hn h hH hK
  · rw [exchange, add_comm (n • H)]
    exact ordered_of_integrated rep hm h hK hH

/-- The quantitative product bound retains all the slack from section 6. -/
theorem quantitative_of_inputs (rep : WordRepresentation d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) :=
  quantitative_of_integrated rep.integrated_bound hn h hm hH hK F

theorem ordered_of_inputs (rep : WordRepresentation d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m)
    {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    (exp (n • H + m • K)).trace.re ≤ averageTrace n m (exp H) (exp K) :=
  ordered_of_integrated rep.integrated_bound hn h hH hK

/-- The proposed target, conditional on WordRepresentation. -/
theorem general_of_inputs (d n m : ℕ) (_hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (rep : WordRepresentation d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_integrated d n m _hd hn hm H K hH hK rep.integrated_bound

/-- Unconditional product-to-exponential comparison in arbitrary dimension. -/
theorem exponential_le_product {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (n m : ℕ) (hm : 0 < m) :
    (exp (n • H + m • K)).trace.re ≤ testProduct H K n m :=
  exp_le_product (alt_proved d) hH hK n m hm

/-- The first noncommutative case of the proposed statement, without extra inputs. -/
theorem one_each {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    (exp (H+K)).trace.re ≤ averageTrace 1 1 (exp H) (exp K) := by
  have h := exponential_le_product hH hK 1 1 Nat.one_pos
  rw [one_smul, one_smul, product_single] at h
  rw [single_pair]
  exact h

end
end RefinedBMVShift
end AssembledReduction

-- SegmentKernel.lean
section AssembledSegmentKernel

/-! Identify the coefficient in the integrated quadratic form with the
power average along a segment in the spectrum of the first letter. -/

namespace RefinedBMVShift
open Real Set
noncomputable section

private theorem seg_int (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (r+1)*(b-a)*(∫ t in (0:ℝ)..1, (a+t*(b-a))^r) = b^(r+1)-a^(r+1) := by
  let f := fun t : ℝ => a+t*(b-a)
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < f t := by
    unfold f
    rcases le_total a b with h|h
    · exact add_pos_of_pos_of_nonneg ha (mul_nonneg ht.1 (sub_nonneg.mpr h))
    · linarith only [mul_le_mul_of_nonpos_right ht.2 (sub_nonpos.mpr h), hb]
  have hc (x : ℝ) : ContinuousOn (fun t => f t ^ x) (Icc (0:ℝ) 1) :=
    (show ContinuousOn f (Icc 0 1) by unfold f; fun_prop).rpow_const
      (fun t ht => Or.inl (hp _ ht).ne')
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun t => f t^(r+1)) ((r+1)*(b-a)*f t^r) t := by
    have h : HasDerivAt f (b-a) t := by
      simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (b-a)).const_add a)
    have h' := h.rpow_const (p := r+1) (Or.inl (hp _ (Ioo_subset_Icc_self ht)).ne')
    exact h'.congr_deriv (by rw [add_sub_cancel_right]; ring)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hc _)
    hd ((continuousOn_const.mul (hc r)).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul] at he
  simpa [f] using he

private theorem root_eq (p x : ℝ) :
    (exp x)^(1+p) * (rootT p x)^2 = 1 := by
  unfold rootT
  rw [← exp_mul, pow_two, ← exp_add, ← exp_add,
      show x*(1+p)+(-(1+p)*x/2 + -(1+p)*x/2) = 0 by ring, exp_zero]

private theorem root_shift (p x : ℝ) :
    exp x * (rootT p x)^2 = exp (-p*x) := by
  unfold rootT
  rw [pow_two, ← exp_add, ← exp_add]
  congr 1
  ring

theorem segment_kernel {ι : Type} (p : ℝ) (hp : -1 < p) (x : ι → ℝ) (i j : ι) :
    L p x i j = (roots p x i)^2 * (roots p x j)^2 *
      ∫ t in (0:ℝ)..1, (exp (x i)+t*(exp (x j)-exp (x i)))^(1+p) := by
  have h₂ : 0 < 2+p := by linarith
  unfold L avg roots resolventGram
  split
  · next h =>
    simp only [h, sub_self, mul_zero, add_zero]
    simp only [intervalIntegral.integral_const, sub_zero, one_smul]
    rw [div_eq_iff h₂.ne']
    have he := root_eq p (x j)
    linear_combination -(2+p)*rootT p (x j)^2 * he
  · next h =>
    let a := exp (x i)
    let b := exp (x j)
    let v := (rootT p (x i))^2
    let w := (rootT p (x j))^2
    have hab : a-b ≠ 0 := sub_ne_zero.mpr (fun he => h (exp_injective he))
    have he := seg_int a b (1+p) (exp_pos _) (exp_pos _)
    rw [rpow_add (show 0 < b from exp_pos _) (1+p) 1, rpow_one,
        rpow_add (show 0 < a from exp_pos _) (1+p) 1, rpow_one] at he
    have hv : a^(1+p)*v = 1 := root_eq _ _
    have hw : b^(1+p)*w = 1 := root_eq _ _
    rw [← root_shift p (x j), ← root_shift p (x i)]
    change (2*((v+w)/2)+(b*w-a*v)/(a-b))/(2+p) =
      v*w*∫ t in (0:ℝ)..1, (a+t*(b-a))^(1+p)
    apply (div_eq_iff h₂.ne').mpr
    apply mul_right_cancel₀ hab
    rw [add_mul, div_mul_cancel₀ _ hab]
    linear_combination v*w*he - a*w*hv + b*v*hw

end
end RefinedBMVShift
end AssembledSegmentKernel

-- WordProjection.lean
section AssembledWordProjection

/-! Coefficient extraction from the smooth projection formula.
The noncommutative expansion keeps the order of the chosen sites. -/

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix
noncomputable section
variable {d : ℕ}

theorem pencil_expansion (A B : CMatrix d) (N : ℕ) (t : ℝ) :
    (t • A+B)^N = ∑ s : Finset (Fin N), t^s.card • word A B s := by
  let f := MultilinearMap.mkPiAlgebraFin ℝ N (CMatrix d)
  have h : (t • A+B)^N = f ((fun _ => t • A) + (fun _ => B)) :=
    (MultilinearMap.mkPiAlgebraFin_apply_const _).symm
  rw [h, f.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  let c := fun i => if i ∈ s then t else 1
  let z := fun i => if i ∈ s then A else B
  have he : s.piecewise (fun _ => t • A) (fun _ => B) = fun i => c i • z i := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi, c, z]
  have hp : ∏ i, c i = t^s.card := by
    unfold c
    rw [Finset.prod_ite_mem_eq s (fun _ => t), Finset.prod_const]
  rw [he, f.map_smul_univ c z, hp]
  rfl

def coeffTrace (A B : CMatrix d) (N k : ℕ) :=
  ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k, (word A B s).trace.re

theorem trace_expansion (A B : CMatrix d) (N : ℕ) (t : ℝ) :
    ((t • A+B)^N).trace.re =
      ∑ k ∈ Finset.range (N+1), coeffTrace A B N k * t^k := by
  rw [pencil_expansion, ← Finset.powerset_univ, Finset.sum_powerset,
    Finset.card_univ, Fintype.card_fin, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold coeffTrace
  rw [Matrix.trace_sum, Complex.re_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Matrix.trace_smul, (Finset.mem_powersetCard.mp hs).2,
      Complex.real_smul, Complex.re_ofReal_mul, mul_comm]

open Polynomial in
private theorem compare_coeff (N n : ℕ) (hn : n ≤ N) (a b : ℕ → ℝ)
    (h : ∀ t : ℝ, (∑ k ∈ Finset.range (N+1), a k * t^k) =
      ∑ k ∈ Finset.range (N+1), b k * t^k) : a n = b n := by
  let p := fun c : ℕ → ℝ => ∑ k ∈ Finset.range (N+1), C (c k) * X^k
  have he : p a = p b := by
    apply Polynomial.funext
    intro t
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact h t
  have hc (c : ℕ → ℝ) : (p c).coeff n = c n := by
    unfold p
    rw [finsetSum_coeff]
    simp [Nat.lt_succ_of_le hn]
  rw [← hc a, ← hc b, he]

abbrev Tests := (ℝ × ℝ → ℝ)
abbrev Functional := Tests →ₗ[ℝ] ℝ

def mon (n m : ℕ) : Tests := fun z => z.1^n * z.2^m
def projects (W : Functional) (A B : CMatrix d) :=
  ∀ (t : ℝ) (N : ℕ), W (fun z => (t*z.1+z.2)^N) = ((t • A+B)^N).trace.re

theorem word_formula (W : Functional) (A B : CMatrix d) (hw : projects W A B) (n m : ℕ) :
    W (mon n m) = averageTrace n m A B := by
  let N := n+m
  have hn : n ≤ N := Nat.le_add_right _ _
  have he (t : ℝ) : (fun z : ℝ × ℝ => (t*z.1+z.2)^N) =
      ∑ k ∈ Finset.range (N+1), ((N.choose k : ℝ)*t^k) • mon k (N-k) := by
    funext z
    rw [add_pow, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.smul_apply, smul_eq_mul, mon, mul_pow]
    ring
  have h := compare_coeff N n hn (fun k => (N.choose k : ℝ)*W (mon k (N-k)))
    (coeffTrace A B N) (by
      intro t
      rw [← trace_expansion, ← hw, he, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, smul_eq_mul]
      ring)
  change (N.choose n : ℝ)*W (mon n (N-n)) = _ at h
  rw [show N-n=m by unfold N; omega] at h
  change W _ = coeffTrace A B N n / (N.choose n : ℝ)
  rw [← h, mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.choose_pos hn).ne')]

end
end RefinedBMVShift
end AssembledWordProjection

-- QuadraticStep.lean
section AssembledQuadraticStep

/-! Recover Q from three scalar tests, including (2) for a^r b². -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Real Matrix
noncomputable section
variable {d : ℕ}

def factor (p a : ℝ) := exp ((1+p)*log a)
def threshold (p : ℝ) : Tests := fun z => factor p z.1 * z.2
def squareTest (p u : ℝ) : Tests := fun z => (threshold p z-u)^2 / factor p z.1

def secondEntry (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) (i j : Fin d) :=
  ((roots p x i * roots p x j : ℝ) : ℂ) * component (U : CMatrix d) V i j

structure QuadraticRule (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) (W : Functional) : Prop where
  zero : W (fun z => 1/factor p z.1) = ∑ i, roots p x i ^ 2
  first : W (fun z => z.2) = ∑ i, (secondEntry U p x V i i).re
  second : W (fun z => factor p z.1 * z.2^2) =
    ∑ i, ∑ j, Complex.normSq (secondEntry U p x V i j) *
      ∫ t in (0:ℝ)..1, (exp (x i)+t*(exp (x j)-exp (x i)))^(1+p)

private theorem translate (U : Rotation d) (V : Fin d → ℝ) (i j : Fin d) (u : ℝ) :
    component (U : CMatrix d) (fun k => V k-u) i j =
      component (U : CMatrix d) V i j - if i = j then (u:ℂ) else 0 := by
  have he : (∑ k, proj (U : CMatrix d) i j k) = if i = j then 1 else 0 := by
    have hu : (U : CMatrix d) * (U : CMatrix d)ᴴ = 1 := U.property.2
    simpa only [mul_apply, proj, conjTranspose_apply, Complex.star_def, one_apply] using
      congrArg (fun A : CMatrix d => A i j) hu
  unfold component
  simp only [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, he,
    ite_mul, one_mul, zero_mul]

theorem quadratic_test (U : Rotation d) (p : ℝ) (hp : -1 < p) (x V : Fin d → ℝ)
    (W : Functional) (h : QuadraticRule U p x V W) (u : ℝ) :
    W (squareTest p u) = entryForm (U : CMatrix d) (L p x) (fun i => V i-u) := by
  have he : squareTest p u = (fun z : ℝ × ℝ => factor p z.1 * z.2^2) -
      (2*u) • (fun z : ℝ × ℝ => z.2) + (u^2) • (fun z : ℝ × ℝ => 1/factor p z.1) := by
    funext z
    have hf : 0 < factor p z.1 := exp_pos _
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, squareTest, threshold]
    field_simp
    ring
  have h₂ : W (fun z => factor p z.1 * z.2^2) = entryForm (U : CMatrix d) (L p x) V := by
    rw [h.second]
    unfold entryForm
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [segment_kernel p hp]
    unfold secondEntry
    rw [map_mul, Complex.normSq_ofReal]
    ring
  rw [he, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    h₂, h.first, h.zero]
  unfold entryForm
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let z := component (U : CMatrix d) V
  have hv (j) : L p x i j * Complex.normSq
      (component (U : CMatrix d) (fun i => V i-u) i j) =
      L p x i j * Complex.normSq (z i j) +
      if i = j then u^2*roots p x i^2-2*u*(secondEntry U p x V i i).re else 0 := by
    rw [translate]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl, L_diag _ hp]
      simp only [z, secondEntry, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re]
      ring
    · rw [if_neg hij, if_neg hij, sub_zero, add_zero]
  simp_rw [hv, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  unfold z
  ring

end
end RefinedBMVShift
end AssembledQuadraticStep

-- PlanarProjection.lean
section AssembledPlanarProjection

/-! The pushforward and the exact remaining analytic data. W is only
used on the span of the tests displayed below. Linear extension to the
ambient space of all real functions need not preserve positivity outside
that span. The measure σ incorporates the factor 2 a^r, see Lean.md. -/

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Real MeasureTheory Set
noncomputable section
variable {d : ℕ}

def upperTest (p u : ℝ) : Tests := fun z =>
  (max (threshold p z-u) 0)^2 / factor p z.1
def lowerTest (p u : ℝ) : Tests := fun z =>
  (max (u-threshold p z) 0)^2 / factor p z.1

theorem test_split (p u : ℝ) : upperTest p u + lowerTest p u = squareTest p u := by
  funext z
  simp only [Pi.add_apply, upperTest, lowerTest, squareTest]
  rcases le_total u (threshold p z) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

theorem threshold_measurable (p : ℝ) : Measurable (threshold p) := by
  unfold threshold factor
  fun_prop

theorem change_weight (n m : ℕ) (hm : 2 ≤ m) (z : ℝ × ℝ) (hz : 0 < z.1) :
    threshold (offset n m) z ^ (m-2) =
      z.1^n * z.2^(m-2) / factor (offset n m) z.1 := by
  have h₂ : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ : (0:ℝ) < (m:ℝ)-1 := by linarith
  have he : factor (offset n m) z.1 ^ (m-2) * factor (offset n m) z.1 = z.1^n := by
    unfold factor
    rw [← exp_nat_mul, ← exp_add]
    have hx : (↑(m-2 : ℕ) : ℝ) * ((1+offset n m)*log z.1) + (1+offset n m)*log z.1 =
        (n:ℝ)*log z.1 := by
      rw [Nat.cast_sub hm]
      unfold offset
      push_cast
      field_simp
      ring
    rw [hx, exp_nat_mul, exp_log hz]
  unfold threshold
  rw [mul_pow, eq_div_iff (show factor (offset n m) z.1 ≠ 0 from (exp_pos _).ne'),
      mul_right_comm, he]

/-- A projection on ordinary polynomials and its second-derivative rule
on monomials divisible by the second variable squared. -/
structure PlanarRule (A B : CMatrix d) (p : ℝ) (W : Functional) (σ : Measure (ℝ × ℝ)) : Prop where
  projection : projects W A B
  positive : ∀ᵐ z ∂σ, 0 < z.1
  monomial : ∀ (j k : ℕ), 2 ≤ k →
    W (mon j k) = (k:ℝ)*((k:ℝ)-1)/2 * ∫ z, z.1^j * z.2^(k-2) / factor p z.1 ∂σ

theorem pushed_moment (A B : CMatrix d) (n m : ℕ) (hm : 2 ≤ m)
    (W : Functional) (σ : Measure (ℝ × ℝ)) (h : PlanarRule A B (offset n m) W σ) :
    weightedMoment (σ.map (threshold (offset n m))) m = averageTrace n m A B := by
  rw [← word_formula W A B h.projection, h.monomial n m hm]
  unfold weightedMoment
  rw [integral_map (threshold_measurable _).aemeasurable
    (show AEStronglyMeasurable (fun u : ℝ => u^(m-2)) _ from
      (continuous_pow _).aestronglyMeasurable)]
  congr 1
  exact integral_congr_ae (h.positive.mono fun z hz => change_weight n m hm z hz)


/-- Residual analytic obligations in scalar test-function form. Only the
base input needs a moment rule. At smaller spectra we only need positivity
of the upper tail, here supplied by a positive measure. -/
structure PlanarInputs {H K : CMatrix d} {p : ℝ} (F : Frame H K p) where
  R : ℝ
  radius : 0 ≤ R
  bound : ∀ i, exp (F.y i) ≤ R
  kernel : LowerKernel (Fin d)
  W : (Fin d → ℝ) → Functional
  σ : (Fin d → ℝ) → Measure (ℝ × ℝ)
  finite : ∀ V, IsFiniteMeasure (σ V)
  support : ∀ᵐ z ∂(σ (fun i => exp (F.y i))), threshold p z ∈ Icc 0 R
  base : PlanarRule (NormedSpace.exp H) (NormedSpace.exp K) p
    (W (fun i => exp (F.y i))) (σ (fun i => exp (F.y i)))
  tests : ∀ (u : ℝ) (V : Fin d → ℝ), 0 ≤ u → u ≤ R → (∀ i, 0 < V i) →
    V ≤ (fun i => exp (F.y i)) →
    W V (upperTest p u) = (σ V).real (threshold p ⁻¹' Ici u) ∧
    W V (lowerTest p u) = lo kernel.K (kernel.pencil V) u ∧
    QuadraticRule F.U p F.x V (W V)

def from_planar {H K : CMatrix d} {p : ℝ} {F : Frame H K p} (hp : -1 < p) (D : PlanarInputs F) :
    PencilData (F.U : CMatrix d) (L p F.x) F.y D.R where
  toLowerKernel := D.kernel
  radius := D.radius
  bound := D.bound
  μ := fun V => (D.σ V).map (threshold p)
  finite := by
    intro V
    let _ := D.finite V
    infer_instance
  support := (ae_map_iff (threshold_measurable _).aemeasurable measurableSet_Icc).mpr D.support
  split := by
    intro u V hu hr hv h
    obtain ⟨h₁,h₂,h₃⟩ := D.tests u V hu hr hv h
    unfold tail
    rw [map_measureReal_apply (threshold_measurable _) measurableSet_Ici,
      ← h₁, ← h₂, ← map_add, test_split, quadratic_test F.U p hp F.x V _ h₃]

/-- Only existence of the analytic data remains. This proposition contains
no word averages, matrix trace inequalities or desired conclusions. -/
def PlanarExistence (d : ℕ) : Prop :=
  ∀ (H K : CMatrix d), H.IsHermitian → K.IsHermitian →
    ∀ (p : ℝ), -1 < p → p ≤ 1 → ∀ F : Frame H K p, Nonempty (PlanarInputs F)

theorem representation_of_planar (h : PlanarExistence d) : WordRepresentation d := by
  intro n m hn hnm hm H K hH hK F
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hnm' : (n:ℝ) ≤ m := by exact_mod_cast hnm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd : (0:ℝ) < (m:ℝ)-1 := by linarith
  have h₀ : -1 < offset n m := by unfold offset; linarith [div_pos hn' hd]
  have h₁ : offset n m ≤ 1 := by
    unfold offset
    exact sub_le_iff_le_add.mpr ((div_le_iff₀ hd).mpr (by linarith))
  obtain ⟨D⟩ := h H K hH hK _ h₀ h₁ F
  exact ⟨D.R, from_planar h₀ D, pushed_moment _ _ _ _ hm _ _ D.base⟩

/-- Conditional theorem for all dimensions and positive counts. -/
theorem general_of_planar (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h : PlanarExistence d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_inputs d n m hd hn hm H K hH hK (representation_of_planar h)

end
end RefinedBMVShift
end AssembledPlanarProjection

-- PencilMoments.lean
section AssembledPencilMoments

/-! Recover the moments with zero, one and two copies of B by differentiating
the finite polynomial projection. No topology is required on the extension W. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix
open scoped Matrix.Norms.Operator
noncomputable section
variable {d : ℕ}

/-- Ordinary projection along all lines, only for nonnegative integer powers. -/
def powerLines (W : Functional) (A B : CMatrix d) :=
  ∀ (s t : ℝ) (n : ℕ), W (fun z => (s*z.1+t*z.2)^n) = ((s • A+t • B)^n).trace.re

theorem powerLines.projects_base {W : Functional} {A B : CMatrix d} (h : powerLines W A B) :
    projects W A B := by
  intro t n
  simpa using h t 1 n

private theorem scalar_deriv (W : Functional) (t : ℝ) (n : ℕ) (q : Tests) :
    HasDerivAt (fun y : ℝ => W (fun z => (z.1+y*z.2)^n * q z))
      ((n:ℝ) * W (fun z => (z.1+t*z.2)^(n-1) * (z.2*q z))) t := by
  induction n generalizing q with
  | zero => simpa using (hasDerivAt_const t (W q))
  | succ n ih =>
    have he (k : ℕ) (y : ℝ) (q : Tests) :
        W (fun z => (z.1+y*z.2)^(k+1)*q z) =
        W (fun z => (z.1+y*z.2)^k*(z.1*q z)) +
        y*W (fun z => (z.1+y*z.2)^k*(z.2*q z)) := by
      rw [← smul_eq_mul, ← map_smul, ← map_add]
      congr 1
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
      ring
    have hd := (ih (fun z => z.1*q z)).add
      ((hasDerivAt_id' t).mul (ih (fun z => z.2*q z)))
    simp_rw [he n]
    refine hd.congr_deriv ?_
    simp only [Nat.cast_succ, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel, he n, Nat.cast_succ]
      simp only [show ∀ z : ℝ × ℝ, z.2*(z.1*q z) = z.1*(z.2*q z) from fun z => mul_left_comm _ _ _]
      ring

private def trR : CMatrix d →L[ℝ] ℝ :=
  Complex.reCLM.comp (LinearMap.toContinuousLinearMap (traceLinearMap (Fin d) ℝ ℂ))

private theorem along {g : ℝ → CMatrix d} {v : CMatrix d} {t : ℝ}
    (h : HasDerivAt g v t) :
    HasDerivAt (fun x => (g x).trace.re) v.trace.re t :=
  trR.hasFDerivAt.comp_hasDerivAt t h

private theorem line_deriv (A B : CMatrix d) (t : ℝ) :
    HasDerivAt (fun y : ℝ => A+y • B) B t := by
  have hd := ((hasDerivAt_id' t).smul_const B).const_add A
  rw [one_smul] at hd
  exact hd

private theorem cyclic (X B : CMatrix d) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), X^(n-i)*B*X^i).trace.re =
      ((n:ℝ)+1) * (X^n*B).trace.re := by
  rw [trace_sum, Complex.re_sum]
  have h (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      (X^(n-i)*B*X^i).trace.re = (X^n*B).trace.re := by
    have hh := Finset.mem_range.mp hi
    rw [trace_mul_cycle, ← pow_add, show i+(n-i)=n by omega]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rfl

theorem first_projection {W : Functional} {A B : CMatrix d} (h : powerLines W A B)
    (t : ℝ) (n : ℕ) :
    W (fun z => (z.1+t*z.2)^n*z.2) = ((A+t • B)^n*B).trace.re := by
  have e (y : ℝ) : W (fun z => (z.1+y*z.2)^(n+1)) = ((A+y • B)^(n+1)).trace.re := by
    simpa using h 1 y (n+1)
  have hd := scalar_deriv W t (n+1) (fun _ => 1)
  simp only [mul_one, Nat.add_sub_cancel, Nat.cast_succ, e] at hd
  have hh := hd.unique (along ((line_deriv A B t).fun_pow' (n+1)))
  rw [Nat.pred_succ, cyclic] at hh
  exact mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0) hh

theorem second_projection {W : Functional} {A B : CMatrix d} (h : powerLines W A B)
    (n : ℕ) :
    ((n:ℝ)+1) * W (fun z => z.1^n*z.2^2) =
      (∑ i ∈ Finset.range (n+1), A^(n-i)*B*A^i*B).trace.re := by
  have hd := scalar_deriv W 0 (n+1) (fun z => z.2)
  simp only [first_projection h, Nat.add_sub_cancel, zero_mul, add_zero,
    Nat.cast_succ, ← pow_two] at hd
  have hh := hd.unique (along (((line_deriv A B 0).fun_pow' (n+1)).mul_const B))
  simpa only [Nat.pred_succ, zero_smul, add_zero, Finset.sum_mul] using hh

end
end RefinedBMVShift
end AssembledPencilMoments

-- SegmentMoments.lean
section AssembledSegmentMoments

/-! The gap sum is a uniform integral along a segment, also at repeated
eigenvalues. The second letter here can be any Hermitian matrix. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Real Set
noncomputable section
variable {d : ℕ}

def linePt (a b t : ℝ) := a + t*(b-a)

theorem integral_gap (a b : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*(∫ t in (0:ℝ)..1, linePt a b t ^ n) =
      ∑ k ∈ Finset.range (n+1), b^k*a^(n-k) := by
  by_cases h : a = b
  · subst b
    have hh := geom_sum₂_self a (n+1)
    simpa [linePt] using hh.symm
  have hf (t : ℝ) : HasDerivAt (linePt a b) (b-a) t := by
    have ht := ((hasDerivAt_id' t).mul_const (b-a)).const_add a
    rw [one_mul] at ht
    exact ht
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt (fun x => linePt a b x ^ (n+1))
      ((((n:ℝ)+1)*(b-a))*linePt a b t ^ n) t := by
    refine ((hf t).pow (n+1)).congr_deriv ?_
    rw [Nat.add_sub_cancel, Nat.cast_succ]
    ring
  have hc : Continuous (linePt a b) := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hc.pow (n+1)).continuousOn hd
    ((continuous_const.mul (hc.pow n)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul, mul_right_comm, Pi.pow_apply, Pi.pow_apply,
    show linePt a b 1=b by simp [linePt], show linePt a b 0=a by simp [linePt]] at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm h))
  simpa only [Nat.add_sub_cancel] using he.trans (geom_sum₂_mul b a (n+1)).symm

def segEval (a : Fin d → ℝ) (B : CMatrix d) (f : ℝ → ℝ) :=
  ∑ i, ∑ j, Complex.normSq (B i j) * ∫ t in (0:ℝ)..1, f (linePt (a i) (a j) t)

private theorem entry_gap (a : Fin d → ℝ) (B : CMatrix d) (hb : B.IsHermitian)
    (n k : ℕ) :
    ((diagR a)^(n-k)*B*(diagR a)^k*B).trace.re =
    ∑ i, ∑ j, Complex.normSq (B i j) * (a j ^ k * a i ^ (n-k)) := by
  unfold diagR
  rw [trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply, mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs : B j i = star (B i j) := (hb.apply j i).symm
  rw [diagonal_pow, diagonal_pow, mul_diagonal, diagonal_mul, hs]
  simp only [Pi.pow_apply, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply]
  ring

theorem segment_moments {a : Fin d → ℝ} {B : CMatrix d} {W : Functional}
    (hb : B.IsHermitian) (hw : powerLines W (diagR a) B) (n : ℕ) :
    W (fun z => z.1^n*z.2^2) = segEval a B (fun x => x^n) := by
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
  rw [second_projection hw, trace_sum, Complex.re_sum, segEval]
  simp_rw [entry_gap a B hb n]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm, integral_gap, Finset.mul_sum]

theorem zero_moments {a : Fin d → ℝ} {B : CMatrix d} {W : Functional}
    (hw : powerLines W (diagR a) B) (n : ℕ) :
    W (fun z => z.1^n) = ∑ i, (a i)^n := by
  simpa [diagR, diagonal_pow, trace_diagonal, Complex.re_sum, ← Complex.ofReal_pow]
    using hw 1 0 n

end
end RefinedBMVShift
end AssembledSegmentMoments

-- MomentDensity.lean
section AssembledMomentDensity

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

end
end RefinedBMVShift
end AssembledMomentDensity

-- ContinuousMoments.lean
section AssembledContinuousMoments

/-! Continuous coefficient functions recovered from ordinary powers. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Real Set
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {l h : ℝ}

private theorem inside (ha : ∀ i, a i ∈ Icc l h) (i j : Fin d) :
    MapsTo (linePt (a i) (a j)) (Icc 0 1) (Icc l h) := by
  intro t ht
  unfold linePt
  constructor
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr (ha j).1),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (ha i).1)]
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr (ha j).2),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (ha i).2)]

private theorem seg_intbl (ha : ∀ i, a i ∈ Icc l h) (i j : Fin d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l h)) :
    IntervalIntegrable (fun t => f (linePt (a i) (a j) t)) MeasureTheory.volume 0 1 :=
  (hf.comp (show ContinuousOn (linePt (a i) (a j)) (Icc 0 1) by unfold linePt; fun_prop)
    (inside ha i j)).intervalIntegrable_of_Icc zero_le_one

private theorem pos_seg (ha : ∀ i, a i ∈ Icc l h) (B : CMatrix d) :
    IntervalPositive (Icc l h) (segEval a B) where
  add f g hf hg := by
    unfold segEval
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_add (seg_intbl ha i j hf) (seg_intbl ha i j hg), mul_add]
  scale c f _ := by
    unfold segEval
    simp only [Finset.mul_sum, intervalIntegral.integral_const_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  mono f g hf hg hfg := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
    exact intervalIntegral.integral_mono_on zero_le_one (seg_intbl ha i j hf)
      (seg_intbl ha i j hg) (fun t ht => hfg _ (inside ha i j ht))

private theorem pos_zero (ha : ∀ i, a i ∈ Icc l h) :
    IntervalPositive (Icc l h) (fun f => ∑ i, f (a i)) where
  add _ _ _ _ := Finset.sum_add_distrib
  scale _ _ _ := (Finset.mul_sum ..).symm
  mono _ _ _ _ hfg := Finset.sum_le_sum fun i _ => hfg _ (ha i)

/-- The zero and two rules use only positivity in the respective degree. -/
theorem second_continuous {B : CMatrix d} {W : Functional}
    (ha : ∀ i, a i ∈ Icc l h) (hb : B.IsHermitian) (hw : powerLines W (diagR a) B)
    (hp : positiveAt W 2 (Icc l h)) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc l h)) :
    W (fun z => f z.1*z.2^2) = segEval a B f :=
  moment_unique (degree_positive hp) (pos_seg ha B) (segment_moments hb hw) f hf

theorem zero_continuous {B : CMatrix d} {W : Functional}
    (ha : ∀ i, a i ∈ Icc l h) (hw : powerLines W (diagR a) B)
    (hp : positiveAt W 0 (Icc l h)) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc l h)) :
    W (fun z => f z.1) = ∑ i, f (a i) := by
  have hh (n : ℕ) : atDegree W 0 (fun x => x^n) = ∑ i, (a i)^n := by
    simpa [atDegree] using zero_moments hw n
  simpa [atDegree] using moment_unique (degree_positive hp) (pos_zero ha) hh f hf

end
end RefinedBMVShift
end AssembledContinuousMoments

-- ProjectedQuadratic.lean
section AssembledProjectedQuadratic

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

end
end RefinedBMVShift
end AssembledProjectedQuadratic

-- PencilOrder.lean
section AssembledPencilOrder

/-! Eigenvalue monotonicity for a Hermitian pencil. For index k, impose
vanishing of the lower coordinates in one eigenbasis and the higher
coordinates in the other. The square map with a missing row has a kernel. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix
open scoped ComplexOrder
noncomputable section
variable {d : ℕ}

private theorem common_vector (U V : CMatrix d) {m : ℕ} (idx : Fin d → Fin m) (k : Fin d) :
    ∃ v : Fin d → ℂ, v ≠ 0 ∧
      (∀ i, idx k < idx i → (U *ᵥ v) i = 0) ∧
      (∀ i, idx i < idx k → (V *ᵥ v) i = 0) := by
  let M : CMatrix d := fun i j =>
    if idx k < idx i then U i j else if idx i < idx k then V i j else 0
  have hk (v : Fin d → ℂ) : (M.mulVecLin v) k = 0 := by
    change (M *ᵥ v) k = 0
    simp [mulVec, dotProduct, M]
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    intro he
    have hs := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp he)
    obtain ⟨v,hv⟩ := hs (fun _ => 1)
    have hh := hk v
    rw [hv] at hh
    exact one_ne_zero hh
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  replace hv := LinearMap.mem_ker.mp hv
  change M *ᵥ v = 0 at hv
  refine ⟨v,hn,?_,?_⟩
  · intro i hi
    simpa [mulVec, dotProduct, M, hi] using congrFun hv i
  · intro i hi
    simpa [mulVec, dotProduct, M, hi, not_lt.mpr hi.le] using congrFun hv i

private theorem eval_form (U : Rotation d) (e : Fin d → ℝ) (v : Fin d → ℂ) :
    (star v ⬝ᵥ (synth U e *ᵥ v)).re =
      ∑ i, e i * Complex.normSq (((U : CMatrix d)ᴴ *ᵥ v) i) := by
  let w := (U : CMatrix d)ᴴ *ᵥ v
  have he : star w = star v ᵥ* (U : CMatrix d) := by
    unfold w
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [synth, star_eq_conjTranspose, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← he]
  change (star w ⬝ᵥ (diagR e *ᵥ w)).re = ∑ i, e i * Complex.normSq (w i)
  rw [dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diagR, mulVec_diagonal, Pi.star_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private theorem mass_form (U : Rotation d) (v : Fin d → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, Complex.normSq (((U : CMatrix d)ᴴ *ᵥ v) i) := by
  have hi : synth U (fun _ => 1) = 1 := by
    unfold synth diagR
    simp only [Complex.ofReal_one, diagonal_one, Matrix.mul_one]
    exact U.property.2
  have h := eval_form U (fun _ => 1) v
  simpa only [hi, one_mulVec, one_mul] using h

theorem eigen_mono {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : (B-A).PosSemidef) (k : Fin d) : ha.eigenvalues k ≤ hb.eigenvalues k := by
  let U : Rotation d := ha.eigenvectorUnitary
  let V : Rotation d := hb.eigenvectorUnitary
  let idx : Fin d → Fin (Fintype.card (Fin d)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  obtain ⟨v,hv,hU,hV⟩ := common_vector (U : CMatrix d)ᴴ (V : CMatrix d)ᴴ idx k
  have hpos : 0 < (star v ⬝ᵥ v).re :=
    (Complex.pos_iff.mp (Matrix.dotProduct_star_self_pos_iff.mpr hv)).1
  have hA : A = synth U ha.eigenvalues := by
    have he := ha.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at he
    exact he
  have hB : B = synth V hb.eigenvalues := by
    have he := hb.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at he
    exact he
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ (star v ⬝ᵥ (A *ᵥ v)).re := by
      conv_rhs => rw [hA, eval_form]
      rw [mass_form U, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rcases le_or_gt (idx i) (idx k) with hi|hi
      · exact mul_le_mul_of_nonneg_right (ha.eigenvalues₀_antitone hi) (Complex.normSq_nonneg _)
      · simp only [hU i hi, map_zero, mul_zero, le_refl]
    _ ≤ (star v ⬝ᵥ (B *ᵥ v)).re := by
      have hh := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1
      rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at hh
      exact sub_nonneg.mp hh
    _ ≤ _ := by
      conv_lhs => rw [hB, eval_form]
      rw [mass_form V, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rcases le_or_gt (idx k) (idx i) with hi|hi
      · exact mul_le_mul_of_nonneg_right (hb.eigenvalues₀_antitone hi) (Complex.normSq_nonneg _)
      · simp only [hV i hi, map_zero, mul_zero, le_refl]

def localPencil (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) (s : ℝ) :=
  s • firstMatrix x + secondMatrix U p x V

theorem local_hermitian (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) (s : ℝ) :
    (localPencil U p x V s).IsHermitian := by
  have hr (y : Fin d → ℝ) : (diagR y).IsHermitian := by simp [IsHermitian, diagR]
  have ha : (firstMatrix x).IsHermitian := hr _
  exact (ha.smul (show IsSelfAdjoint s from rfl)).add (second_hermitian U p x V)

def orderedPencil (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) (s : ℝ) :=
  (local_hermitian U p x V s).eigenvalues

theorem pencil_order (U : Rotation d) (p : ℝ) (x V W : Fin d → ℝ) (hv : V ≤ W)
    (s : ℝ) (i : Fin d) : orderedPencil U p x V s i ≤ orderedPencil U p x W s i := by
  apply eigen_mono
  have hd : (diagR W - diagR V).PosSemidef := by
    unfold diagR
    rw [diagonal_sub]
    apply posSemidef_diagonal_iff.mpr
    intro j
    rw [← Complex.ofReal_sub]
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hv j),rfl⟩
  have hs := (hd.mul_mul_conjTranspose_same (U : CMatrix d)).mul_mul_conjTranspose_same
    (diagR (roots p x))
  have he : (diagR (roots p x))ᴴ = diagR (roots p x) := by simp [diagR]
  rw [he] at hs
  unfold localPencil secondMatrix synth
  rw [add_sub_add_left_eq_sub]
  simpa only [Matrix.mul_sub, Matrix.sub_mul, star_eq_conjTranspose] using hs

theorem slope_order (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) (i : Fin d) :
    Monotone (fun s => orderedPencil U p x V s i) := by
  intro s t h
  apply eigen_mono
  unfold localPencil
  rw [add_sub_add_right_eq_sub, ← sub_smul]
  have ha : (firstMatrix x).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro j
    exact Complex.nonneg_iff.mpr ⟨(Real.exp_pos _).le,rfl⟩
  exact ha.smul (sub_nonneg.mpr h)

end
end RefinedBMVShift
end AssembledPencilOrder

-- AffineSpectrum.lean
section AssembledAffineSpectrum

open Matrix
open scoped Matrix.Norms.Operator ComplexOrder
open OMA.Physics.refined_bmv_general_lower_bound

/-! The hypotheses on the unordered roots that follow just from an
affine matrix pencil. E is the inverse of the signed diagonal at a cut. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
variable {d : ℕ} {r : ℂ → Fin d → ℂ} {E B D : CMatrix d} {l R : ℝ}

def quotientMatrix (E B : CMatrix d) (z : ℂ) := z • E - E*B
def quotientRoots (E B : CMatrix d) (r : ℂ → Fin d → ℂ) :=
  ∀ z, entries (r z) = (quotientMatrix E B z).charpoly.roots

theorem quotientRoots.vieta (hr : quotientRoots E B r) : VietaFamily r := by
  let M : Matrix (Fin d) (Fin d) ℂ[X] := Matrix.of fun i j =>
    X * C (E i j) - C ((E*B) i j)
  have he (z : ℂ) : M.map (evalRingHom z) = quotientMatrix E B z := by
    ext i j
    simp [M, quotientMatrix]
    exact mul_comm _ _
  intro i
  let n := d-(i.val+1)
  refine ⟨C ((-1:ℂ)^(i.val+1)) * (M.charpoly.coeff n), fun z => ?_⟩
  have hn : (quotientMatrix E B z).charpoly.natDegree = d := by
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hc := Polynomial.coeff_eq_esymm_roots_of_splits
    (IsAlgClosed.splits (quotientMatrix E B z).charpoly) (k := n) (by rw [hn]; unfold n; omega)
  rw [hn, show d - n = i.val+1 by unfold n; omega,
    (Matrix.charpoly_monic _).leadingCoeff, one_mul, ← hr z] at hc
  have ht : eval z (M.charpoly.coeff n) = (quotientMatrix E B z).charpoly.coeff n := by
    rw [← he, Matrix.charpoly_map, coeff_map]
    rfl
  rw [eval_mul, eval_C, ht, hc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  rfl

theorem quotientRoots.root (hr : quotientRoots E B r) (z : ℂ) (i : Fin d) :
    (quotientMatrix E B z).charpoly.IsRoot (r z i) := by
  apply isRoot_of_mem_roots
  rw [← hr z]
  exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i,rfl⟩

theorem quotientRoots.bounded (hr : quotientRoots E B r) : tupleBound r := by
  intro z
  have hc : Continuous (fun w => ‖quotientMatrix E B w‖) := by unfold quotientMatrix; fun_prop
  refine ⟨‖quotientMatrix E B z‖+1,?_⟩
  filter_upwards [(hc.tendsto z).eventually (gt_mem_nhds (lt_add_one _))] with w hw
  intro i
  let : Nonempty (Fin d) := ⟨i⟩
  exact (spectrum.norm_le_norm_of_mem (Matrix.mem_spectrum_of_isRoot_charpoly
    (hr.root w i))).trans hw.le

end
end RefinedBMVShift
end AssembledAffineSpectrum

-- WeightedSheet.lean
section AssembledWeightedSheet

/-! The selected spectral sum, multiplied by a polynomial and with a
polynomial subtracted, is a locally isolated algebraic branch. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
variable {d : ℕ} {r : ℂ → Fin d → ℂ}

variable {G H : ℂ[X]} {z : ℂ}

def weighted (r : ℂ → Fin d → ℂ) (G H : ℂ[X]) (z : ℂ) :=
  G.eval z * upperSum (r z) - H.eval z

theorem near_top (hr : VietaFamily r) (hb : tupleBound r)
    (hn : ∀ i, (r z i).im ≠ 0) (hg : G.eval z ≠ 0) (H : ℂ[X]) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z,weighted r G H z),
      ∀ S : Finset (Fin d), p.2 + H.eval p.1 = G.eval p.1 * ∑ i ∈ S, r p.1 i →
        S = upperSet (r p.1) := by
  apply tuple_lift hr hb continuous_fst (P := fun p : ℂ × ℂ => fun v =>
    ∀ S : Finset (Fin d), p.2 + H.eval p.1 = G.eval p.1 * ∑ i ∈ S, v i → S = upperSet v)
  intro v hv
  have hh : ∀ i, (v i).im ≠ 0 := entries_property hv (P := fun a => a.im ≠ 0) hn
  apply eventually_all.mpr
  intro S
  let b := ((z,weighted r G H z),v)
  by_cases hs : S = upperSet v
  · have he := (continuous_snd.tendsto b).eventually (stable_set hh)
    filter_upwards [he] with p hp _
    exact hs.trans hp.symm
  · let f := fun p : (ℂ × ℂ) × (Fin d → ℂ) =>
      p.1.2 + H.eval p.1.1 - G.eval p.1.1 * ∑ i ∈ S, p.2 i
    have hc : Continuous f := by unfold f; fun_prop
    have h0 : f b ≠ 0 := by
      intro e
      apply hs
      apply upper_unique hh
      rw [sum_of_entries hv]
      dsimp only [b, f, weighted] at e
      rw [sub_add_cancel, sub_eq_zero] at e
      exact mul_left_cancel₀ hg e
    filter_upwards [(hc.tendsto b).eventually (isOpen_ne.mem_nhds h0)] with p hp he
    exact (hp (sub_eq_zero.mpr he)).elim

theorem weighted_sheet (hr : VietaFamily r) (hb : tupleBound r)
    (hn : ∀ i, (r z i).im ≠ 0) (hg : G.eval z ≠ 0) (H : ℂ[X]) :
    localSheet (weighted r G H) z := by
  obtain ⟨P,hP⟩ := eliminate_sums hr G H
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (near_top hr hb hn hg H)
  refine ⟨fun y => P.map (evalRingHom y), P.natDegree, ε, hε,
    fun _ => natDegree_map_le, fun w => (specAt_cont P).comp
      (continuous_const.prodMk continuous_id), ?_, ?_⟩
  · change specAt z _ P = 0
    rw [hP]
    exact Finset.prod_eq_zero (Finset.mem_univ (upperSet (r z))) (by
      rw [weighted, sub_add_cancel, upper_eq, sub_self])
  · intro w y hw hy he
    change specAt w y P = 0 at he
    rw [hP, Finset.prod_eq_zero_iff] at he
    obtain ⟨S,_,hs⟩ := he
    have hk := h (y := (w,y)) (by rw [Prod.dist_eq, max_lt_iff]; exact
      ⟨by simpa only [dist_eq_norm] using hw, by simpa only [dist_eq_norm] using hy⟩) S
      (sub_eq_zero.mp hs)
    change S = upperSet (r w) at hk
    rw [hk, ← upper_eq, sub_eq_zero] at hs
    exact sub_eq_iff_eq_add.mpr hs.symm

end
end RefinedBMVShift
end AssembledWeightedSheet

-- WeightedBoundary.lean
section AssembledWeightedBoundary

/-! Real roots may cross at the boundary. Only the imaginary part needs
to persist there, and the multiplier is real along that boundary. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
variable {d : ℕ} {r : ℂ → Fin d → ℂ}

variable {G H : ℂ[X]}

private theorem one_im {z : ℂ} {v : Fin d → ℂ} (i : Fin d)
    (hg : (v i).im = 0 → (G.eval z).im = 0) :
    ContinuousAt (fun p : ℂ × (Fin d → ℂ) =>
      (G.eval p.1 * upperPart (p.2 i)).im) (z,v) := by
  let a := fun p : ℂ × (Fin d → ℂ) => (p.2 i).im
  let b := fun p : ℂ × (Fin d → ℂ) => (G.eval p.1 * p.2 i).im
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := by unfold b; fun_prop
  have e : (fun p : ℂ × (Fin d → ℂ) => (G.eval p.1 * upperPart (p.2 i)).im) =
      fun p => if 0 < a p then b p else 0 := by
    funext p
    by_cases e : 0 < (p.2 i).im <;> simp [upperPart,a,b,e]
  rw [e]
  rcases lt_trichotomy (a (z,v)) 0 with h|h|h
  · apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [(ca.tendsto (z,v)).eventually (gt_mem_nhds h)] with p hp
    exact (if_neg (not_lt.mpr (le_of_lt hp))).symm
  · have he : b (z,v) = 0 := by
      change (v i).im = 0 at h
      simp [b,Complex.mul_im,h,hg h]
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (cb.continuousAt (x := (z,v))) ε hε
    refine ⟨δ,hδ,fun p hp => ?_⟩
    have hh := hd hp
    rw [he] at hh
    rw [if_neg (not_lt.mpr h.le)]
    split
    · exact hh
    · simpa using hε
  · apply cb.continuousAt.congr
    filter_upwards [(ca.tendsto (z,v)).eventually (lt_mem_nhds h)] with p hp
    exact (if_pos hp).symm

theorem weighted_cont (hr : VietaFamily r) (hb : tupleBound r)
    (hn : ∀ z : ℂ, 0 < z.im → ∀ i, (r z i).im ≠ 0)
    (hg : ∀ z : ℂ, z.im = 0 → (G.eval z).im = 0) (H : ℂ[X]) :
    ContinuousOn (fun z => (weighted r G H z).im) closedUpper := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε he
  apply tuple_lift hr hb continuous_id (P := fun w v =>
    dist (G.eval w * upperSum v - H.eval w).im (weighted r G H z).im < ε)
  intro v hv
  have hi (i : Fin d) : (v i).im = 0 → (G.eval z).im = 0 := by
    intro h
    apply hg
    exact le_antisymm (le_of_not_gt fun e =>
      entries_property hv (P := fun a => a.im ≠ 0) (hn z e) i h) hz
  have hc : ContinuousAt (fun p : ℂ × (Fin d → ℂ) =>
      (G.eval p.1 * upperSum p.2 - H.eval p.1).im) (z,v) := by
    simp only [Complex.sub_im, upperSum, Finset.mul_sum, Complex.im_sum]
    apply ContinuousAt.sub
    · exact tendsto_finsetSum _ (fun i _ => one_im i (hi i))
    · exact (Complex.continuous_im.comp (H.continuous.comp continuous_fst)).continuousAt
  have hu := Metric.tendsto_nhds.mp hc ε he
  simpa only [sum_of_entries hv, weighted, id_eq] using hu

theorem weighted_real {z : ℂ} (hg : (G.eval z).im = 0) (hh : (H.eval z).im = 0)
    (h : 0 ≤ (G.eval z).re ∨ ∀ i, (r z i).im = 0) : 0 ≤ (weighted r G H z).im := by
  simp only [weighted, Complex.sub_im, hh, sub_zero, Complex.mul_im, hg, zero_mul, add_zero,
    upperSum, Complex.im_sum]
  rcases h with h|h
  · apply mul_nonneg h (Finset.sum_nonneg fun i _ => ?_)
    unfold upperPart
    split
    · exact le_of_lt (by assumption)
    · exact le_rfl
  · simp [upperPart,h]

end
end RefinedBMVShift
end AssembledWeightedBoundary

-- SpectralTail.lean
section AssembledSpectralTail

/-! Extract a sign from the coefficient of -1/z at infinity. The proof
uses the algebraic minimum principle and just the positive imaginary ray. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
variable {d : ℕ} {r : ℂ → Fin d → ℂ}

def upperTail (f : ℂ → ℂ) (q : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : ℂ, 0 < z.im → R < ‖z‖ → ‖z*f z + (q:ℂ)‖ < ε

theorem upperTail.linear {f g : ℂ → ℂ} {a b : ℝ} (hf : upperTail f a) (hg : upperTail g b)
    (u v : ℝ) : upperTail (fun z => (u:ℂ)*f z + (v:ℂ)*g z) (u*a+v*b) := by
  intro ε he
  let δ := ε / (|u|+|v|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨R,hR⟩ := hf δ hδ
  obtain ⟨S,hS⟩ := hg δ hδ
  refine ⟨max R S,fun z hz hw => ?_⟩
  have h := hR z hz (lt_of_le_of_lt (le_max_left _ _) hw)
  have k := hS z hz (lt_of_le_of_lt (le_max_right _ _) hw)
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
    show z*((u:ℂ)*f z+v*g z)+(u*a+v*b:ℂ) = u*(z*f z+a)+v*(z*g z+b) by ring]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  simp only [norm_mul (u:ℂ), norm_mul (v:ℂ), Complex.norm_real, Real.norm_eq_abs]
  have e : (|u|+|v|+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h.le (abs_nonneg u),
    mul_le_mul_of_nonneg_left k.le (abs_nonneg v)]

theorem upperTail.vanish {f : ℂ → ℂ} {q : ℝ} (hf : upperTail f q)
    (hb : ∀ z : ℂ, z.im = 0 → 0 ≤ (f z).im)
    (b : ℝ) (hn : b < 0) :
    ∃ R : ℝ, ∀ z ∈ closedUpper, R < ‖z‖ → b < (f z).im := by
  obtain ⟨R,hR⟩ := hf 1 one_pos
  refine ⟨max R ((1+|q|)/(-b)), fun z hz hw => ?_⟩
  rcases (show 0 ≤ z.im from hz).eq_or_lt with h|h
  · exact hn.trans_le (hb z h.symm)
  rw [max_lt_iff, div_lt_iff₀ (neg_pos.mpr hn)] at hw
  have hi : ‖z‖*‖f z‖ < 1+|q| := by
    rw [← norm_mul]
    have h1 := norm_sub_le (z*f z + q) (q:ℂ)
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [hR z h hw.1]
  have hs : ‖f z‖ < -b := lt_of_mul_lt_mul_left (hi.trans hw.2) (norm_nonneg _)
  linarith [Complex.abs_im_le_norm (f z), neg_le_abs (f z).im]

theorem upperTail.sign {f : ℂ → ℂ} {q : ℝ} (hf : upperTail f q)
    (hp : ∀ z ∈ closedUpper, 0 ≤ (f z).im) : 0 ≤ q := by
  by_contra! hn
  obtain ⟨R,hR⟩ := hf (-q) (neg_pos.mpr hn)
  let t := |R|+1
  have ht : 0 < t := by unfold t; positivity
  let z := (t:ℂ)*Complex.I
  have hz : 0 < z.im := by simp [z, ht]
  have h := hR z hz (by simp [z,abs_of_pos ht]; unfold t; linarith [le_abs_self R])
  have h1 := (Complex.abs_re_le_norm _).trans_lt h
  have h2 := (neg_le_abs _).trans_lt h1
  have he : (z*f z+(q:ℂ)).re = -t*(f z).im+q := by
    rw [Complex.add_re, Complex.mul_re]
    simp [z]
  rw [he] at h2
  nlinarith [mul_nonneg ht.le (hp z hz.le)]

end
end RefinedBMVShift
end AssembledSpectralTail

-- AlgebraicSigns.lean
section AssembledAlgebraicSigns

/-! Positivity of all interval Bernstein weights from an algebraic root
family with a real Laurent expansion at infinity. No measure is assumed. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
variable {d : ℕ} {r : ℂ → Fin d → ℂ}

variable {l R : ℝ} {q : ℕ → ℝ} {G : ℂ[X]}

structure SpectralFamily (r : ℂ → Fin d → ℂ) (l R : ℝ) : Prop where
  vieta : VietaFamily r
  bounded : tupleBound r
  offReal : ∀ z : ℂ, 0 < z.im → ∀ i, (r z i).im ≠ 0
  outside : ∀ z : ℂ, z.im = 0 → z.re ∉ Icc l R → ∀ i, (r z i).im = 0

def realAxis (H : ℂ[X]) := ∀ z : ℂ, z.im = 0 → (H.eval z).im = 0

def tailMoments (r : ℂ → Fin d → ℂ) (G : ℂ[X]) (q : ℕ → ℝ) :=
  ∀ k, ∃ H : ℂ[X], realAxis H ∧ upperTail (weighted r (X^k * G) H) (q k)

def stepQ (u v : ℝ) (q : ℕ → ℝ) (j : ℕ) := u*q (j+1)+v*q j

theorem tailMoments.mul (h : tailMoments r G q) (u v : ℝ) (n : ℕ) :
    tailMoments r ((C (u:ℂ)*X+C (v:ℂ))^n*G) ((stepQ u v)^[n] q) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro k
    obtain ⟨A,ha,ea⟩ := ih (k+1)
    obtain ⟨B,hb,eb⟩ := ih k
    refine ⟨C (u:ℂ)*A+C (v:ℂ)*B, ?_, ?_⟩
    · intro z hz
      simp [ha z hz,hb z hz]
    · rw [Function.iterate_succ_apply', stepQ]
      convert ea.linear eb u v using 1
      funext z
      simp only [weighted, eval_mul, eval_add, eval_C, eval_X, eval_pow]
      ring

theorem weighted_sign (hs : SpectralFamily r l R) (h : tailMoments r G q)
    (hg : realAxis G) (hn : ∀ z : ℂ, 0 < z.im → G.eval z ≠ 0)
    (hp : ∀ z : ℂ, z.im = 0 → z.re ∈ Icc l R → 0 ≤ (G.eval z).re) : 0 ≤ q 0 := by
  obtain ⟨H,hH,hq⟩ := h 0
  rw [pow_zero, one_mul] at hq
  have h0 (z : ℂ) (hz : z.im = 0) : 0 ≤ (weighted r G H z).im := by
    apply weighted_real (hg z hz) (hH z hz)
    by_cases he : z.re ∈ Icc l R
    · exact Or.inl (hp z hz he)
    · exact Or.inr (hs.outside z hz he)
  exact hq.sign (algebraic_minimum (fun z hz =>
    weighted_sheet hs.vieta hs.bounded (hs.offReal z hz) (hn z hz) H)
    (weighted_cont hs.vieta hs.bounded hs.offReal hg H) h0 (hq.vanish h0))

def signQ (l R : ℝ) (q : ℕ → ℝ) (γ δ : ℕ) :=
  (stepQ 1 (-l))^[γ] ((stepQ (-1) R)^[δ] q) 0

theorem spectral_sign (hs : SpectralFamily r l R) (h : tailMoments r 1 q) (γ δ : ℕ) :
    0 ≤ signQ l R q γ δ := by
  have he := (h.mul (-1) R δ).mul 1 (-l) γ
  have hh : (C (((1:ℝ):ℂ))*X+C ((-l:ℝ):ℂ))^γ *
      ((C (((-1:ℝ):ℂ))*X+C (R:ℂ))^δ * 1) = (X-C (l:ℂ))^γ*(C (R:ℂ)-X)^δ := by
    simp [sub_eq_add_neg, add_comm]
  rw [hh] at he
  apply weighted_sign hs he
  · intro z hz
    have e : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hz]
    rw [e]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, ← Complex.ofReal_sub,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
  · intro z hz
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    have he (x : ℝ) : z ≠ (x:ℂ) := by intro e; rw [e, Complex.ofReal_im] at hz; exact lt_irrefl _ hz
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (he l)))
      (pow_ne_zero _ (sub_ne_zero.mpr (he R).symm))
  · intro z hz hx
    have e : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hz]
    rw [e]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, ← Complex.ofReal_sub,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.1) _) (pow_nonneg (sub_nonneg.mpr hx.2) _)

end
end RefinedBMVShift
end AssembledAlgebraicSigns

-- RayleighPencil.lean
section AssembledRayleighPencil

/-! The Rayleigh quotient gives separation in the open half-plane and
real spectrum on both exterior real rays, with no simplicity hypothesis. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
open OMA.Physics.refined_bmv_general_lower_bound Matrix
open scoped ComplexOrder
variable {d : ℕ} {r : ℂ → Fin d → ℂ} {E B D : CMatrix d} {l R : ℝ}

theorem quotientRoots.equation (hr : quotientRoots E B r) (hi : D * E = 1)
    (z : ℂ) (i : Fin d) :
    ∃ x : Fin d → ℂ, x ≠ 0 ∧ z*(star x ⬝ᵥ x) - (star x ⬝ᵥ B *ᵥ x) =
      r z i * (star x ⬝ᵥ D *ᵥ x) := by
  have h := (hr.root z i).eq_zero
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at h
  obtain ⟨x,hx,he⟩ := h
  refine ⟨x,hx,?_⟩
  have he' : Matrix.scalar (Fin d) (r z i) = r z i • (1 : CMatrix d) := by
    ext k j
    by_cases e : k = j <;> simp [e, Matrix.scalar_apply]
  rw [he', sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at he
  have hx' := congrArg (fun v => D *ᵥ v) he.symm
  rw [mulVec_smul, mulVec_mulVec, quotientMatrix, Matrix.mul_sub, Matrix.mul_smul,
    ← Matrix.mul_assoc D, hi, Matrix.one_mul, sub_mulVec, smul_mulVec, one_mulVec] at hx'
  have ht := congrArg (fun v => star x ⬝ᵥ v) hx'
  simpa only [dotProduct_sub, dotProduct_smul, smul_eq_mul] using ht

theorem quotientRoots.family (hr : quotientRoots E B r) (hi : D * E = 1)
    (hd : D.IsHermitian) (hb : B.IsHermitian)
    (hl : (B - l • (1 : CMatrix d)).PosSemidef)
    (hu : (R • (1 : CMatrix d) - B).PosSemidef) :
    SpectralFamily r l R := by
  have he (z : ℂ) (i : Fin d) : ∃ (a b c : ℝ), 0 < a ∧ l*a ≤ b ∧ b ≤ R*a ∧
      z.im * a = (r z i).im*c ∧ z.re * a - b = (r z i).re*c := by
    obtain ⟨x,hx,h⟩ := hr.equation hi z i
    obtain ⟨hp,h0⟩ := Complex.pos_iff.mp (Matrix.dotProduct_star_self_pos_iff.mpr hx)
    have hB : (star x ⬝ᵥ B *ᵥ x).im = 0 := hb.im_star_dotProduct_mulVec_self x
    have hD : (star x ⬝ᵥ D *ᵥ x).im = 0 := hd.im_star_dotProduct_mulVec_self x
    refine ⟨(star x ⬝ᵥ x).re,(star x ⬝ᵥ B *ᵥ x).re,(star x ⬝ᵥ D *ᵥ x).re,hp,?_,?_,?_,?_⟩
    · have h1 := (Complex.nonneg_iff.mp (hl.dotProduct_mulVec_nonneg x)).1
      simpa only [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
        Complex.sub_re,Complex.smul_re,smul_eq_mul,sub_nonneg] using h1
    · have h1 := (Complex.nonneg_iff.mp (hu.dotProduct_mulVec_nonneg x)).1
      simpa only [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
        Complex.sub_re,Complex.smul_re,smul_eq_mul,sub_nonneg] using h1
    · simpa [Complex.mul_im, ← h0, hB, hD] using congrArg Complex.im h
    · simpa [Complex.mul_re, ← h0, hD] using congrArg Complex.re h
  refine ⟨hr.vieta,hr.bounded,?_,?_⟩
  · intro z hz i hi'
    obtain ⟨a,b,c,ha,_,_,him,_⟩ := he z i
    rw [hi',zero_mul] at him
    exact (mul_pos hz ha).ne him.symm
  · intro z hz hx i
    obtain ⟨a,b,c,ha,hl',hu',him,hre⟩ := he z i
    by_contra hn
    rw [hz,zero_mul] at him
    rw [((mul_eq_zero.mp him.symm).resolve_left hn),mul_zero] at hre
    apply hx
    exact ⟨le_of_mul_le_mul_right (by linarith only [hl',hre]) ha,
      le_of_mul_le_mul_right (by linarith only [hu',hre]) ha⟩

end
end RefinedBMVShift
end AssembledRayleighPencil

-- BetaNormalization.lean
section AssembledBetaNormalization

/-! Cancellation for the lower hinge. The binomial moment coefficient
and the beta integral have reciprocal gamma factors. -/
namespace RefinedBMVShift
open Real ProbabilityTheory MeasureTheory Set
noncomputable section

def binMoment (r : ℝ) (q : ℕ) : ℝ :=
  Gamma ((1+r)*q+1) / (Gamma (r*q+1)*Gamma ((q:ℝ)+1))

theorem bin_cancel {r : ℝ} (hr : 0 < r) {q : ℕ} (hq : 0 < q) :
    r/(1+r) * binMoment r q * beta (r*q) q = 1/(q:ℝ) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have hx := mul_pos hr hp
  have hy : 0 < (1+r)*q := by positivity
  have h₁ := (Gamma_pos_of_pos hp).ne'
  have h₂ := (Gamma_pos_of_pos hx).ne'
  have h₃ := (Gamma_pos_of_pos hy).ne'
  rw [binMoment, beta, show r*(q:ℝ)+q = (1+r)*q by ring,
    Gamma_add_one hy.ne', Gamma_add_one hx.ne', Gamma_add_one hp.ne']
  field_simp

theorem beta_real_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ioo (0:ℝ) 1, t^(a-1) * (1-t)^(b-1)) = beta a b := by
  rw [beta_eq_betaIntegralReal a b ha hb, Complex.betaIntegral,
    intervalIntegral.integral_of_le (by norm_num), ← integral_Ioc_eq_integral_Ioo,
    ← RCLike.re_to_complex, ← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    norm_cast
    rw [← Complex.ofReal_cpow, ← Complex.ofReal_cpow, RCLike.re_to_complex,
        Complex.re_mul_ofReal, Complex.ofReal_re]
    all_goals linarith [ht.1,ht.2]
  · convert! Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by simp), IntegrableOn]

def bump (r t : ℝ) := t^r * (1-t)

theorem beta_bump {r : ℝ} (hr : 0 < r) (j : ℕ) :
    (∫ t in Ioo (0:ℝ) 1, t^(r-1) * bump r t ^ j) =
      beta (r*((j+1:ℕ):ℝ)) ((j+1:ℕ):ℝ) := by
  rw [← beta_real_integral (by positivity) (by positivity)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht' : 0 < t := ht.1
  simp only [bump]
  rw [mul_pow, ← mul_assoc, ← Real.rpow_mul_natCast ht'.le,
    ← Real.rpow_add ht', Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast,
    show r-1 + r*(j:ℝ) = r*(j+1)-1 by ring]

theorem bump_cancel {r : ℝ} (hr : 0 < r) (j : ℕ) :
    r/(1+r)*binMoment r (j+1)*(∫ t in Ioo (0:ℝ) 1, t^(r-1)*bump r t ^ j) =
      1/((j+1:ℕ):ℝ) := by
  rw [beta_bump hr]
  exact bin_cancel hr (Nat.succ_pos _)

end
end RefinedBMVShift
end AssembledBetaNormalization

-- CutBeta.lean
section AssembledCutBeta

/-! Integrate one coefficient of a pole at the right endpoint of a cut.
Only orders 1 through k+1 occur in the ordinary density. -/
namespace RefinedBMVShift
open MeasureTheory Set Real ProbabilityTheory
noncomputable section

theorem cut_beta {a : ℝ} (ha : 0 < a) (j k : ℕ) :
    (∫ t in (0:ℝ)..a, t^j*(a-t)^k) =
      a^(j+k+1)*j.factorial*k.factorial / ((j+k+1).factorial : ℝ) := by
  have hb := beta_real_integral (a := (j:ℝ)+1) (b := (k:ℝ)+1) (by positivity) (by positivity)
  rw [add_sub_cancel_right, add_sub_cancel_right, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, beta, Gamma_nat_eq_factorial,
      Gamma_nat_eq_factorial,
      show (j:ℝ)+1+((k:ℝ)+1) = ((j+k+1 : ℕ):ℝ)+1 by push_cast; ring,
      Gamma_nat_eq_factorial] at hb
  simp only [Real.rpow_natCast] at hb
  have he := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun t => t^j*(a-t)^k) ha.ne'
  have ht : (fun t : ℝ => (a*t)^j*(a-a*t)^k) =
      (fun t => a^(j+k)*(t^j*(1-t)^k)) := by
    funext t
    rw [show a-a*t = a*(1-t) by ring, mul_pow, mul_pow, pow_add]
    ring
  rw [ht, intervalIntegral.integral_const_mul, hb, mul_zero, mul_one, smul_eq_mul] at he
  have he := congrArg (a * ·) he
  change a * _ = a * (a⁻¹ * _) at he
  rw [mul_inv_cancel_left₀ ha.ne'] at he
  rw [← he]
  ring

theorem cut_pole {a : ℝ} (ha : 0 < a) (j k r : ℕ) (hr : r ≤ k) :
    (j+k+1).choose (k+1) * ((k:ℝ)+1) *
      ((k.choose r:ℝ) * ∫ t in (0:ℝ)..a, t^j * (a-t)^(k-r)) =
      ((j+k+1).choose r:ℝ)*a^(j+k+1-r) := by
  rw [cut_beta ha, Nat.cast_choose ℝ (by omega : k+1 ≤ j+k+1), Nat.cast_choose ℝ hr,
    Nat.cast_choose ℝ (by omega : r ≤ j+k+1), show j+k+1-(k+1) = j by omega,
    show j+(k-r)+1 = j+k+1-r by omega, Nat.factorial_succ k]
  push_cast
  field_simp

end
end RefinedBMVShift
end AssembledCutBeta

-- MomentFunctional.lean
section AssembledMomentFunctional

/-! Independently of positivity, prescribe arbitrary mixed monomial
moments on the plane. Only polynomial evaluations are used below. -/
namespace RefinedBMVShift
noncomputable section
open MvPolynomial

theorem functional_exists (M : ℕ → ℕ → ℝ) :
    ∃ T : Functional, ∀ j k, T (mon j k) = M j k := by
  let val := fun (z : ℝ × ℝ) (i : Bool) => if i then z.2 else z.1
  let E : MvPolynomial Bool ℝ →ₗ[ℝ] Tests :=
    { toFun := fun p z => eval (val z) p
      map_add' := fun p q => by funext z; simp
      map_smul' := fun c p => by funext z; simp [Algebra.smul_def] }
  have hi : Function.Injective E := by
    intro p q h
    apply MvPolynomial.funext
    intro v
    have he : val (v false,v true) = v := by funext i; cases i <;> rfl
    have hh := congrFun h (v false,v true)
    change eval (val _) _ = eval (val _) _ at hh
    rwa [he] at hh
  obtain ⟨R,hR⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B := basisMonomials Bool ℝ
  let m := fun e : Bool →₀ ℕ => M (e false) (e true)
  refine ⟨(B.constr ℝ m).comp R,fun j k => ?_⟩
  let e := Finsupp.single false j + Finsupp.single true k
  have he : E (B e) = mon j k := by
    have hp : B e = X false ^ j * X true ^ k := by
      rw [show B e = monomial e 1 from rfl]
      unfold e
      rw [monomial_add_single, X_pow_eq_monomial, X_pow_eq_monomial]
    rw [hp]
    funext z
    change eval (val z) _ = z.1^j*z.2^k
    rw [map_mul, map_pow, map_pow, eval_X, eval_X]
    rfl
  have hr : R (E (B e)) = B e := LinearMap.congr_fun hR _
  rw [← he, LinearMap.comp_apply, hr, Module.Basis.constr_basis]
  simp [m,e]

def momentFunctional (M : ℕ → ℕ → ℝ) := (functional_exists M).choose

theorem momentFunctional_mon (M : ℕ → ℕ → ℝ) (j k : ℕ) :
    momentFunctional M (mon j k) = M j k := (functional_exists M).choose_spec j k

end
end RefinedBMVShift
end AssembledMomentFunctional

-- WordMoments.lean
section AssembledWordMoments

/-! A signed word functional with no positivity requirement. Its line
powers come from the defining finite expansion of noncommuting words. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset
noncomputable section
variable {d : ℕ}

def wordDual (A B : CMatrix d) := momentFunctional (fun i j => averageTrace i j A B)

theorem wordDual_mon (A B : CMatrix d) (i j : ℕ) :
    wordDual A B (mon i j) = averageTrace i j A B := momentFunctional_mon _ _ _

theorem wordDual_projects (A B : CMatrix d) : projects (wordDual A B) A B := by
  intro s n
  have he : (fun z : ℝ × ℝ => (s*z.1+z.2)^n) =
      ∑ j ∈ range (n+1), (s^j*(n.choose j:ℝ)) • mon j (n-j) := by
    funext z
    simp only [add_pow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mon, mul_pow]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he, map_sum, trace_expansion]
  apply sum_congr rfl
  intro j hj
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  have hc : (n.choose j:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  rw [map_smul, smul_eq_mul, wordDual_mon]
  have he' : averageTrace j (n-j) A B = coeffTrace A B n j / (n.choose j:ℝ) := by
    unfold averageTrace
    rw [Nat.add_sub_of_le h]
    rfl
  rw [he']
  field_simp

theorem wordDual_power (A B : CMatrix d) : powerLines (wordDual A B) A B := by
  intro s t n
  by_cases ht : t = 0
  · subst t
    have h := wordDual_projects B A 0 n
    simp only [zero_mul, zero_smul, zero_add] at h
    have hw : (fun z : ℝ × ℝ => z.2^n) = mon 0 n := by funext z; simp [mon]
    rw [hw, wordDual_mon, exchange] at h
    have he : (fun z : ℝ × ℝ => (s*z.1+(0:ℝ)*z.2)^n) = s^n • mon n 0 := by
      funext z; simp [mon,mul_pow]
    rw [he, map_smul, wordDual_mon, h, zero_smul, add_zero, smul_pow, trace_smul, Complex.smul_re]
  have he : (fun z : ℝ × ℝ => (s*z.1+t*z.2)^n) = t^n • (fun z => (s/t*z.1+z.2)^n) := by
    funext z
    rw [Pi.smul_apply, smul_eq_mul, ← mul_pow, mul_add, ← mul_assoc, mul_div_cancel₀ _ ht]
  have hm : s • A + t • B = t • ((s/t) • A + B) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ ht]
  rw [he, map_smul, wordDual_projects A B, hm, smul_pow, trace_smul, Complex.smul_re]

def wordLoss (a : Fin d → ℝ) (B : CMatrix d) (j k : ℕ) :=
  averageTrace j k (diagR a) B - ∑ i, a i^j*(B i i).re^k

def mixedMoment (a : Fin d → ℝ) (B : CMatrix d) (j k : ℕ) :=
  wordLoss a B j (k+2) / (((k:ℝ)+1)*((k:ℝ)+2))

theorem loss_zero (a : Fin d → ℝ) (B : CMatrix d) (n : ℕ) : wordLoss a B n 0 = 0 := by
  have he := zero_moments (wordDual_power (diagR a) B) n
  rw [wordLoss, ← wordDual_mon]
  unfold mon
  simp [he]

theorem loss_one (a : Fin d → ℝ) (B : CMatrix d) (n : ℕ) : wordLoss a B n 1 = 0 := by
  have he := first_projection (wordDual_power (diagR a) B) 0 n
  simp only [zero_mul, add_zero, zero_smul] at he
  rw [wordLoss, ← wordDual_mon]
  unfold mon
  simp only [pow_one, he]
  simp only [diagR, diagonal_pow, Matrix.trace, Complex.re_sum,
    diag_apply, diagonal_mul, Pi.pow_apply, ← Complex.ofReal_pow, Complex.re_ofReal_mul, sub_self]

end
end RefinedBMVShift
end AssembledWordMoments

-- CutReconstruction.lean
section AssembledCutReconstruction

/-! Reconstruct a word moment from the principal parts of the trace
resolvent. Only the coefficient at infinity is required as input. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

def cutIntegral (a : ℝ) (c : ℕ → ℝ) (j k : ℕ) :=
  ∑ r ∈ range (k+1), c r * ((k.choose r:ℝ) * ∫ t in (0:ℝ)..a, t^j * (a-t)^(k-r))

def poleSum (a : ℝ) (c : ℕ → ℝ) (j k : ℕ) :=
  ∑ r ∈ range (k+2), c r * (((j+k+1).choose r:ℝ)*a^(j+k+1-r))

theorem endpoint_term {a : ℝ} (ha : 0 < a) (c : ℕ → ℝ) (j k : ℕ) :
    ((j+k+1).choose (k+1):ℝ) * (((k:ℝ)+1)*cutIntegral a c j k + a^j*c (k+1)) =
    poleSum a c j k := by
  rw [poleSum, sum_range_succ, show j+k+1-(k+1) = j by omega, mul_add, cutIntegral,
    ← mul_assoc, Finset.mul_sum]
  congr 1
  · refine sum_congr rfl fun r hr => ?_
    rw [mul_left_comm, cut_pole ha j k r (Nat.le_of_lt_succ (mem_range.mp hr))]
  · ring

/-- A repeated pole can be split over the corresponding indices. Its
highest coefficient produces precisely the block correction. -/
theorem reconstruct_cut {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (B : CMatrix d)
    (c : Fin d → ℕ → ℝ) (j k : ℕ)
    (h : (∑ i, poleSum (a i) (c i) j k) =
      ((j+k+1).choose (k+1):ℝ)*averageTrace j (k+2) (diagR a) B) :
    mixedMoment a B j k =
      (∑ i, cutIntegral (a i) (c i) j k)/((k:ℝ)+2) +
      (∑ i, a i^j*(c i (k+1)-(B i i).re^(k+2)))/(((k:ℝ)+1)*((k:ℝ)+2)) := by
  have hp : (0:ℝ) < (j+k+1).choose (k+1) := by
    exact_mod_cast Nat.choose_pos (by omega : k+1 ≤ j+k+1)
  simp_rw [← endpoint_term (ha _) _ j k] at h
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum] at h
  have he := mul_left_cancel₀ hp.ne' h
  rw [mixedMoment, wordLoss, ← he]
  simp only [mul_sub, sum_sub_distrib]
  field_simp
  ring

end
end RefinedBMVShift
end AssembledCutReconstruction

-- MarkedPencil.lean
section AssembledMarkedPencil

/-! Package the only input to cut reconstruction as equality of a
coefficient of a marked pencil. No cyclic word counting is assumed. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

open Polynomial

theorem marked_coeff (A B : CMatrix d) (N : ℕ) (p : ℝ[X])
    (he : ∀ t : ℝ, p.eval t = ((A + t • B)^N * B).trace.re)
    (i : ℕ) (hi : i ≤ N) :
    p.coeff i = (N.choose i : ℝ) * averageTrace (N-i) (i+1) A B := by
  let a := fun k => (N.choose k : ℝ) * averageTrace (N-k) (k+1) A B
  have hp : p = ∑ k ∈ range (N+1), C (a k)*X^k := by
    apply Polynomial.funext
    intro t
    have hf : (fun z : ℝ × ℝ => (z.1+t*z.2)^N*z.2) =
        ∑ k ∈ range (N+1), ((N.choose k:ℝ)*t^k) • mon (N-k) (k+1) := by
      funext z
      rw [add_comm, add_pow, Finset.sum_mul, Finset.sum_apply]
      refine sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, mon, mul_pow]
      ring
    rw [he, ← first_projection (wordDual_power A B), hf, map_sum]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, wordDual_mon, smul_eq_mul]
    unfold a
    ring
  rw [hp, finsetSum_coeff]
  change _ = a i
  simp [Nat.lt_succ_of_le hi]

theorem marked_reconstruction {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (B : CMatrix d)
    (c : Fin d → ℕ → ℝ) (j k : ℕ) (p : ℝ[X])
    (he : ∀ t : ℝ, p.eval t = ((diagR a + t • B)^(j+k+1) * B).trace.re)
    (h : (∑ i, poleSum (a i) (c i) j k) = p.coeff (k+1)) :
    mixedMoment a B j k =
      (∑ i, cutIntegral (a i) (c i) j k)/((k:ℝ)+2) +
      (∑ i, a i^j*(c i (k+1)-(B i i).re^(k+2)))/(((k:ℝ)+1)*((k:ℝ)+2)) := by
  apply reconstruct_cut ha B
  rw [h, marked_coeff _ _ _ _ he _ (by omega), show j+k+1-(k+1) = j by omega]

end
end RefinedBMVShift
end AssembledMarkedPencil

-- BernsteinLimits.lean
section AssembledBernsteinLimits

/-! Bernstein convergence in the algebraic dual of polynomials.
No continuity hypothesis on the functional is needed. -/
namespace RefinedBMVShift
open Filter Finset
open scoped Topology
noncomputable section

def meshPt (n i : ℕ) := (i:ℝ)/n
def bern (n i : ℕ) (x : ℝ) := (n.choose i : ℝ) * x^i * (1-x)^(n-i)
abbrev UniDual := (ℝ → ℝ) →ₗ[ℝ] ℝ
def gridValue (L : UniDual) (f : ℝ → ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), f (meshPt n i) * L (bern n i)
def shiftDual (L : UniDual) : UniDual where
  toFun f := L (fun x => x * f x)
  map_add' f g := by
    rw [← map_add]
    congr 1
    ext x
    simp [mul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext x
    simp [mul_left_comm]

theorem bern_total (n : ℕ) : (∑ i ∈ range (n+1), bern n i) = fun _ => 1 := by
  funext x
  rw [Finset.sum_apply]
  trans (x+(1-x))^n
  · rw [add_pow]
    exact sum_congr rfl fun i _ => by unfold bern; ring
  · simp

theorem bern_step (n i : ℕ) :
    meshPt (n+1) (i+1) • bern (n+1) (i+1) = fun x => x * bern n i x := by
  have h : ((n:ℝ)+1)*n.choose i = ((n+1).choose (i+1):ℝ) * ((i:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n i
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, meshPt, bern, Nat.cast_succ,
    Nat.add_sub_add_right, pow_succ]
  field_simp
  linear_combination -x*x^i*(1-x)^(n-i)*h

private def weights (n k j : ℕ) :=
  ((n:ℝ)/(n+1:ℝ))^j * (1/(n+1:ℝ))^(k-j) * k.choose j

private theorem evalStep (L : UniDual) (k n : ℕ) (hn : 0 < n) :
    gridValue L (fun x => x^(k+1)) (n+1) =
      ∑ j ∈ range (k+1), weights n k j * gridValue (shiftDual L) (fun x => x^j) n := by
  unfold gridValue
  rw [sum_range_succ']
  have he : meshPt (n+1) 0 = 0 := by simp [meshPt]
  simp only [he, zero_pow (Nat.succ_ne_zero _), zero_mul, add_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := range (k+1))]
  refine sum_congr rfl (fun i _ => ?_)
  have hm : meshPt (n+1) (i+1) * L (bern (n+1) (i+1)) = shiftDual L (bern n i) := by
    change _ = L _
    rw [← smul_eq_mul, ← map_smul, bern_step]
  rw [pow_succ, mul_assoc, hm]
  have hx : meshPt (n+1) (i+1) = (n:ℝ)/(n+1:ℝ)*meshPt n i + 1/(n+1:ℝ) := by
    unfold meshPt
    push_cast
    field_simp
  rw [hx, add_pow, Finset.sum_mul]
  exact sum_congr rfl fun j _ => by unfold weights; rw [mul_pow]; ring

theorem gridPower (k : ℕ) (L : UniDual) :
    Tendsto (gridValue L (fun x => x^k)) atTop (𝓝 (L (fun x => x^k))) := by
  induction k using Nat.strong_induction_on generalizing L with
  | h k ih =>
    cases k with
    | zero =>
      have he (n : ℕ) : gridValue L (fun x => x^0) n = L (fun _ => 1) := by
        simp only [gridValue, pow_zero, one_mul, ← map_sum, bern_total]
      rw [funext he]
      simpa only [pow_zero] using (tendsto_const_nhds (x := L (fun _ => 1)) (f := (atTop : Filter ℕ)))
    | succ k =>
      have hu : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hv : Tendsto (fun n : ℕ => (n:ℝ)/(n+1:ℝ)) atTop (𝓝 1) := by
        have hh := (tendsto_const_nhds (x := (1:ℝ))).sub hu
        simp only [sub_zero] at hh
        exact hh.congr' (Eventually.of_forall fun n => by field_simp; ring)
      have hh := tendsto_finsetSum (range (k+1)) (fun j hj =>
        ((((hv.pow j).mul (hu.pow (k-j))).mul (tendsto_const_nhds (x := (k.choose j:ℝ)))).mul
          (ih j (mem_range.mp hj) (shiftDual L))))
      apply (tendsto_add_atTop_iff_nat 1).mp
      have ht : (∑ j ∈ range (k+1), (1:ℝ)^j * 0^(k-j) * k.choose j *
          shiftDual L (fun x => x^j)) = L (fun x => x^(k+1)) := by
        rw [sum_eq_single k]
        · simp only [one_pow, Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one]
          change L (fun x => x*x^k) = _
          simp_rw [pow_succ']
        · intro j hj hne
          have ht := mem_range.mp hj
          simp [zero_pow (show k-j ≠ 0 by omega)]
        · simp
      rw [ht] at hh
      exact hh.congr' ((eventually_gt_atTop (0:ℕ)).mono fun n hn => (evalStep L k n hn).symm)

end
end RefinedBMVShift
end AssembledBernsteinLimits

-- BernsteinBox.lean
section AssembledBernsteinBox

/-! Two successive univariate approximations recover mixed monomials
under an arbitrary algebraic functional. -/
namespace RefinedBMVShift
open Filter Finset
open scoped Topology
noncomputable section

def gridNode (l R : ℝ) (n i : ℕ) := (R-l)*meshPt n i+l
def gridWeight (l R : ℝ) (n i : ℕ) (x : ℝ) := bern n i ((x-l)/(R-l))

theorem gridNode_mem {l R : ℝ} (hl : l < R) (n i : ℕ) (hi : i ∈ range (n+1)) :
    gridNode l R n i ∈ Set.Icc l R := by
  have he : meshPt n i ≤ 1 := by
    by_cases h : n = 0
    · simp [h,meshPt]
    exact (div_le_one (by positivity : (0:ℝ) < n)).mpr
      (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi))
  have hn : 0 ≤ meshPt n i := by unfold meshPt; positivity
  unfold gridNode
  exact ⟨le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hl.le) hn),
    by linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hl.le)]⟩

theorem gridAffine (a b : ℝ) (k : ℕ) (L : UniDual) :
    Tendsto (gridValue L (fun x => (a*x+b)^k)) atTop (𝓝 (L (fun x => (a*x+b)^k))) := by
  let c := fun j : ℕ => a^j * b^(k-j) * k.choose j
  have he : (fun x => (a*x+b)^k) = ∑ j ∈ range (k+1), c j • (fun x : ℝ => x^j) := by
    funext x
    rw [Finset.sum_apply, add_pow]
    exact sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul, c, mul_pow]; ring
  rw [he, map_sum]
  simp only [map_smul, smul_eq_mul]
  have ht := tendsto_finsetSum (range (k+1)) (fun j _ => (gridPower j L).const_mul (c j))
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  unfold gridValue
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_apply, Finset.sum_mul]
  exact sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

theorem gridInterval {l R : ℝ} (hl : l < R) (k : ℕ) (L : UniDual) :
    Tendsto (fun n => ∑ i ∈ range (n+1), gridNode l R n i^k * L (gridWeight l R n i))
      atTop (𝓝 (L (fun x => x^k))) := by
  let U : UniDual :=
    { toFun := fun f => L (fun x => f ((x-l)/(R-l)))
      map_add' := fun _ _ => map_add L _ _
      map_smul' := fun _ _ => map_smul L _ _ }
  have he : U (fun x => ((R-l)*x+l)^k) = L (fun x => x^k) := by
    change L (fun x => ((R-l)*((x-l)/(R-l))+l)^k) = _
    simp_rw [mul_div_cancel₀ _ (sub_pos.mpr hl).ne', sub_add_cancel]
  rw [← he]
  exact gridAffine (R-l) l k U

def xyWeight (l R : ℝ) (n i m j : ℕ) : Tests :=
  fun z => gridWeight l R n i z.1 * gridWeight l R m j z.2

def tensorValue (l R : ℝ) (L : Functional) (f : Tests) (n m : ℕ) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (m+1),
    f (gridNode l R n i,gridNode l R m j) * L (xyWeight l R n i m j)

def gridConverges (l R : ℝ) (L : Functional) (f : Tests) : Prop :=
  ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 (L f)) ∧
    ∀ n, Tendsto (tensorValue l R L f n) atTop (𝓝 (g n))

theorem mon_converges {l R : ℝ} (hl : l < R) (L : Functional) (j k : ℕ) :
    gridConverges l R L (mon j k) := by
  let X : UniDual :=
    { toFun := fun f => L (fun z => f z.1 * z.2^k)
      map_add' := by
        intro f g
        rw [← map_add]
        congr 1
        ext z
        simp [add_mul]
      map_smul' := by
        intro c f
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext z
        simp [mul_assoc] }
  refine ⟨_,gridInterval hl j X,fun n => ?_⟩
  unfold tensorValue
  apply tendsto_finsetSum
  intro i _
  let Y : UniDual :=
    { toFun := fun f => L (fun z => gridWeight l R n i z.1 * f z.2)
      map_add' := by
        intro f g
        rw [← map_add]
        congr 1
        ext z
        simp [mul_add]
      map_smul' := by
        intro c f
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext z
        simp [mul_left_comm] }
  refine ((gridInterval hl k Y).const_mul (gridNode l R n i^j)).congr' ?_
  filter_upwards with m
  rw [Finset.mul_sum]
  exact sum_congr rfl fun q _ => by simp only [mon,mul_assoc]; rfl

end
end RefinedBMVShift
end AssembledBernsteinBox

-- ForwardProjection.lean
section AssembledForwardProjection

/-! Transfer a continuous decreasing test through a smooth projection.
Two forward differences of its second primitive admit pointwise bounds
by shifted copies of the original test. -/
namespace RefinedBMVShift
open MeasureTheory Set
noncomputable section

def fwd (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := (f (x+h)-f x)/h
def delta2 (h : ℝ) (f : ℝ → ℝ) := fwd h (fwd h f)

theorem fwd_deriv {f g : ℝ → ℝ} (hg : ∀ x, HasDerivAt f (g x) x) (h x : ℝ) :
    HasDerivAt (fwd h f) (fwd h g x) x :=
  (((hg (x+h)).comp_add_const x h).sub (hg x)).div_const h

theorem delta_deriv {f g : ℝ → ℝ} (hg : ∀ x, HasDerivAt f (g x) x) (h x : ℝ) :
    HasDerivAt (delta2 h f) (delta2 h g x) x :=
  fwd_deriv (fwd_deriv hg h) h x

theorem fwd_value {f g : ℝ → ℝ} (hg : ∀ x, HasDerivAt f (g x) x)
    {h : ℝ} (hh : 0 < h) (x : ℝ) : ∃ t ∈ Ioo x (x+h), g t = fwd h f x := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  simpa only [add_sub_cancel_left, fwd] using
    exists_hasDerivAt_eq_slope f g (lt_add_of_pos_right x hh) hc.continuousOn (fun t _ => hg t)

theorem delta_value {f g j : ℝ → ℝ} (hg : ∀ x, HasDerivAt f (g x) x)
    (hj : ∀ x, HasDerivAt g (j x) x) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∃ t ∈ Ioo x (x+h+h), j t = delta2 h f x := by
  obtain ⟨v,hv,he⟩ := fwd_value (fwd_deriv hg h) hh x
  obtain ⟨t,ht,ht'⟩ := fwd_value hj hh v
  exact ⟨t, ⟨hv.1.trans ht.1,ht.2.trans (by linarith [hv.2])⟩,ht'.trans he⟩

def prim (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

theorem prim_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (prim f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

variable {ι : Type} [Fintype ι] {ζ : Measure (ℝ × ℝ)} {s : ℝ} {e a : ι → ℝ}

def SmoothLine (ζ : Measure (ℝ × ℝ)) (s : ℝ) (e a : ι → ℝ) : Prop :=
  ∀ f g j : ℝ → ℝ, (∀ x, HasDerivAt f (g x) x) → (∀ x, HasDerivAt g (j x) x) →
    Continuous j → (∫ z, j (s*z.1+z.2) ∂ζ) = (∑ i, f (e i)) - ∑ i, f (a i)

theorem delta_line (proj : SmoothLine ζ s e a) {j : ℝ → ℝ} (hc : Continuous j)
    (hm : Antitone j) {h : ℝ} (hh : 0 < h) :
    (∑ i, j (e i+h+h)) - (∑ i, j (a i)) ≤ (∫ z, delta2 h j (s*z.1+z.2) ∂ζ) ∧
    (∫ z, delta2 h j (s*z.1+z.2) ∂ζ) ≤ (∑ i, j (e i)) - ∑ i, j (a i+h+h) := by
  have hj := prim_deriv hc
  have hg := prim_deriv (show Continuous (prim j) from
    continuous_iff_continuousAt.mpr fun x => (hj x).continuousAt)
  have ht : Continuous (delta2 h j) := by unfold delta2 fwd; fun_prop
  rw [proj _ _ _ (delta_deriv hg h) (delta_deriv hj h) ht]
  have hb (x : ℝ) : j (x+h+h) ≤ delta2 h (prim (prim j)) x ∧ delta2 h (prim (prim j)) x ≤ j x := by
    obtain ⟨t,ht,he⟩ := delta_value hg hj hh x
    rw [← he]
    exact ⟨hm ht.2.le, hm ht.1.le⟩
  exact ⟨sub_le_sub (Finset.sum_le_sum fun _ _ => (hb _).1) (Finset.sum_le_sum fun _ _ => (hb _).2),
    sub_le_sub (Finset.sum_le_sum fun _ _ => (hb _).2) (Finset.sum_le_sum fun _ _ => (hb _).1)⟩

end
end RefinedBMVShift
end AssembledForwardProjection

-- TaylorMoment.lean
section AssembledTaylorMoment

/-! Taylor remainder as a positive linear functional on continuous
second derivatives, based at the common lower endpoint. -/
namespace RefinedBMVShift
open Set MeasureTheory
noncomputable section
variable {l h x : ℝ}

def remAt (l x : ℝ) (j : ℝ → ℝ) := ∫ t in l..x, (x-t)*j t

theorem taylor_line {f g j : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (j x) x) (hj : Continuous j) (l x : ℝ) :
    remAt l x j = f x - (f l + (x-l)*g l) := by
  have hd (t : ℝ) : HasDerivAt (fun w => f w + (x-w)*g w) ((x-t)*j t) t := by
    have ht := (hf t).add (((hasDerivAt_id' t).const_sub x).mul (hg t))
    rw [show (x-t)*j t = g t + (-(1:ℝ)*g t + (x-t)*j t) by ring]
    exact ht
  have hc : Continuous (fun t => (x-t)*j t) := by fun_prop
  rw [remAt, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable l x), sub_self, zero_mul, add_zero]

theorem rem_pow (n : ℕ) (l x : ℝ) :
    ((n:ℝ)+2)*((n:ℝ)+1)*remAt l x (fun t => t^n) =
      x^(n+2) - (l^(n+2)+(x-l)*(((n:ℝ)+2)*l^(n+1))) := by
  let f := fun t : ℝ => t^(n+2)
  let g := fun t : ℝ => ((n:ℝ)+2)*t^(n+1)
  let j := fun t : ℝ => ((n:ℝ)+2)*((n:ℝ)+1)*t^n
  have hf (t : ℝ) : HasDerivAt f (g t) t := by
    have hs := (hasDerivAt_id' t).pow (n+2)
    simp only [Nat.cast_add, Nat.cast_ofNat, mul_one, show n+2-1=n+1 by omega] at hs
    exact hs
  have hg (t : ℝ) : HasDerivAt g (j t) t := by
    simpa [g,j,mul_assoc] using ((hasDerivAt_id' t).pow (n+1)).const_mul ((n:ℝ)+2)
  rw [← taylor_line hf hg (by unfold j; fun_prop)]
  unfold remAt j
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem rem_pos (hx : x ∈ Icc l h) : IntervalPositive (Icc l h) (remAt l x) := by
  have hi (f : ℝ → ℝ) (hf : ContinuousOn f (Icc l h)) :
      IntervalIntegrable (fun t => (x-t)*f t) volume l x :=
    ((continuousOn_const.sub continuousOn_id).mul
      (hf.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
  constructor
  · intro f g hf hg
    unfold remAt
    simp_rw [mul_add]
    rw [intervalIntegral.integral_add (hi f hf) (hi g hg)]
  · intro c f _
    unfold remAt
    simp_rw [mul_left_comm (_-_) c]
    rw [intervalIntegral.integral_const_mul]
  · intro f g hf hg he
    apply intervalIntegral.integral_mono_on hx.1 (hi f hf) (hi g hg)
    exact fun t ht => mul_le_mul_of_nonneg_left
      (he t ⟨ht.1,ht.2.trans hx.2⟩) (sub_nonneg.mpr ht.2)

theorem interval_pos_add {F G : (ℝ → ℝ) → ℝ} (hf : IntervalPositive (Icc l h) F)
    (hg : IntervalPositive (Icc l h) G) : IntervalPositive (Icc l h) (fun f => F f + G f) := by
  constructor
  · intro f g h₁ h₂
    rw [hf.add f g h₁ h₂, hg.add f g h₁ h₂]
    ring
  · intro c f h₁
    rw [hf.scale c f h₁, hg.scale c f h₁, mul_add]
  · intro f g h₁ h₂ he
    exact add_le_add (hf.mono f g h₁ h₂ he) (hg.mono f g h₁ h₂ he)

theorem rem_sum_pos {ι : Type} [Fintype ι] {e : ι → ℝ} (he : ∀ i, e i ∈ Icc l h) :
    IntervalPositive (Icc l h) (fun f => ∑ i, remAt l (e i) f) := by
  constructor
  · intro f g h₁ h₂
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (rem_pos (he i)).add f g h₁ h₂
  · intro c f h₁
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (rem_pos (he i)).scale c f h₁
  · intro f g h₁ h₂ hh
    exact Finset.sum_le_sum fun i _ => (rem_pos (he i)).mono f g h₁ h₂ hh

end
end RefinedBMVShift
end AssembledTaylorMoment

-- BetaUniform.lean
section AssembledBetaUniform

/-! Weighting the logarithmic measure by its coordinate gives a finite
measure. Polynomial uniqueness now handles all Borel tests, including
a discontinuity at the cutoff of the hinge. -/
namespace RefinedBMVShift
open Real ProbabilityTheory MeasureTheory Set
noncomputable section

private theorem pos_measure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
    IntervalPositive (Icc 0 1) (fun f => ∫ x, f x ∂μ) := by
  have hi {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) : Integrable f μ := by
    have hh := hf.integrableOn_Icc (μ := μ)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hh
  exact ⟨fun _ _ f g => integral_add (hi f) (hi g),
    fun c f _ => integral_const_mul c f,
    fun _ _ f g h => integral_mono_ae (hi f) (hi g) (hμ.mono h)⟩

theorem uniform_moments {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (h : ∀ j : ℕ, (∫ x, x^j ∂μ) = 1/((j+1:ℕ):ℝ)) :
    μ = volume.restrict (Icc 0 1) := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  refine moment_unique (pos_measure hμ)
    (pos_measure (μ := volume.restrict (Icc 0 1)) (ae_restrict_mem measurableSet_Icc))
      ?_ f f.continuous.continuousOn
  intro j
  rw [h, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

def rawLaw (ν : Measure ℝ) := ν.prod (volume.restrict (Ioo (0:ℝ) 1))
def mark (r : ℝ) (z : ℝ × ℝ) := z.1 * bump r z.2
def tilt (r : ℝ) (z : ℝ × ℝ) := r/(1+r) * z.1 * z.2^(r-1)
def tiltedLaw (r : ℝ) (ν : Measure ℝ) :=
  (rawLaw ν).withDensity (fun z => ENNReal.ofReal (tilt r z))

/-- A binomial law bounded by the reciprocal maximum of t^r(1-t). -/
structure BinLaw (r : ℝ) (ν : Measure ℝ) : Prop where
  bounds : ∀ᵐ x ∂ν, 0 < x ∧ ∀ t ∈ Ioo (0:ℝ) 1, x * bump r t ≤ 1
  moments : ∀ j : ℕ, (∫ x, x^j ∂ν) = binMoment r j

variable {r : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem mark_measurable (r : ℝ) : Measurable (mark r) := by
  unfold mark bump
  fun_prop

theorem tilt_measurable (r : ℝ) : Measurable (tilt r) := by
  unfold tilt
  fun_prop

omit [IsFiniteMeasure ν] in
theorem joint_bounds (hr : 0 < r) (h : BinLaw r ν) :
    ∀ᵐ z ∂rawLaw ν, 0 ≤ tilt r z ∧ mark r z ∈ Icc 0 1 := by
  have hx := (Measure.quasiMeasurePreserving_fst
    (μ := ν) (ν := volume.restrict (Ioo (0:ℝ) 1))).ae h.bounds
  have ht := (Measure.quasiMeasurePreserving_snd
    (μ := ν) (ν := volume.restrict (Ioo (0:ℝ) 1))).ae
      (ae_restrict_mem measurableSet_Ioo)
  unfold rawLaw
  filter_upwards [hx,ht] with z hx ht
  obtain ⟨hp,hu⟩ := hx
  refine ⟨?_,?_,hu _ ht⟩
  · unfold tilt
    have ht' : 0 < z.2 := ht.1
    positivity
  · unfold mark bump
    exact mul_nonneg hp.le (mul_nonneg (rpow_nonneg ht.1.le _) (sub_nonneg.mpr ht.2.le))

theorem tilted_moment (hr : 0 < r) (h : BinLaw r ν) (j : ℕ) :
    (∫ z, mark r z ^ j ∂tiltedLaw r ν) = 1/((j+1:ℕ):ℝ) := by
  rw [tiltedLaw, integral_withDensity_eq_integral_toReal_smul
    (tilt_measurable r).ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ z, r/(1+r) * (z.1^(j+1)*(z.2^(r-1)*bump r z.2^j)) ∂rawLaw ν := by
      apply integral_congr_ae
      filter_upwards [joint_bounds hr h] with z hz
      rw [ENNReal.toReal_ofReal hz.1, smul_eq_mul, mark, tilt, mul_pow, pow_succ]
      ring
    _ = _ := by
      rw [integral_const_mul, rawLaw, integral_prod_mul (fun x => x^(j+1))
        (fun t => t^(r-1)*bump r t^j), h.moments, ← mul_assoc, bump_cancel hr]

theorem tilted_finite (hr : 0 < r) (h : BinLaw r ν) : IsFiniteMeasure (tiltedLaw r ν) := by
  have hh := tilted_moment hr h 0
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one, Nat.zero_add,
    Nat.cast_one, div_one, Measure.real] at hh
  constructor
  exact lt_top_iff_ne_top.mpr (fun he => by simp [he] at hh)

theorem tilted_uniform (hr : 0 < r) (h : BinLaw r ν) :
    (tiltedLaw r ν).map (mark r) = volume.restrict (Icc 0 1) := by
  let _ := tilted_finite hr h
  apply uniform_moments
  · apply (ae_map_iff (mark_measurable r).aemeasurable measurableSet_Icc).mpr
    exact ((joint_bounds hr h).mono (fun z hz => hz.2)).filter_mono
      (withDensity_absolutelyContinuous (rawLaw ν) (fun z => ENNReal.ofReal (tilt r z))).ae_le
  · intro j
    rw [integral_map (mark_measurable r).aemeasurable (continuous_pow j).aestronglyMeasurable]
    exact tilted_moment hr h j

end
end RefinedBMVShift
end AssembledBetaUniform

-- BetaCutoff.lean
section AssembledBetaCutoff

/-! Evaluate the discontinuous cutoff after tilting. This proof applies
also at equality and when the active interval is empty. -/
namespace RefinedBMVShift
open Real MeasureTheory Set
noncomputable section

def cutoffTest (z : ℝ) : ℝ → ℝ :=
  (Ioi z).indicator (fun y => z * y^(-2:ℤ))

theorem cutoff_integral {z : ℝ} (hz : 0 < z) :
    (∫ y in Icc (0:ℝ) 1, cutoffTest z y) = max (1-z) 0 := by
  rw [cutoffTest, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    show Ioi z ∩ Icc 0 1 = Ioc z 1 from by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(hz.trans h.1).le,h.2⟩⟩]
  rcases le_total z 1 with h|h
  · rw [max_eq_left (sub_nonneg.mpr h), ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_const_mul,
      integral_zpow (n := -2) (.inr ⟨by decide, notMem_uIcc_of_lt hz zero_lt_one⟩)]
    norm_num
    field_simp
    ring
  · simp [Ioc_eq_empty_of_le h, max_eq_right (sub_nonpos.mpr h)]

def unitKernel (r z : ℝ) (v : ℝ × ℝ) :=
  if z < mark r v then r/(1+r) * (z/mark r v)/(v.2*(1-v.2)) else 0

private theorem remove_tilt {r z : ℝ} (hz : 0 < z) {v : ℝ × ℝ} (ht : 0 < v.2) :
    tilt r v * cutoffTest z (mark r v) = unitKernel r z v := by
  by_cases h : z < mark r v
  · have hm : 0 < mark r v := hz.trans h
    have he : tilt r v * (v.2 * (1-v.2)) = r/(1+r) * mark r v := by
      unfold tilt mark bump
      rw [Real.rpow_sub_one ht.ne']
      field_simp
    have hd : v.2 * (1-v.2) ≠ 0 := by
      apply mul_ne_zero ht.ne'
      intro hv
      simp [mark, bump, hv] at hm
    rw [cutoffTest, indicator_of_mem (mem_Ioi.mpr h), unitKernel, if_pos h,
      zpow_neg, zpow_ofNat, eq_div_iff hd]
    field_simp
    linear_combination he
  · rw [cutoffTest, indicator_of_notMem (show mark r v ∉ Ioi z from h),
      mul_zero, unitKernel, if_neg h]

theorem unit_hinge {r z : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hr : 0 < r) (h : BinLaw r ν) (hz : 0 < z) :
    (∫ v, unitKernel r z v ∂rawLaw ν) = max (1-z) 0 := by
  have hg : Measurable (cutoffTest z) := by
    unfold cutoffTest
    exact Measurable.indicator (by fun_prop) measurableSet_Ioi
  rw [← cutoff_integral hz, ← tilted_uniform hr h, integral_map
    (mark_measurable r).aemeasurable hg.aestronglyMeasurable,
    tiltedLaw, integral_withDensity_eq_integral_toReal_smul (tilt_measurable r).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  have ht := (Measure.quasiMeasurePreserving_snd
    (μ := ν) (ν := volume.restrict (Ioo (0:ℝ) 1))).ae
      (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [joint_bounds hr h,ht] with v hv hh
  rw [ENNReal.toReal_ofReal hv.1, smul_eq_mul, remove_tilt hz (show 0 < v.2 from hh.1)]

end
end RefinedBMVShift
end AssembledBetaCutoff

-- BetaRay.lean
section AssembledBetaRay

/-! Passing from the normalized cutoff to a common nonnegative kernel
on affine rays. The kernel depends on s,w but does not know a,b. -/
namespace RefinedBMVShift
open Real MeasureTheory Set
noncomputable section
variable {r z a b s u : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem unit_integrable (hr : 0 < r) (h : BinLaw r ν) (hz : 0 < z) :
    Integrable (unitKernel r z) (rawLaw ν) := by
  rcases lt_or_ge z 1 with hlt|hge
  · by_contra hh
    have he := unit_hinge hr h hz
    rw [integral_undef hh, max_eq_left (sub_nonneg.mpr hlt.le)] at he
    linarith
  · apply (integrable_zero _ _ _).congr
    filter_upwards [joint_bounds hr h] with v hv
    simp only [Pi.zero_apply, unitKernel, if_neg (not_lt.mpr (hv.2.2.trans hge))]

def ray (a b s : ℝ) := s*a/(s*a+b)
def speed (a b s : ℝ) := a*b/(s*a+b)^2

private theorem ray_int (ha : 0 < a) (hb : 0 < b) (g : ℝ → ℝ) :
    (∫ t in Ioo (0:ℝ) 1, g t) = ∫ s in Ioi (0:ℝ), speed a b s * g (ray a b s) := by
  have hh (s : ℝ) (hs : 0 < s) : 0 < s*a+b := by positivity
  have hd (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (ray a b) (speed a b s) (Ioi (0:ℝ)) s := by
    have hd₀ := (hasDerivAt_id' s).mul_const a
    have h₁ := hd₀.div (hd₀.add_const b) (hh s hs).ne'
    exact (h₁.congr_deriv (show _ = speed a b s by unfold speed; ring)).hasDerivWithinAt
  have hi : InjOn (ray a b) (Ioi 0) := by
    intro s hs t ht he
    have hh' := (div_eq_div_iff (hh s hs).ne' (hh t ht).ne').mp he
    apply mul_left_cancel₀ (mul_pos ha hb).ne'
    linear_combination hh'
  have he : ray a b '' Ioi 0 = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨s,hs,rfl⟩
      refine ⟨div_pos (mul_pos hs ha) (hh s hs), ?_⟩
      exact (div_lt_one (hh s hs)).mpr (by linarith)
    · rintro ⟨ht,ht'⟩
      have hp : 0 < 1-t := sub_pos.mpr ht'
      refine ⟨t*b/(a*(1-t)), by exact div_pos (mul_pos ht hb) (mul_pos ha hp), ?_⟩
      unfold ray
      apply (div_eq_iff (hh _ (div_pos (mul_pos ht hb) (mul_pos ha hp))).ne').mpr
      field_simp
      ring
  rw [← he, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [abs_of_pos (show 0 < speed a b s from div_pos (mul_pos ha hb) (pow_pos (hh s hs) _)),
    smul_eq_mul]

def rayPoint (r u s w x : ℝ) :=
  if w^r*w/u < x*s^r then r/(1+r)*(w^r*w/(x*s^r))/s else 0

def betaKernel (ν : Measure ℝ) (r u s w : ℝ) :=
  if 0 < u ∧ 0 < s ∧ 0 < w then ∫ x, rayPoint r u s w x ∂ν else 0

theorem betaKernel_nonneg (ν : Measure ℝ) (hr : 0 < r) (u s w : ℝ) :
    0 ≤ betaKernel ν r u s w := by
  unfold betaKernel
  split
  · next h =>
    obtain ⟨hu,hs,hw⟩ := h
    apply integral_nonneg
    intro x
    unfold rayPoint
    split
    · next hh =>
      have hp : 0 < x*s^r := lt_trans (by positivity) hh
      exact (div_pos (mul_pos (by positivity) (div_pos (by positivity) hp)) hs).le
    · exact le_rfl
  · exact le_rfl

private theorem transformed (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (hs : 0 < s) (x : ℝ) (hx : 0 < x) :
    u * (speed a b s * unitKernel r (a^r*b/u) (x,ray a b s)) = rayPoint r u s (s*a+b) x := by
  let w := s*a+b
  have hw : 0 < w := by unfold w; positivity
  have hj : 1-ray a b s = b/w := by
    change 1-s*a/w = b/w
    field_simp
    unfold w
    ring
  have ht : 0 < ray a b s := div_pos (mul_pos hs ha) hw
  have he : mark r (x,ray a b s) = (a^r*b/(w^r*w)) * (x*s^r) := by
    change x*(ray a b s ^ r * (1-ray a b s)) = _
    rw [hj, show ray a b s = (s*a)/w from rfl, Real.div_rpow (mul_pos hs ha).le hw.le,
      Real.mul_rpow hs.le ha.le]
    field_simp
  have hq : a^r*b/u = a^r*b/(w^r*w) * (w^r*w/u) := by field_simp
  have hc : 0 < a^r*b/(w^r*w) := by positivity
  have hvel : speed a b s = ray a b s * (1-ray a b s) / s := by
    rw [hj]
    change a*b/w^2 = s*a/w*(b/w)/s
    field_simp
  simp only [unitKernel, rayPoint, he, hq, mul_lt_mul_iff_right₀ hc]
  change _ = if w^r*w/u < x*s^r then r/(1+r)*(w^r*w/(x*s^r))/s else 0
  split
  · rw [hvel, hj]
    field_simp
  · ring

theorem ray_hinge (hr : 0 < r) (h : BinLaw r ν) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    (∫ s in Ioi (0:ℝ), betaKernel ν r u s (s*a+b)) = max (u-a^r*b) 0 := by
  let z := a^r*b/u
  have hz : 0 < z := by unfold z; positivity
  have he := unit_hinge hr h hz
  rw [rawLaw, integral_prod_symm _ (unit_integrable hr h hz), ray_int ha hb] at he
  have heq : max (u-a^r*b) 0 = u*max (1-z) 0 := by
    rw [mul_max_of_nonneg _ _ hu.le, mul_zero, mul_sub, mul_one]
    unfold z
    rw [mul_div_cancel₀ _ hu.ne']
  rw [heq, ← he, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hw : 0 < s*a+b := add_pos (mul_pos hs ha) hb
  simp only [betaKernel, if_pos (show 0 < u ∧ 0 < s ∧ 0 < s*a+b from ⟨hu,hs,hw⟩)]
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (h.bounds.mono fun x hx => (transformed ha hb hu hs x hx.1).symm)

theorem ray_integrable (hr : 0 < r) (h : BinLaw r ν) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    IntegrableOn (fun s => betaKernel ν r u s (s*a+b)) (Ioi 0) := by
  rcases lt_or_ge (a^r*b) u with hlt|hge
  · by_contra hh
    have he := ray_hinge hr h ha hb hu
    rw [integral_undef hh, max_eq_left (sub_nonneg.mpr hlt.le)] at he
    linarith
  · apply (integrable_zero _ _ _).congr
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_)
    have hw : 0 < s*a+b := add_pos (mul_pos hs ha) hb
    have ht : ray a b s ∈ Ioo 0 1 :=
      ⟨div_pos (mul_pos hs ha) hw, (div_lt_one hw).mpr (by linarith)⟩
    have hz : 1 ≤ a^r*b/u := (one_le_div hu).mpr hge
    simp only [Pi.zero_apply, betaKernel, if_pos (show 0 < u ∧ 0 < s ∧ 0 < s*a+b from ⟨hu,hs,hw⟩)]
    rw [← integral_zero ℝ ℝ (μ := ν)]
    refine integral_congr_ae (h.bounds.mono fun x hx => ?_)
    rw [← transformed ha hb hu hs x hx.1]
    have hh : mark r (x,ray a b s) ≤ a^r*b/u := (hx.2 _ ht).trans hz
    simp [unitKernel, if_neg (not_lt.mpr hh)]

end
end RefinedBMVShift
end AssembledBetaRay

-- BetaSquare.lean
section AssembledBetaSquare

/-! Integrate the first power hinge in b. Joint integrability is obtained
from the already evaluated ray integrals and nonnegativity. -/
namespace RefinedBMVShift
open Real MeasureTheory Set
noncomputable section
variable {r a b u : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem betaKernel_meas (ν : Measure ℝ) [IsFiniteMeasure ν] (r u a : ℝ) :
    StronglyMeasurable (fun z : ℝ × ℝ => betaKernel ν r u z.2 (z.2*a+z.1)) := by
  have hp : StronglyMeasurable (fun z : (ℝ × ℝ) × ℝ =>
      rayPoint r u z.1.2 (z.1.2*a+z.1.1) z.2) := by
    apply Measurable.stronglyMeasurable
    unfold rayPoint
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  have hi := hp.integral_prod_right' (ν := ν)
  apply Measurable.stronglyMeasurable
  unfold betaKernel
  exact Measurable.ite (by measurability) hi.measurable measurable_const

private theorem hinge_area {c : ℝ} (hc : 0 < c) (b u : ℝ) :
    IntegrableOn (fun t => max (u-c*t) 0) (Ioi b) ∧
    2*(∫ t in Ioi b, max (u-c*t) 0) = (max (u-c*b) 0)^2/c := by
  have he : (fun t => max (u-c*t) 0) = (Iic (u/c)).indicator (fun t => u-c*t) := by
    funext t
    by_cases hh : t ≤ u/c
    · rw [indicator_of_mem (mem_Iic.mpr hh)]
      exact max_eq_left (sub_nonneg.mpr ((le_div_iff₀' hc).mp hh))
    · rw [indicator_of_notMem (show t ∉ Iic (u/c) from hh)]
      exact max_eq_right (sub_nonpos.mpr ((div_lt_iff₀' hc).mp (not_le.mp hh)).le)
  have hi : IntegrableOn (fun t => u-c*t) (Ioc b (u/c)) :=
    (show Continuous (fun t : ℝ => u-c*t) by fun_prop).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [he]
  constructor
  · rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    exact hi
  · rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioi_inter_Iic]
    rcases le_total b (u/c) with h|h
    · rw [← intervalIntegral.integral_of_le h,
        intervalIntegral.integral_sub (intervalIntegrable_const)
          ((show Continuous (fun t : ℝ => c*t) by fun_prop).intervalIntegrable b (u/c)),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
        max_eq_left (sub_nonneg.mpr ((le_div_iff₀' hc).mp h)), smul_eq_mul]
      field_simp
      ring
    · simp [Ioc_eq_empty_of_le h, max_eq_right (sub_nonpos.mpr ((div_le_iff₀' hc).mp h))]

private theorem translate_tail (g : ℝ → ℝ) (c b : ℝ) :
    (∫ w in Ioi (c+b), g w) = ∫ t in Ioi b, g (c+t) := by
  have he : (fun t => c+t) '' Ioi b = Ioi (c+b) := by
    ext w
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact add_lt_add_right ht c
    · intro hw
      change c+b < w at hw
      exact ⟨w-c,show b < w-c by linarith,show c+(w-c)=w by ring⟩
  have hd : ∀ t ∈ Ioi b, HasDerivWithinAt (fun x => c+x) ((fun _ => (1:ℝ)) t) (Ioi b) t :=
    fun t _ => ((hasDerivAt_id' t).const_add c).hasDerivWithinAt
  rw [← he, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
    (fun _ _ _ _ eq => add_left_cancel eq)]
  simp

theorem square_data (hr : 0 < r) (h : BinLaw r ν) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    IntegrableOn (fun s => ∫ w in Ioi (s*a+b), betaKernel ν r u s w) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), 2 * ∫ w in Ioi (s*a+b), betaKernel ν r u s w) =
      (max (u-a^r*b) 0)^2/a^r := by
  let f := fun t s => betaKernel ν r u s (s*a+t)
  have ha' := Real.rpow_pos_of_pos ha r
  obtain ⟨hi,he⟩ := hinge_area ha' b u
  have hc : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi b)).prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply (integrable_prod_iff (betaKernel_meas ν r u a).aestronglyMeasurable).mpr
    constructor
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        ray_integrable hr h ha (hb.trans ht) hu
    · refine hi.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      simp only [Real.norm_eq_abs, abs_of_nonneg (betaKernel_nonneg ν hr _ _ _)]
      exact (ray_hinge hr h ha (hb.trans ht) hu).symm
  constructor
  · simp_rw [translate_tail]
    exact hc.integral_prod_right
  · simp_rw [translate_tail]
    rw [integral_const_mul, ← integral_integral_swap hc, ← he]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => ray_hinge hr h ha (hb.trans ht) hu

theorem square_hinge (hr : 0 < r) (h : BinLaw r ν) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    (∫ s in Ioi (0:ℝ), 2 * ∫ w in Ioi (s*a+b), betaKernel ν r u s w) =
      (max (u-a^r*b) 0)^2/a^r := by
  exact (square_data hr h ha hb hu).2

end
end RefinedBMVShift
end AssembledBetaSquare

-- BetaSupport.lean
section AssembledBetaSupport

/-! Compact support and a uniform bound in the w coordinate. -/
namespace RefinedBMVShift
open Real MeasureTheory Set
noncomputable section
variable {r s u : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem beta_meas (ν : Measure ℝ) [IsFiniteMeasure ν] (r u : ℝ) :
    Measurable (fun z : ℝ × ℝ => betaKernel ν r u z.1 z.2) := by
  simpa [Function.comp_def] using (betaKernel_meas ν r u 0).measurable.comp measurable_swap

private theorem point_bound (hr : 0 < r) (hu : 0 < u) (hs : 0 < s) {w : ℝ} (hw : 0 < w) (x : ℝ) :
    0 ≤ rayPoint r u s w x ∧ rayPoint r u s w x ≤ r/(1+r)*u/s := by
  unfold rayPoint
  split
  · next h =>
    have hp : 0 < x*s^r := lt_trans (by positivity) h
    have he : w^r*w < u*(x*s^r) := (div_lt_iff₀' hu).mp h
    exact ⟨(div_pos (mul_pos (by positivity) (div_pos (by positivity) hp)) hs).le,
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((div_lt_iff₀ hp).mpr he).le (by positivity)) hs.le⟩
  · exact ⟨le_rfl,by positivity⟩

theorem inner_integrable (hr : 0 < r) (h : BinLaw r ν) (u : ℝ) (hs : 0 < s) :
    Integrable (betaKernel ν r u s) := by
  by_cases hu : 0 < u
  · let c := bump r (1/2)
    have hc : 0 < c := by unfold c bump; positivity
    let R := 1+u*s^r/c
    let M := ∫ _ : ℝ, r/(1+r)*u/s ∂ν
    have hM : 0 ≤ M := integral_nonneg (fun _ => by positivity)
    have hi : Integrable ((Icc 0 R).indicator (fun _ : ℝ => M)) :=
      (integrableOn_const (measure_Icc_lt_top (a := 0) (b := R) (μ := volume)).ne).integrable_indicator measurableSet_Icc
    have hm : Measurable (betaKernel ν r u s) := (beta_meas ν r u).comp
      (measurable_const.prodMk measurable_id)
    refine hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (betaKernel_nonneg ν hr _ _ _)]
    by_cases hw : 0 < w
    · rw [betaKernel, if_pos ⟨hu,hs,hw⟩]
      by_cases hw' : w ≤ R
      · rw [indicator_of_mem (show w ∈ Icc 0 R from ⟨hw.le,hw'⟩)]
        exact integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun x => (point_bound hr hu hs hw x).1)
          (integrable_const _) (Filter.Eventually.of_forall fun x => (point_bound hr hu hs hw x).2)
      · rw [indicator_of_notMem (show w ∉ Icc 0 R from fun q => hw' q.2)]
        have he : ∀ᵐ x ∂ν, rayPoint r u s w x = (0:ℝ) := by
          filter_upwards [h.bounds] with x hx
          have hx' : x ≤ 1/c := (le_div_iff₀ hc).mpr (hx.2 (1/2) (by constructor <;> norm_num))
          have h₁ : 1 ≤ w := le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ u*s^r/c)) (le_of_not_ge hw')
          have h₂ : 1 ≤ w^r := Real.one_le_rpow h₁ hr.le
          have h₃ : x*s^r ≤ w^r*w/u := by
            apply (le_div_iff₀ hu).mpr
            calc
              _ ≤ (1/c)*s^r*u := by gcongr
              _ = u*s^r/c := by ring
              _ ≤ w := by unfold R at hw'; linarith
              _ ≤ w^r*w := le_mul_of_one_le_left hw.le h₂
          rw [rayPoint, if_neg (not_lt.mpr h₃)]
        exact le_of_eq ((integral_congr_ae he).trans (integral_zero ℝ ℝ))
    · simp only [betaKernel, hw, and_false, if_false]
      exact indicator_nonneg (fun _ _ => hM) _
  · have he : betaKernel ν r u s = fun _ => 0 := by funext w; simp [betaKernel, hu]
    rw [he]
    exact integrable_zero _ _ _

end
end RefinedBMVShift
end AssembledBetaSupport

-- PencilFloor.lean
section AssembledPencilFloor

/-! Every ordered pencil entry dominates a positive affine function of the
slope. A single index supplies nonemptiness even if the ambient dimension
has not been assumed positive in a separate hypothesis. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix
open scoped ComplexOrder
noncomputable section
variable {d : ℕ}

private theorem real_diag_positive {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) : (diagR v).PosDef :=
  posDef_diagonal_iff.mpr fun i => Complex.pos_iff.mpr ⟨hv i,rfl⟩

theorem second_positive (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ)
    (hv : ∀ i, 0 < V i) : (secondMatrix U p x V).PosDef := by
  have hu : IsUnit (U : CMatrix d) := Unitary.isUnit_coe
  have hd : (diagR (roots p x)).PosDef := real_diag_positive (fun i => Real.exp_pos _)
  have hz : (synth U V).PosDef := by
    rw [synth, star_eq_conjTranspose]
    exact (real_diag_positive hv).mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.mpr hu)
  have hh := hz.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hd.isUnit)
  rwa [hd.1.eq] at hh

private theorem matrix_floor {A : CMatrix d} (ha : A.PosDef) (i : Fin d) :
    ∃ c : ℝ, 0 < c ∧ (A - c • (1 : CMatrix d)).PosSemidef := by
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ ha.1.eigenvalues
    ⟨i,Finset.mem_univ _⟩
  let c := ha.1.eigenvalues k
  let U : Rotation d := ha.1.eigenvectorUnitary
  have hd : (diagR ha.1.eigenvalues - c • (1 : CMatrix d)).PosSemidef := by
    have he : c • (1 : CMatrix d) = diagR (fun _ => c) := by
      ext i j
      by_cases h : i = j <;> simp [diagR, h, Complex.real_smul]
    rw [he, diagR, diagR, diagonal_sub]
    apply posSemidef_diagonal_iff.mpr
    intro j
    rw [← Complex.ofReal_sub]
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hk j (Finset.mem_univ _)),rfl⟩
  refine ⟨c,ha.eigenvalues_pos k,?_⟩
  have he : (U : CMatrix d) * diagR ha.1.eigenvalues * (U : CMatrix d)ᴴ = A := by
    have hh := ha.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hh
    exact hh.symm
  have hh := hd.mul_mul_conjTranspose_same (U : CMatrix d)
  rw [Matrix.mul_sub, Matrix.sub_mul, he, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    show (U : CMatrix d) * (U : CMatrix d)ᴴ = 1 from U.property.2] at hh
  exact hh

private theorem scalar_order {A : CMatrix d} (ha : A.IsHermitian) (c : ℝ)
    (h : (A - c • (1 : CMatrix d)).PosSemidef) (i : Fin d) : c ≤ ha.eigenvalues i := by
  have hh : (c • (1 : CMatrix d)).IsHermitian :=
    isHermitian_one.smul (show IsSelfAdjoint c from rfl)
  have he := hh.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hh.eigenvectorUnitary.property.1] at he
  have hz := congrArg (fun A : CMatrix d => (A i i).re) he
  have hci : c = hh.eigenvalues i := by
    simpa [Complex.real_smul, RCLike.ofReal_eq_complex_ofReal] using hz
  exact hci.le.trans (eigen_mono hh ha h i)

theorem pencil_floor (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) (hv : ∀ i, 0 < V i)
    (i : Fin d) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s : ℝ, 0 < s → s*a+b ≤ orderedPencil U p x V s i := by
  have hp : (firstMatrix x).PosDef := real_diag_positive (fun _ => Real.exp_pos _)
  obtain ⟨a,ha,h₁⟩ := matrix_floor hp i
  obtain ⟨b,hb,h₂⟩ := matrix_floor (second_positive U p x V hv) i
  refine ⟨a,b,ha,hb,fun s hs => ?_⟩
  apply scalar_order
  have hh := (h₁.smul hs.le).add h₂
  rw [smul_sub, smul_smul, sub_add_sub_comm, ← add_smul] at hh
  exact hh

end
end RefinedBMVShift
end AssembledPencilFloor

-- BetaPencil.lean
section AssembledBetaPencil

/-! Construct the ordered, integrable lower kernel used by the matrix
proof from the scalar binomial law. No matrix projection is used here. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix MeasureTheory Set
noncomputable section
variable {r p : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] {d : ℕ}

theorem tail_meas (ν : Measure ℝ) [IsFiniteMeasure ν] (r u : ℝ) {e : ℝ → ℝ}
    (he : Measurable e) :
    StronglyMeasurable (fun s => ∫ w in Ioi (e s), betaKernel ν r u s w) := by
  have hm : StronglyMeasurable (fun v : ℝ × ℝ =>
      (Ioi (e v.1)).indicator (betaKernel ν r u v.1) v.2) := by
    simp only [indicator, mem_Ioi]
    exact (Measurable.ite (measurableSet_lt (he.comp measurable_fst) measurable_snd)
      (beta_meas ν r u) measurable_const).stronglyMeasurable
  simpa only [integral_indicator measurableSet_Ioi] using
    (hm.integral_prod_right' (ν := volume))

theorem outer_integrable (hr : 0 < r) (h : BinLaw r ν) {u : ℝ} (hu : 0 ≤ u)
    {e : ℝ → ℝ} (he : Measurable e)
    (hf : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s : ℝ, 0 < s → s*a+b ≤ e s) :
    IntegrableOn (fun s => ∫ w in Ioi (e s), betaKernel ν r u s w) (Ioi 0) := by
  obtain ⟨a,b,ha,hb,hfloor⟩ := hf
  rcases hu.eq_or_lt with hz|hp
  · subst u
    simp [betaKernel]
  have hi := (square_data hr h ha hb hp).1
  apply Integrable.mono' hi (tail_meas ν r u he).aestronglyMeasurable
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun w => betaKernel_nonneg ν hr u s w))]
  exact setIntegral_mono_set (inner_integrable hr h u hs).integrableOn
    (Filter.Eventually.of_forall fun w => betaKernel_nonneg ν hr u s w)
    (Filter.Eventually.of_forall fun _ hw => Ioi_subset_Ioi (hfloor s hs) hw)

def betaLower (U : Rotation d) (x : Fin d → ℝ) (hp : -1 < p) (h : BinLaw (1+p) ν) :
    LowerKernel (Fin d) where
  K := betaKernel ν (1+p)
  pencil := orderedPencil U p x
  pos u s w _ _ := betaKernel_nonneg ν (by linarith : 0 < 1+p) u s w
  zero s w := by simp [betaKernel]
  ordered V W _ hv s _ i := pencil_order U p x V W hv s i
  innerInt u s w _ hs := (inner_integrable (by linarith : 0 < 1+p) h u hs).integrableOn
  outerInt u V hu hv := by
    unfold pencilSum IntegrableOn
    refine integrable_finsetSum _ (fun i _ => Integrable.const_mul ?_ _)
    exact outer_integrable (by linarith : 0 < 1+p) h hu
      (slope_order U p x V i).measurable (pencil_floor U p x V hv i)

/-- A property needed for the scalar-to-matrix transfer, with the actual
kernel used by betaLower. -/
theorem betaLower_scalar (U : Rotation d) (x : Fin d → ℝ) (hp : -1 < p)
    (h : BinLaw (1+p) ν) {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    (∫ s in Ioi (0:ℝ), 2 * ∫ w in Ioi (s*a+b), (betaLower U x hp h).K u s w) =
      lowerTest p u (a,b) := by
  change _ = (max (u-factor p a*b) 0)^2 / factor p a
  have hpow : factor p a = a^(1+p) := by
    rw [factor, Real.rpow_def_of_pos ha, mul_comm]
  rw [hpow]
  exact square_hinge (by linarith : 0 < 1+p) h ha hb hu

end
end RefinedBMVShift
end AssembledBetaPencil

-- SmoothLimit.lean
section AssembledSmoothLimit

/-! The two applications of dominated convergence use unrelated bounds.
Here the majorant is the sum of the two original pencil traces. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

abbrev slopes := volume.restrict (Ioi (0:ℝ))
variable {ι : Type} [Fintype ι] {ζ : Measure (ℝ × ℝ)}
  {e a : ℝ → ι → ℝ} {J : ℝ → ℝ → ℝ} {h : ℕ → ℝ}

def lineSum (J : ℝ → ℝ → ℝ) (e : ℝ → ι → ℝ) (s : ℝ) := ∑ i, J s (e s i)
def diffLine (J : ℝ → ℝ → ℝ) (h : ℝ) (s : ℝ) (z : ℝ × ℝ) := delta2 h (J s) (s*z.1+z.2)

private theorem sum_shift (J : ℝ → ℝ) (hj : Continuous J)
    (hl : Tendsto h atTop (𝓝 0)) (e : ι → ℝ) :
    Tendsto (fun n => ∑ i, J (e i+h n+h n)) atTop (𝓝 (∑ i, J (e i))) := by
  apply tendsto_finsetSum
  intro i _
  apply (hj.tendsto _).comp
  simpa using ((tendsto_const_nhds (x := e i)).add hl).add hl

theorem smooth_limit [IsFiniteMeasure ζ] (proj : ∀ s, 0 < s → SmoothLine ζ s (e s) (a s))
    (hc : ∀ s, 0 < s → Continuous (J s)) (hm : ∀ s, 0 < s → Antitone (J s))
    (hp : ∀ s, 0 < s → ∀ t, 0 ≤ J s t)
    (he : Integrable (lineSum J e) slopes) (ha : Integrable (lineSum J a) slopes)
    (hh : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0))
    (hint : ∀ n, Integrable (Function.uncurry (diffLine J (h n))) (slopes.prod ζ)) :
    Tendsto (fun n => ∫ s, ∫ z, diffLine J (h n) s z ∂ζ ∂slopes) atTop
      (𝓝 ((∫ s, lineSum J e s ∂slopes) - ∫ s, lineSum J a s ∂slopes)) := by
  rw [← integral_sub he ha]
  apply tendsto_integral_of_dominated_convergence _ (fun n =>
    (hint n).integral_prod_left.aestronglyMeasurable) (he.add ha)
  · intro n
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro s hs
    obtain ⟨l,r⟩ := delta_line (proj s hs) (hc s hs) (hm s hs) (hh n)
    have hn (v : ι → ℝ) : 0 ≤ ∑ i, J s (v i) := Finset.sum_nonneg fun _ _ => hp s hs _
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply, lineSum]
    constructor
    · exact le_trans (by linarith only [hn (e s), hn (fun i => a s i), hn (fun i => e s i+h n+h n)]) l
    · exact le_trans r (by linarith only [hn (a s), hn (fun i => a s i+h n+h n)])
  · apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro s hs
    have l := (sum_shift (J s) (hc s hs) hl (e s)).sub
      (tendsto_const_nhds (x := ∑ i, J s (a s i)))
    have r := (tendsto_const_nhds (x := ∑ i, J s (e s i))).sub
      (sum_shift (J s) (hc s hs) hl (a s))
    exact l.squeeze r (fun n => (delta_line (proj s hs) (hc s hs) (hm s hs) (hh n)).1)
      (fun n => (delta_line (proj s hs) (hc s hs) (hm s hs) (hh n)).2)

end
end RefinedBMVShift
end AssembledSmoothLimit

-- BetaPrimitive.lean
section AssembledBetaPrimitive

/-! Continuity of a kernel tail uses only integrability of its density.
A single ray at the lower corner dominates all positive translates. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter
noncomputable section
variable {p u s : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]

def betaJ (ν : Measure ℝ) (p u s w : ℝ) :=
  2 * ∫ t in Ioi w, betaKernel ν (1+p) u s t

theorem betaJ_pos (ν : Measure ℝ) (hp : -1 < p) (u s w : ℝ) :
    0 ≤ betaJ ν p u s w :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => betaKernel_nonneg ν (by linarith) _ _ _)

theorem betaJ_cont (hp : -1 < p) (h : BinLaw (1+p) ν) (u : ℝ) (hs : 0 < s) :
    Continuous (betaJ ν p u s) := by
  have hi := inner_integrable (by linarith : 0 < 1+p) h u hs
  have he (w : ℝ) : betaJ ν p u s w = 2*((∫ t in Ioi (0:ℝ), betaKernel ν (1+p) u s t)
      - ∫ t in (0:ℝ)..w, betaKernel ν (1+p) u s t) := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' hi.integrableOn hi.integrableOn,
      sub_sub_cancel, betaJ]
  rw [funext he]
  exact continuous_const.mul (continuous_const.sub (hi.continuous_primitive _))

theorem betaJ_anti (hp : -1 < p) (h : BinLaw (1+p) ν) (u : ℝ) (hs : 0 < s) :
    Antitone (betaJ ν p u s) := by
  intro a b hab
  have hr : 0 < 1+p := by linarith
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (inner_integrable hr h u hs).integrableOn
    (Eventually.of_forall fun _ => betaKernel_nonneg ν hr u s _)
    (Eventually.of_forall fun _ ht => Ioi_subset_Ioi hab ht)) (by norm_num)

theorem betaJ_meas (ν : Measure ℝ) [IsFiniteMeasure ν] (p u : ℝ) :
    Measurable (Function.uncurry (betaJ ν p u)) := by
  have hm : StronglyMeasurable (fun z : (ℝ × ℝ) × ℝ =>
      (Ioi z.1.2).indicator (betaKernel ν (1+p) u z.1.1) z.2) := by
    simp only [indicator, mem_Ioi]
    exact (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
      ((beta_meas ν (1+p) u).comp (show Measurable (fun z : (ℝ × ℝ) × ℝ =>
        (z.1.1,z.2)) by fun_prop)) measurable_const).stronglyMeasurable
  have hi := (hm.integral_prod_right' (ν := volume)).measurable
  simp only [integral_indicator measurableSet_Ioi] at hi
  exact measurable_const.mul hi

def boxSupport (ζ : Measure (ℝ × ℝ)) (l R : ℝ) : Prop :=
  ∀ᵐ z ∂ζ, z.1 ∈ Icc l R ∧ z.2 ∈ Icc l R

variable {ζ : Measure (ℝ × ℝ)} [IsFiniteMeasure ζ] {l R : ℝ}

theorem shifted_integrable (hp : -1 < p) (h : BinLaw (1+p) ν) (hu : 0 ≤ u)
    (hl : 0 < l) (hb : boxSupport ζ l R) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun z : ℝ × (ℝ × ℝ) => betaJ ν p u z.1 (z.1*z.2.1+z.2.2+c)) (slopes.prod ζ) := by
  have h₀ : Integrable (fun s => betaJ ν p u s (s*l+l)) slopes :=
    (outer_integrable (by linarith : 0 < 1+p) h hu (e := fun s => s*l+l)
      (by fun_prop) ⟨l,l,hl,hl,fun _ _ => le_rfl⟩).const_mul _
  have hm := (betaJ_meas ν p u).comp (show Measurable (fun z : ℝ × (ℝ × ℝ) =>
    (z.1,z.1*z.2.1+z.2.2+c)) by fun_prop)
  refine (h₀.comp_fst ζ).mono' hm.aestronglyMeasurable ?_
  have ha : ∀ᵐ s ∂slopes, 0 < s := ae_restrict_mem measurableSet_Ioi
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := ζ)).ae ha,
    (Measure.quasiMeasurePreserving_snd (μ := slopes)).ae hb] with z hs hz
  change ‖betaJ ν p u z.1 _‖ ≤ betaJ ν p u z.1 _
  rw [Real.norm_eq_abs, abs_of_nonneg (betaJ_pos ν hp _ _ _)]
  apply betaJ_anti hp h u hs
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hz.1.1 hs.le) hz.2.1)
    (le_add_of_nonneg_right hc)

end
end RefinedBMVShift
end AssembledBetaPrimitive

-- ForwardHinge.lean
section AssembledForwardHinge

/-! A right second derivative including its precise value at equality. -/
namespace RefinedBMVShift
open Set Filter
open scoped Topology
noncomputable section

def stepSize (n : ℕ) : ℝ := 1/(n+1:ℝ)
theorem step_pos (n : ℕ) : 0 < stepSize n := by unfold stepSize; positivity
theorem step_lim : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def sqLow (c u b : ℝ) := (max (u-c*b) 0)^2 / c

private theorem delta_formula {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (u b : ℝ) :
    delta2 h (sqLow c u) b =
      ((max (u-c*b-2*(c*h)) 0)^2 - 2*(max (u-c*b-c*h) 0)^2 +
        (max (u-c*b) 0)^2)/(c*h^2) := by
  unfold delta2 fwd sqLow
  rw [show u-c*(b+h+h) = u-c*b-2*(c*h) by ring, show u-c*(b+h)=u-c*b-c*h by ring]
  field_simp
  ring

private theorem ramp_bounds {t : ℝ} (ht : 0 < t) (q : ℝ) :
    0 ≤ (max (q-2*t) 0)^2 - 2*(max (q-t) 0)^2 + (max q 0)^2 ∧
    (max (q-2*t) 0)^2 - 2*(max (q-t) 0)^2 + (max q 0)^2 ≤ 2*t^2 := by
  rcases le_total q 0 with h|h
  · rw [max_eq_right h, max_eq_right (by linarith : q-2*t ≤ 0),
        max_eq_right (by linarith : q-t ≤ 0)]
    constructor <;> nlinarith
  rw [max_eq_left h]
  rcases le_total q t with h₁|h₁
  · rw [max_eq_right (by linarith : q-2*t ≤ 0), max_eq_right (by linarith : q-t ≤ 0)]
    constructor <;> nlinarith
  rw [max_eq_left (sub_nonneg.mpr h₁)]
  rcases le_total q (2*t) with h₂|h₂
  · rw [max_eq_right (sub_nonpos.mpr h₂)]
    constructor <;> nlinarith [sq_nonneg (q-2*t), mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  rw [max_eq_left (sub_nonneg.mpr h₂)]
  constructor <;> nlinarith

theorem delta_bound {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (u b : ℝ) :
    ‖delta2 h (sqLow c u) b‖ ≤ 2*c := by
  obtain ⟨h₁,h₂⟩ := ramp_bounds (mul_pos hc hh) (u-c*b)
  rw [delta_formula hc hh, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h₁ (by positivity))]
  exact (div_le_iff₀ (by positivity : 0 < c*h^2)).mpr (by linarith)

theorem delta_limit {c : ℝ} (hc : 0 < c) (u b : ℝ) :
    Tendsto (fun n => delta2 (stepSize n) (sqLow c u) b) atTop
      (𝓝 (if c*b < u then 2*c else 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases hu : c*b < u
  · have he : ∀ᶠ n in atTop, stepSize n < (u-c*b)/(2*c) :=
      step_lim.eventually (gt_mem_nhds (div_pos (sub_pos.mpr hu) (by positivity)))
    filter_upwards [he] with n hn
    have hh := step_pos n
    have hx := (lt_div_iff₀ (by positivity : 0 < 2*c)).mp hn
    rw [delta_formula hc hh, if_pos hu, max_eq_left (sub_nonneg.mpr hu.le),
      max_eq_left (by nlinarith : 0 ≤ u-c*b-2*(c*stepSize n)),
      max_eq_left (by nlinarith : 0 ≤ u-c*b-c*stepSize n)]
    field_simp
    ring
  · filter_upwards with n
    have hh := step_pos n
    rw [delta_formula hc hh, if_neg hu, max_eq_right (sub_nonpos.mpr (le_of_not_gt hu)),
      max_eq_right (by nlinarith : u-c*b-2*(c*stepSize n) ≤ 0),
      max_eq_right (by nlinarith : u-c*b-c*stepSize n ≤ 0)]
    simp

end
end RefinedBMVShift
end AssembledForwardHinge

-- DifferenceSwap.lean
section AssembledDifferenceSwap

/-! Integrate the finite differences before taking any derivative.
The left side below is an integral over slopes. -/
namespace RefinedBMVShift
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

variable {ζ : Measure (ℝ × ℝ)} {J : ℝ → ℝ → ℝ}

theorem diff_integrable
    (hi : ∀ c : ℝ, 0 ≤ c → Integrable
      (fun z : ℝ × (ℝ × ℝ) => J z.1 (z.1*z.2.1+z.2.2+c)) (slopes.prod ζ))
    {h : ℝ} (hh : 0 < h) :
    Integrable (Function.uncurry (diffLine J h)) (slopes.prod ζ) := by
  have h₀ := hi 0 le_rfl
  have h₁ := hi h hh.le
  have h₂ := hi (h+h) (by positivity)
  simp only [add_zero] at h₀
  simp only [← add_assoc] at h₂
  exact (((h₂.sub h₁).div_const h).sub ((h₁.sub h₀).div_const h)).div_const h

theorem diff_integral {a b h : ℝ} (hh : 0 < h) (f : ℝ → ℝ)
    (hi : ∀ c : ℝ, 0 ≤ c → Integrable (fun s => J s (s*a+b+c)) slopes)
    (he : ∀ c : ℝ, 0 ≤ c → (∫ s, J s (s*a+b+c) ∂slopes) = f (b+c)) :
    (∫ s, diffLine J h s (a,b) ∂slopes) = delta2 h f b := by
  have h₀ := hi 0 le_rfl
  have h₁ := hi h hh.le
  have h₂ := hi (h+h) (by positivity)
  have t₀ := he 0 le_rfl
  have t₂ := he (h+h) (by positivity)
  simp only [add_zero] at h₀ t₀
  simp only [← add_assoc] at h₂ t₂
  have hi' := integral_sub ((h₂.sub h₁).div_const h) ((h₁.sub h₀).div_const h)
  simp only [Pi.sub_apply] at hi'
  simp only [diffLine, delta2, fwd]
  rw [integral_div, hi',
      integral_div, integral_div, integral_sub h₂ h₁, integral_sub h₁ h₀, t₂, he h hh.le, t₀]

def strictMass (c : ℝ → ℝ) (u : ℝ) (z : ℝ × ℝ) :=
  if c z.1*z.2 < u then 2*c z.1 else 0

theorem hinge_limit {c : ℝ → ℝ} (hm : Measurable c) (hp : ∀ a, 0 < c a)
    (hi : Integrable (fun z => c z.1) ζ) (u : ℝ) :
    Tendsto (fun n => ∫ z, delta2 (stepSize n) (sqLow (c z.1) u) z.2 ∂ζ)
      atTop (𝓝 (∫ z, strictMass c u z ∂ζ)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => 2*c z.1) ?_ (hi.const_mul _) ?_ ?_
  · intro n
    unfold delta2 fwd sqLow
    fun_prop
  · exact fun n => Eventually.of_forall fun _ => delta_bound (hp _) (step_pos n) u _
  · exact Eventually.of_forall fun _ => delta_limit (hp _) u _

end
end RefinedBMVShift
end AssembledDifferenceSwap

-- BetaTransfer.lean
section AssembledBetaTransfer

/-! The scalar-to-matrix step from a smooth projection. There is no
projection assumption for hinges or for the beta kernel. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter Real
noncomputable section
variable {p u l R : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
  {ζ : Measure (ℝ × ℝ)} [IsFiniteMeasure ζ]

theorem factor_int (p : ℝ) (hl : 0 < l) (hb : boxSupport ζ l R) :
    Integrable (fun z => factor p z.1) ζ := by
  have hc : ContinuousOn (fun z : ℝ × ℝ => factor p z.1) (Icc l R ×ˢ Icc l R) := by
    unfold factor
    have ht := (continuous_fst (Y := ℝ) (X := ℝ)).continuousOn (s := Icc l R ×ˢ Icc l R)
    exact continuous_exp.comp_continuousOn (continuousOn_const.mul
      (ht.log (fun _ hz => (hl.trans_le hz.1.1).ne')))
  have hi := hc.integrableOn_compact (μ := ζ) (isCompact_Icc.prod isCompact_Icc)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ z ∂ζ, z ∈ Icc l R ×ˢ Icc l R from hb)] at hi

private theorem betaJ_ray (hp : -1 < p) (h : BinLaw (1+p) ν) (hu : 0 ≤ u)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun s => betaJ ν p u s (s*a+b)) slopes ∧
    (∫ s, betaJ ν p u s (s*a+b) ∂slopes) = sqLow (factor p a) u b := by
  refine ⟨(outer_integrable (by linarith : 0 < 1+p) h hu (e := fun s => s*a+b)
    (by fun_prop) ⟨a,b,ha,hb,fun _ _ => le_rfl⟩).const_mul _, ?_⟩
  rcases hu.eq_or_lt with he|he
  · subst u
    have hc : 0 ≤ factor p a*b := mul_nonneg (exp_pos _).le hb.le
    simp [betaJ, betaKernel, sqLow, max_eq_right (neg_nonpos.mpr hc)]
  · have hc : factor p a = a^(1+p) := by rw [factor, rpow_def_of_pos ha, mul_comm]
    rw [hc]
    exact square_hinge (by linarith : 0 < 1+p) h ha hb he

variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {e : ℝ → ι → ℝ}

theorem smooth_trace (hp : -1 < p) (h : BinLaw (1+p) ν) (hu : 0 ≤ u)
    (hl : 0 < l) (hb : boxSupport ζ l R) (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < b i)
    (proj : ∀ s, 0 < s → SmoothLine ζ s (e s) (fun i => s*a i+b i))
    (he : Integrable (lineSum (betaJ ν p u) e) slopes) :
    lo (betaKernel ν (1+p)) e u = (∑ i, lowerTest p u (a i,b i)) +
      ∫ z, strictMass (factor p) u z ∂ζ := by
  let J := betaJ ν p u
  let d := fun s i => s*a i+b i
  have hdi (i : ι) := (betaJ_ray hp h hu (ha i) (hd i)).1
  have hds : Integrable (lineSum J d) slopes := integrable_finsetSum _ (fun i _ => hdi i)
  have hei : (∫ s, lineSum J d s ∂slopes) = ∑ i, lowerTest p u (a i,b i) := by
    unfold lineSum J d
    rw [integral_finsetSum _ (fun i _ => hdi i)]
    exact Finset.sum_congr rfl fun i _ => (betaJ_ray hp h hu (ha i) (hd i)).2
  have hint (n : ℕ) : Integrable (Function.uncurry (diffLine J (stepSize n))) (slopes.prod ζ) :=
    diff_integrable (fun _ hc => shifted_integrable hp h hu hl hb hc) (step_pos n)
  have h₁ := smooth_limit proj (fun _ => betaJ_cont hp h u) (fun _ => betaJ_anti hp h u)
    (fun s _ => betaJ_pos ν hp u s) he hds step_pos step_lim hint
  have h₂ := hinge_limit (by unfold factor; fun_prop : Measurable (factor p))
    (fun x => exp_pos _) (factor_int p hl hb) u
  have heq (n : ℕ) : (∫ s, ∫ z, diffLine J (stepSize n) s z ∂ζ ∂slopes) =
      ∫ z, delta2 (stepSize n) (sqLow (factor p z.1) u) z.2 ∂ζ := by
    rw [integral_integral_swap (hint n)]
    apply integral_congr_ae
    filter_upwards [hb] with z hz
    have ha' := hl.trans_le hz.1.1
    have hb' := hl.trans_le hz.2.1
    apply diff_integral (step_pos n)
    · intro c hc
      simp only [add_assoc]
      exact (betaJ_ray hp h hu ha' (by positivity : 0 < z.2+c)).1
    · intro c hc
      simp only [add_assoc]
      exact (betaJ_ray hp h hu ha' (by positivity : 0 < z.2+c)).2
  have ht := tendsto_nhds_unique (h₁.congr' (Eventually.of_forall heq)) h₂
  rw [hei] at ht
  exact (sub_eq_iff_eq_add'.mp ht)

end
end RefinedBMVShift
end AssembledBetaTransfer

-- SmoothPlanar.lean
section AssembledSmoothPlanar

/-! The only geometric input. No binomial, hinge, word, or continuity
extension is part of this hypothesis. -/
namespace RefinedBMVShift
open MeasureTheory Set Real
noncomputable section
variable {d : ℕ} {U : Rotation d} {p : ℝ} {x V : Fin d → ℝ}

structure SmoothPlanar (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) where
  l : ℝ
  R : ℝ
  lower : 0 < l
  b : Fin d → ℝ
  fst : ∀ i, exp (x i) ∈ Icc l R
  snd : ∀ i, b i ∈ Icc l R
  ζ : Measure (ℝ × ℝ)
  finite : IsFiniteMeasure ζ
  box : boxSupport ζ l R
  lines : ∀ s : ℝ, SmoothLine ζ s (orderedPencil U p x V s) (fun i => s*exp (x i)+b i)

attribute [instance] SmoothPlanar.finite

def SmoothProjections (d : ℕ) : Prop :=
  ∀ (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ), (∀ i, 0 < V i) →
    Nonempty (SmoothPlanar U p x V)

namespace SmoothPlanar
variable (D : SmoothPlanar U p x V)

theorem b_pos (i : Fin d) : 0 < D.b i := D.lower.trans_le (D.snd i).1

theorem int_box {f : Tests} (hf : ContinuousOn f (Icc D.l D.R ×ˢ Icc D.l D.R)) :
    Integrable f D.ζ := by
  have hi := hf.integrableOn_compact (μ := D.ζ) (isCompact_Icc.prod isCompact_Icc)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
    (show ∀ᵐ z ∂D.ζ, z ∈ Icc D.l D.R ×ˢ Icc D.l D.R from D.box)] at hi

private theorem partial_deriv (t : ℝ) :
    ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ (f : ℝ → ℝ) (v : ℝ), HasDerivAt f v t → L f = v := by
  let S : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {f | DifferentiableAt ℝ f t}
      zero_mem' := differentiableAt_const _
      add_mem' := fun hf hg => DifferentiableAt.add hf hg
      smul_mem' := fun c _ hf => DifferentiableAt.const_mul hf c }
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := fun f => deriv f.val t
      map_add' := fun f g => deriv_add f.property g.property
      map_smul' := fun c f => deriv_const_mul c f.property }
  obtain ⟨A,hA⟩ := L.exists_extend
  exact ⟨A,fun f v hf => (LinearMap.congr_fun hA ⟨f,hf.differentiableAt⟩).trans hf.deriv⟩

private theorem partial_integral (μ : Measure (ℝ × ℝ)) :
    ∃ L : Functional, ∀ f : Tests, Integrable f μ → L f = ∫ z, f z ∂μ := by
  let S : Submodule ℝ Tests :=
    { carrier := {f | Integrable f μ}
      zero_mem' := integrable_zero _ _ _
      add_mem' := fun hf hg => Integrable.add hf hg
      smul_mem' := fun c _ hf => Integrable.const_mul hf c }
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ z, f.val z ∂μ
      map_add' := fun f g => integral_add f.property g.property
      map_smul' := fun c f => integral_const_mul c f.val }
  obtain ⟨A,hA⟩ := L.exists_extend
  exact ⟨A,fun f hf => LinearMap.congr_fun hA ⟨f,hf⟩⟩

def jet (f : Tests) : Tests := fun z =>
  (partial_deriv z.2).choose (fun t => (partial_deriv t).choose (fun b => f (z.1,b)))

def W : Functional where
  toFun f := (∑ i, f (exp (x i),D.b i)) + (partial_integral D.ζ).choose (jet f)
  map_add' f g := by
    have he : jet (f+g) = jet f + jet g := by
      funext z
      unfold jet
      simp only [Pi.add_apply]
      simp_rw [← Pi.add_def, map_add, ← Pi.add_def, map_add]
    simp only [he, map_add, Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    have he : jet (c • f) = c • jet f := by
      funext z
      unfold jet
      simp only [Pi.smul_apply]
      simp_rw [← Pi.smul_def, map_smul, ← Pi.smul_def, map_smul]
    simp only [he, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_add]

theorem evaluate (f g j : Tests) (h₁ : ∀ a b, HasDerivAt (fun t => f (a,t)) (g (a,b)) b)
    (h₂ : ∀ a b, HasDerivAt (fun t => g (a,t)) (j (a,b)) b)
    (hi : Integrable j D.ζ) :
    D.W f = (∑ i, f (exp (x i),D.b i)) + ∫ z, j z ∂D.ζ := by
  have he : jet f = j := by
    funext z
    unfold jet
    simp_rw [show ∀ t, (partial_deriv t).choose (fun b => f (z.1,b)) = g (z.1,t) from
      fun t => (partial_deriv t).choose_spec _ _ (h₁ _ t)]
    exact (partial_deriv z.2).choose_spec _ _ (h₂ _ _)
  change _ + (partial_integral D.ζ).choose (jet f) = _
  rw [he, (partial_integral D.ζ).choose_spec j hi]

end SmoothPlanar
end
end RefinedBMVShift
end AssembledSmoothPlanar

-- PolynomialProjection.lean
section AssembledPolynomialProjection

/-! The remaining geometric statement can be posed with powers alone.
Put the Taylor remainders of the pinching lines on the measure side.
Both resulting functionals are positive, so moment uniqueness applies. -/
namespace RefinedBMVShift
open MeasureTheory Set Real
noncomputable section
variable {ι : Type} [Fintype ι] {e a : ι → ℝ} {s : ℝ} {ζ : Measure (ℝ × ℝ)}

structure PowerLine (ζ : Measure (ℝ × ℝ)) (s : ℝ) (e a : ι → ℝ) : Prop where
  trace : ∑ i, e i = ∑ i, a i
  moments : ∀ n : ℕ, ((n:ℝ)+2)*((n:ℝ)+1)*(∫ z, (s*z.1+z.2)^n ∂ζ) =
    (∑ i, e i^(n+2)) - ∑ i, a i^(n+2)

private theorem cancel_affine (he : ∑ i, e i = ∑ i, a i) (f : ℝ → ℝ) (l c b : ℝ) :
    (∑ i, (f (e i) - (c+(e i-l)*b))) - (∑ i, (f (a i) - (c+(a i-l)*b))) =
      (∑ i, f (e i)) - ∑ i, f (a i) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [he]
  ring

private theorem plane_pos [IsFiniteMeasure ζ] {l h : ℝ}
    (hs : ∀ᵐ z ∂ζ, s*z.1+z.2 ∈ Icc l h) :
    IntervalPositive (Icc l h) (fun f => ∫ z, f (s*z.1+z.2) ∂ζ) := by
  let w := fun z : ℝ × ℝ => s*z.1+z.2
  have hw : Measurable w := by unfold w; fun_prop
  have hi (f : ℝ → ℝ) (hf : ContinuousOn f (Icc l h)) : Integrable (fun z => f (s*z.1+z.2)) ζ := by
    have hh := hf.integrableOn_Icc (μ := ζ.map w)
    have hm : ∀ᵐ t ∂ζ.map w, t ∈ Icc l h := (ae_map_iff hw.aemeasurable measurableSet_Icc).mpr hs
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hh
    exact hh.comp_measurable hw
  exact ⟨fun f g hf hg => integral_add (hi f hf) (hi g hg),
    fun c f _ => integral_const_mul c _, fun f g hf hg hfg =>
      integral_mono_ae (hi f hf) (hi g hg) (hs.mono (fun z hz => hfg _ hz))⟩

theorem PowerLine.smooth [IsFiniteMeasure ζ] (P : PowerLine ζ s e a) {l h : ℝ}
    (he : ∀ i, e i ∈ Icc l h) (ha : ∀ i, a i ∈ Icc l h)
    (hs : ∀ᵐ z ∂ζ, s*z.1+z.2 ∈ Icc l h) : SmoothLine ζ s e a := by
  intro f g j hf hg hj
  have hm (n : ℕ) : (∫ z, (s*z.1+z.2)^n ∂ζ) + (∑ i, remAt l (a i) (fun t => t^n)) =
      ∑ i, remAt l (e i) (fun t => t^n) := by
    rw [← eq_sub_iff_add_eq]
    apply mul_left_cancel₀ (by positivity : ((n:ℝ)+2)*((n:ℝ)+1) ≠ 0)
    rw [P.moments n, mul_sub, Finset.mul_sum, Finset.mul_sum]
    simp_rw [rem_pow]
    exact (cancel_affine P.trace (fun t => t^(n+2)) l _ _).symm
  have hq := moment_unique (interval_pos_add (plane_pos hs) (rem_sum_pos ha))
    (rem_sum_pos he) hm j hj.continuousOn
  rw [← eq_sub_iff_add_eq] at hq
  simp_rw [taylor_line hf hg hj] at hq
  exact hq.trans (cancel_affine P.trace f l _ _)

theorem line_interval {l R : ℝ} (hb : boxSupport ζ l R) (s : ℝ) (e a : ι → ℝ) :
    ∃ c d : ℝ, (∀ i, e i ∈ Icc c d) ∧ (∀ i, a i ∈ Icc c d) ∧
      ∀ᵐ z ∂ζ, s*z.1+z.2 ∈ Icc c d := by
  let w := fun z : ℝ × ℝ => s*z.1+z.2
  have hw : Continuous w := by unfold w; fun_prop
  have hc := ((finite_range e).isCompact.union (finite_range a).isCompact).union
    ((show IsCompact (Icc l R ×ˢ Icc l R) from isCompact_Icc.prod isCompact_Icc).image hw)
  obtain ⟨c,hl⟩ := hc.bddBelow
  obtain ⟨d,hd⟩ := hc.bddAbove
  refine ⟨c,d,fun i => ?_,fun i => ?_,hb.mono (fun z hz => ?_)⟩
  · exact ⟨hl (Or.inl (Or.inl (mem_range_self i))),hd (Or.inl (Or.inl (mem_range_self i)))⟩
  · exact ⟨hl (Or.inl (Or.inr (mem_range_self i))),hd (Or.inl (Or.inr (mem_range_self i)))⟩
  · exact ⟨hl (Or.inr (mem_image_of_mem w hz)),hd (Or.inr (mem_image_of_mem w hz))⟩

end
end RefinedBMVShift
end AssembledPolynomialProjection

-- WeightedLayers.lean
section AssembledWeightedLayers

/-! Integrate the strict complement of the second derivative. The measure
on the plane is arbitrary, so atoms at a threshold are allowed. -/
namespace RefinedBMVShift
open MeasureTheory Set Real
noncomputable section

variable {ζ : Measure (ℝ × ℝ)} [IsFiniteMeasure ζ] {p l R : ℝ}

def bulk (ζ : Measure (ℝ × ℝ)) (p u : ℝ) :=
  ∫ z, (if u ≤ threshold p z then 2*factor p z.1 else 0) ∂ζ

theorem bulk_int (hl : 0 < l) (hb : boxSupport ζ l R) (p u : ℝ) :
    Integrable (fun z => if u ≤ threshold p z then 2*factor p z.1 else 0) ζ := by
  exact ((factor_int p hl hb).const_mul (2:ℝ)).indicator
    (measurableSet_le measurable_const (threshold_measurable p))

theorem bulk_anti (hl : 0 < l) (hb : boxSupport ζ l R) (p : ℝ) : Antitone (bulk ζ p) := by
  intro u v huv
  apply integral_mono (bulk_int hl hb p v) (bulk_int hl hb p u)
  intro z
  simp only
  have hf : 0 < factor p z.1 := exp_pos _
  split_ifs <;> linarith

theorem bulk_split (hl : 0 < l) (hb : boxSupport ζ l R) (p u : ℝ) :
    bulk ζ p u + (∫ z, strictMass (factor p) u z ∂ζ) = 2 * ∫ z, factor p z.1 ∂ζ := by
  have hi : Integrable (strictMass (factor p) u) ζ :=
    ((factor_int p hl hb).const_mul (2:ℝ)).indicator
      (measurableSet_lt (threshold_measurable p) measurable_const)
  rw [bulk, ← integral_add (bulk_int hl hb p u) hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold strictMass threshold
  split_ifs <;> linarith

private theorem bulk_swap (hl : 0 < l) (hb : boxSupport ζ l R) {T : ℝ} (ht : 0 ≤ T)
    (hs : ∀ᵐ z ∂ζ, threshold p z ∈ Icc 0 T) (d : ℕ) :
    (∫ u in (0:ℝ)..T, u^d * bulk ζ p u) =
    (2 * ∫ z, factor p z.1 * threshold p z^(d+1) ∂ζ)/(d+1:ℝ) := by
  let ν := volume.restrict (Ioc (0:ℝ) T)
  let F := fun (u : ℝ) (z : ℝ × ℝ) => if u ≤ threshold p z then u^d*(2*factor p z.1) else 0
  have hi : Integrable (Function.uncurry F) (ν.prod ζ) := by
    have h₁ : Integrable (fun u : ℝ => u^d) ν := ((continuous_pow d).intervalIntegrable 0 T).1
    exact (h₁.mul_prod ((factor_int p hl hb).const_mul (2:ℝ))).indicator
      (measurableSet_le measurable_fst ((threshold_measurable p).comp measurable_snd))
  have h₁ (u : ℝ) : u^d * bulk ζ p u = ∫ z, F u z ∂ζ := by
    rw [bulk, ← integral_const_mul]
    simp only [F, mul_ite, mul_zero]
  have h₂ (z : ℝ × ℝ) (hz : threshold p z ∈ Icc 0 T) :
      (∫ u, F u z ∂ν) = 2*(factor p z.1 * threshold p z^(d+1))/(d+1:ℝ) := by
    have he : (fun u => F u z) = (Iic (threshold p z)).indicator (fun u => u^d*(2*factor p z.1)) := by
      ext; simp [F, Set.indicator]
    rw [he, integral_indicator measurableSet_Iic]
    unfold ν
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le hz.2, integral_mul_const,
        ← intervalIntegral.integral_of_le hz.1, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    ring
  rw [intervalIntegral.integral_of_le ht]
  simp_rw [h₁]
  rw [integral_integral_swap hi, ← integral_const_mul, ← integral_div]
  exact integral_congr_ae (hs.mono fun z hz => h₂ z hz)

theorem bulk_layer (hl : 0 < l) (hb : boxSupport ζ l R) {T : ℝ} (ht : 0 ≤ T)
    (hs : ∀ᵐ z ∂ζ, threshold p z ∈ Icc 0 T) (m : ℕ) (hm : 2 ≤ m) :
    layer m T (bulk ζ p) = (m:ℝ)*(m-1:ℝ) * ∫ z, factor p z.1 * threshold p z^(m-2) ∂ζ := by
  unfold layer
  split
  · next h =>
    subst m
    have h₀ : bulk ζ p 0 = 2 * ∫ z, factor p z.1 ∂ζ := by
      rw [bulk, ← integral_const_mul]
      exact integral_congr_ae (hs.mono fun z hz => if_pos hz.1)
    norm_num [h₀]
  · next h =>
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
    rw [show m = d+3 by omega, Nat.add_sub_cancel, bulk_swap hl hb ht hs,
        show d+3-2 = d+1 by omega]
    push_cast
    field_simp
    ring

end
end RefinedBMVShift
end AssembledWeightedLayers

-- ProjectionReduction.lean
section AssembledProjectionReduction

/-! The remaining inputs are an ordinary positive projection including its
measure, and the integral for the lower test. There is no quadratic rule
in this interface. The change of basis at the base input is proved here. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Real MeasureTheory Set
noncomputable section
variable {d : ℕ} {H K : CMatrix d} {p : ℝ}

theorem frame_projection (F : Frame H K p) {W : Functional}
    (hw : PositiveProjection W F.x (secondMatrix F.U p F.x (fun i => exp (F.y i)))) :
    projects W (NormedSpace.exp H) (NormedSpace.exp K) := by
  intro t n
  rw [hw.lines.projects_base]
  let g := Unitary.conjStarAlgAut ℝ (CMatrix d) (star F.V)
  have he (M : CMatrix d) : g M = star (F.V : CMatrix d) * M * (F.V : CMatrix d) :=
    Unitary.conjStarAlgAut_star_apply _ _
  have ha : g (NormedSpace.exp H) = firstMatrix F.x := by
    rw [he]
    simpa [firstMatrix] using F.basis 1
  have hb : g (NormedSpace.exp K) = secondMatrix F.U p F.x (fun i => exp (F.y i)) := by
    rw [he]
    exact F.product
  rw [← ha, ← hb, ← map_smul, ← map_add, ← map_pow, he, Matrix.trace_mul_cycle,
    show (F.V : CMatrix d) * star (F.V : CMatrix d) = 1 from F.V.property.2, Matrix.one_mul]

structure ProjectionInputs (F : Frame H K p) where
  R : ℝ
  radius : 0 ≤ R
  bound : ∀ i, exp (F.y i) ≤ R
  kernel : LowerKernel (Fin d)
  W : (Fin d → ℝ) → Functional
  σ : (Fin d → ℝ) → Measure (ℝ × ℝ)
  finite : ∀ V, IsFiniteMeasure (σ V)
  support : ∀ᵐ z ∂(σ (fun i => exp (F.y i))), threshold p z ∈ Icc 0 R
  positive : ∀ᵐ z ∂(σ (fun i => exp (F.y i))), 0 < z.1
  monomial : ∀ (j k : ℕ), 2 ≤ k →
    W (fun i => exp (F.y i)) (mon j k) = (k:ℝ)*((k:ℝ)-1)/2 *
      ∫ z, z.1^j * z.2^(k-2) / factor p z.1 ∂(σ (fun i => exp (F.y i)))
  ordinary : ∀ V, (∀ i, 0 < V i) → V ≤ (fun i => exp (F.y i)) →
    PositiveProjection (W V) F.x (secondMatrix F.U p F.x V)
  tests : ∀ (u : ℝ) (V : Fin d → ℝ), 0 ≤ u → u ≤ R → (∀ i, 0 < V i) →
    V ≤ (fun i => exp (F.y i)) →
    W V (upperTest p u) = (σ V).real (threshold p ⁻¹' Ici u) ∧
    W V (lowerTest p u) = lo kernel.K (kernel.pencil V) u

def ProjectionInputs.toPlanar {F : Frame H K p} (D : ProjectionInputs F) : PlanarInputs F where
  R := D.R
  radius := D.radius
  bound := D.bound
  kernel := D.kernel
  W := D.W
  σ := D.σ
  finite := D.finite
  support := D.support
  base := ⟨frame_projection F (D.ordinary _ (fun i => exp_pos (F.y i)) le_rfl),
    D.positive, D.monomial⟩
  tests u V hu hr hv h := by
    obtain ⟨up,lo⟩ := D.tests u V hu hr hv h
    exact ⟨up,lo,projected_quadratic (D.ordinary V hv h)⟩

def ProjectionExistence (d : ℕ) : Prop :=
  ∀ (H K : CMatrix d), H.IsHermitian → K.IsHermitian →
    ∀ (p : ℝ), -1 < p → p ≤ 1 → ∀ F : Frame H K p, Nonempty (ProjectionInputs F)

theorem planar_of_projection (h : ProjectionExistence d) : PlanarExistence d := by
  intro H K hH hK p hp hp' F
  exact (h H K hH hK p hp hp' F).map ProjectionInputs.toPlanar

theorem general_of_projection (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian) (h : ProjectionExistence d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_planar d n m hd hn hm H K hH hK (planar_of_projection h)

end
end RefinedBMVShift
end AssembledProjectionReduction

-- SmoothSplit.lean
section AssembledSmoothSplit

/-! The exact quadratic split at the original and clipped matrices. -/
namespace RefinedBMVShift.SmoothPlanar
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Set Real
noncomputable section
variable {d : ℕ} {U : Rotation d} {p : ℝ} {x V : Fin d → ℝ}
  (D : SmoothPlanar U p x V)

def atoms (u : ℝ) := ∑ i, upperTest p u (exp (x i),D.b i)
def upper (u : ℝ) := D.atoms u + bulk D.ζ p u

theorem atoms_cont : Continuous D.atoms := by
  unfold atoms upperTest
  fun_prop

theorem upper_int (T : ℝ) : IntervalIntegrable D.upper volume 0 T :=
  (D.atoms_cont.intervalIntegrable 0 T).add (bulk_anti D.lower D.box p).intervalIntegrable

theorem upper_pos (u : ℝ) : 0 ≤ D.upper u := by
  apply add_nonneg
  · exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (exp_pos _).le
  · apply integral_nonneg
    intro z
    simp only [Pi.zero_apply]
    split
    · exact mul_nonneg (by norm_num) (exp_pos _).le
    · exact le_rfl

theorem square_eval (u : ℝ) : D.W (squareTest p u) =
    (∑ i, squareTest p u (exp (x i),D.b i)) + 2 * ∫ z, factor p z.1 ∂D.ζ := by
  let g : Tests := fun z => 2*(factor p z.1*z.2-u)
  let j : Tests := fun z => 2*factor p z.1
  have hd (a b : ℝ) : HasDerivAt (fun t => factor p a*t-u) (factor p a) b := by
    simpa using (((hasDerivAt_id' b).const_mul (factor p a)).sub_const u)
  have h₁ (a b : ℝ) : HasDerivAt (fun t => squareTest p u (a,t)) (g (a,b)) b := by
    have hf : 0 < factor p a := exp_pos _
    have he := ((hd a b).pow 2).div_const (factor p a)
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_div_cancel_right₀ _ hf.ne'] at he
    exact he
  have h₂ (a b : ℝ) : HasDerivAt (fun t => g (a,t)) (j (a,b)) b := (hd a b).const_mul _
  rw [D.evaluate _ g j h₁ h₂ ((factor_int p D.lower D.box).const_mul 2)]
  unfold j
  rw [integral_const_mul]

theorem split_exact {ν : Measure ℝ} [IsFiniteMeasure ν] (hp : -1 < p) (h : BinLaw (1+p) ν)
    (hv : ∀ i, 0 < V i) (hw : PositiveProjection D.W x (secondMatrix U p x V))
    {u : ℝ} (hu : 0 ≤ u) :
    D.upper u + lo (betaKernel ν (1+p)) (orderedPencil U p x V) u =
    entryForm (U : CMatrix d) (L p x) (fun i => V i-u) := by
  have hi : Integrable (lineSum (betaJ ν p u) (orderedPencil U p x V)) slopes :=
    (betaLower U x hp h).outerInt u V hu hv
  have he := smooth_trace hp h hu D.lower D.box (fun i => exp_pos (x i)) D.b_pos
    (fun s _ => D.lines s) hi
  rw [he, ← quadratic_test U p hp x V D.W (projected_quadratic hw), D.square_eval,
    upper, atoms, ← test_split, add_add_add_comm, bulk_split D.lower D.box]
  simp only [Pi.add_apply, Finset.sum_add_distrib]

end
end RefinedBMVShift.SmoothPlanar
end AssembledSmoothSplit

-- SmoothPowers.lean
section AssembledSmoothPowers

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

end SmoothPlanar
end
end RefinedBMVShift
end AssembledSmoothPowers

-- AtomLayers.lean
section AssembledAtomLayers

/-! The atomic term uses the diagonal case of the two-point layer integral. -/
namespace RefinedBMVShift
open MeasureTheory Set Real
noncomputable section

theorem threshold_power (n m : ℕ) (hm : 2 ≤ m) (z : ℝ × ℝ) (hz : 0 < z.1) :
    factor (offset n m) z.1 * threshold (offset n m) z^(m-2) = z.1^n * z.2^(m-2) := by
  have h₂ : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ : (0:ℝ) < (m:ℝ)-1 := by linarith
  rw [threshold, mul_pow, ← mul_assoc]
  congr 1
  unfold factor
  rw [← exp_nat_mul, ← exp_add]
  have hx : (1+offset n m)*log z.1 + (↑(m-2 : ℕ) : ℝ) * ((1+offset n m)*log z.1) =
      (n:ℝ)*log z.1 := by
    rw [Nat.cast_sub hm]
    unfold offset
    push_cast
    field_simp
    ring
  rw [hx, exp_nat_mul, exp_log hz]

theorem layer_atom (n m : ℕ) (hm : 2 ≤ m) (z : ℝ × ℝ) (ha : 0 < z.1) (hb : 0 < z.2)
    {T : ℝ} (ht : threshold (offset n m) z ≤ T) :
    layer m T (fun u => upperTest (offset n m) u z) = z.1^n*z.2^m := by
  let p := offset n m
  let t := threshold p z
  have hf : 0 < factor p z.1 := exp_pos _
  have hp : 0 < t := mul_pos hf hb
  have he : (fun u => upperTest p u z) = fun u => (1/factor p z.1)*clippedPair t t u := by
    funext u
    change (max (t-u) 0)^2 / factor p z.1 = _
    unfold clippedPair
    rcases le_total u t with h|h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  have hq := pair_integral m hm T (log t) (log t) (by rwa [exp_log hp]) (by rwa [exp_log hp])
  rw [exp_log hp, max_self, min_self, pairMoment,
    show ((m:ℝ)-1)*log t + log t = m*log t by ring, exp_nat_mul, exp_log hp] at hq
  change layer m T (fun u => upperTest p u z) = _
  rw [he, layer_const, hq]
  have hx : t^(m-2)*t^2=t^m := by rw [← pow_add, Nat.sub_add_cancel hm]
  have hh := threshold_power n m hm z ha
  change factor p z.1*t^(m-2) = _ at hh
  calc
    _ = (1/factor p z.1) * (t^(m-2)*t^2) := by rw [hx]; ring
    _ = factor p z.1*t^(m-2)*z.2^2 := by
      have et : t^2 = factor p z.1^2*z.2^2 := mul_pow _ _ _
      rw [et]
      field_simp
    _ = _ := by rw [hh, mul_assoc, ← pow_add, Nat.sub_add_cancel hm]

theorem layer_add_parts (m : ℕ) (T : ℝ) {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T)
    (hg : IntervalIntegrable g volume 0 T) :
    layer m T (fun u => f u+g u) = layer m T f + layer m T g := by
  unfold layer
  split
  · rfl
  simp_rw [mul_add (_^(m-3))]
  have hc : Continuous (fun u : ℝ => u^(m-3)) := by fun_prop
  rw [intervalIntegral.integral_add (hf.continuousOn_mul hc.continuousOn)
    (hg.continuousOn_mul hc.continuousOn), mul_add]

end
end RefinedBMVShift
end AssembledAtomLayers

-- SmoothLayer.lean
section AssembledSmoothLayer

/-! Recover the word at the base input and choose a common layer cutoff. -/
namespace RefinedBMVShift.SmoothPlanar
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Set Real
noncomputable section
variable {d : ℕ} {U : Rotation d} {p : ℝ} {x V : Fin d → ℝ}

theorem cutoff (D : SmoothPlanar U p x V) (y : Fin d → ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ (∀ i, exp (y i) ≤ T) ∧
    ∀ z ∈ Icc D.l D.R ×ˢ Icc D.l D.R, threshold p z ∈ Icc 0 T := by
  have hc : ContinuousOn (threshold p) (Icc D.l D.R ×ˢ Icc D.l D.R) := by
    unfold threshold factor
    have ht := (continuous_fst (Y := ℝ) (X := ℝ)).continuousOn (s := Icc D.l D.R ×ˢ Icc D.l D.R)
    exact (continuous_exp.comp_continuousOn (continuousOn_const.mul
      (ht.log (fun _ hz => (D.lower.trans_le hz.1.1).ne')))).mul continuous_snd.continuousOn
  obtain ⟨b,hb⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hc
  obtain ⟨a,ha⟩ := (finite_range (fun i => exp (y i))).bddAbove
  refine ⟨max 0 (max a b),le_max_left _ _, fun i =>
    (ha (mem_range_self i)).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro z hz
  exact ⟨mul_nonneg (exp_pos _).le (D.lower.trans_le hz.2.1).le,
    (hb (mem_image_of_mem _ hz)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem layer_upper {n m : ℕ} (hm : 2 ≤ m) (D : SmoothPlanar U (offset n m) x V)
    {T : ℝ} (ht : 0 ≤ T)
    (hs : ∀ z ∈ Icc D.l D.R ×ˢ Icc D.l D.R, threshold (offset n m) z ∈ Icc 0 T) :
    layer m T D.upper = D.W (mon n m) := by
  let p := offset n m
  have hf : (∀ᵐ z ∂D.ζ, threshold p z ∈ Icc 0 T) := D.box.mono (fun z hz => hs z hz)
  have ha : layer m T D.atoms = ∑ i, exp (x i)^n * D.b i^m := by
    unfold atoms
    rw [layer_sum m T (fun i u => upperTest p u (exp (x i),D.b i))
      (by intro i; unfold upperTest; fun_prop)]
    exact Finset.sum_congr rfl fun i _ => layer_atom n m hm (exp (x i),D.b i)
      (exp_pos _) (D.b_pos i) (hs _ ⟨D.fst i,D.snd i⟩).2
  have hb : (∫ z, factor p z.1 * threshold p z^(m-2) ∂D.ζ) =
      ∫ z, z.1^n * z.2^(m-2) ∂D.ζ :=
    integral_congr_ae (D.box.mono fun z hz => threshold_power n m hm z (D.lower.trans_le hz.1.1))
  have hd := D.degrees m (fun t => t^n) (continuous_pow n).continuousOn
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hd
  change layer m T (fun u => D.atoms u + bulk D.ζ p u) =
    atDegree D.W m (fun t => t^n)
  rw [layer_add_parts m T (D.atoms_cont.intervalIntegrable 0 T)
    (bulk_anti D.lower D.box p).intervalIntegrable, ha, bulk_layer D.lower D.box ht hf m hm, hb, hd]

end
end RefinedBMVShift.SmoothPlanar
end AssembledSmoothLayer

-- GammaGrid.lean
section AssembledGammaGrid

/-! Gauss multiplication in ratio form from the log-convex uniqueness
argument of Bohr and Mollerup. No evaluation of the Gauss constant. -/
namespace RefinedBMVShift
open Real Set Filter
noncomputable section

def grid {k : ℕ} (i : Fin k) : ℝ := ((i.val : ℝ)+1)/k
def gammaDiff (v x : ℝ) := log (Gamma (x+v)) - log (Gamma x)

theorem grid_pos {k : ℕ} (i : Fin k) : 0 < grid i := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  unfold grid
  positivity

private def gridsum (k : ℕ) (s : ℝ) :=
  (∑ i ∈ Finset.range k, log (Gamma ((s+i)/k))) + s*log k

private theorem gridsum_convex {k : ℕ} (hk : 0 < k) :
    ConvexOn ℝ (Ioi 0) (gridsum k) := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  simp only [smul_eq_mul, gridsum, mul_add, Finset.mul_sum]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    have hi := convexOn_log_Gamma.2
      (show (x+(i:ℝ))/k ∈ Ioi (0:ℝ) from div_pos (by positivity) h)
      (show (y+(i:ℝ))/k ∈ Ioi (0:ℝ) from div_pos (by positivity) h) ha hb hab
    simp only [Function.comp_apply, smul_eq_mul] at hi
    rw [show (a*x+b*y+i)/k = a*((x+i)/k)+b*((y+i)/k) by
      field_simp
      linear_combination -(i:ℝ)*hab]
    exact hi
  · exact le_of_eq (by ring)

private theorem gridsum_step {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    gridsum k (s+1) = gridsum k s + log s := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  let f := fun i : ℕ => log (Gamma ((s+i)/k))
  have he := (Finset.sum_range_succ' f k).symm.trans (Finset.sum_range_succ f k)
  have hend : f k = log s - log k + f 0 := by
    simp only [f, Nat.cast_zero, add_zero]
    rw [add_div, div_self h.ne', Gamma_add_one (div_pos hs h).ne',
        log_mul (div_pos hs h).ne' (Gamma_pos_of_pos (div_pos hs h)).ne', log_div hs.ne' h.ne']
  have hshift : (∑ i ∈ Finset.range k, log (Gamma ((s+1+i)/k))) =
      ∑ i ∈ Finset.range k, f (i+1) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [f, Nat.cast_succ, show s+1+i=s+(i+1) by ring]
  unfold gridsum
  rw [hshift]
  change _ = ((∑ i ∈ Finset.range k, f i) + s*log k) + log s
  rw [hend] at he
  linarith

theorem gamma_grid {k : ℕ} (hk : 0 < k) {v : ℝ} (hv : 0 ≤ v) :
    (∑ i : Fin k, gammaDiff v (grid i)) =
      log (Gamma ((k:ℝ)*v+1)) - (k:ℝ)*v*log k := by
  have hx : 0 < (k:ℝ)*v+1 := by positivity
  have he := tendsto_nhds_unique
    (Real.BohrMollerup.tendsto_logGammaSeq (gridsum_convex hk) (gridsum_step hk) hx)
    (Real.BohrMollerup.tendsto_log_gamma hx)
  have h : (0:ℝ) < k := by exact_mod_cast hk
  unfold gridsum at he
  simp only [gammaDiff, grid, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i => log (Gamma (((i:ℝ)+1)/k+v))),
      Fin.sum_univ_eq_sum_range (fun i => log (Gamma (((i:ℝ)+1)/k)))]
  simp_rw [show ∀ i : ℕ, ((i:ℝ)+1)/k+v = (k*v+1+i)/k from fun i => by field_simp; ring,
    show ∀ i : ℕ, (i:ℝ)+1=1+i from fun i => add_comm _ _]
  linarith

end
end RefinedBMVShift
end AssembledGammaGrid

-- GridMatch.lean
section AssembledGridMatch

/-! Matching the uniform grid of size N+L to the sorted union of the
grids of sizes N and L. The counting argument retains all ties. -/
namespace RefinedBMVShift
open Finset
noncomputable section

private def parts (N L : ℕ) : Fin (N+L) → ℝ :=
  fun i => Sum.elim (@grid N) (@grid L) (finSumFinEquiv.symm i)

def paired (N L : ℕ) := parts N L ∘ Tuple.sort (parts N L)

theorem paired_sum (N L : ℕ) (g : ℝ → ℝ) :
    (∑ i, g (paired N L i)) = (∑ i : Fin N, g (grid i)) + ∑ i : Fin L, g (grid i) := by
  trans ∑ i, g (parts N L i)
  · exact Equiv.sum_comp (Tuple.sort (parts N L)) (g ∘ parts N L)
  trans ∑ i : Fin N ⊕ Fin L, g (Sum.elim (@grid N) (@grid L) i)
  · exact finSumFinEquiv.symm.sum_comp (fun i => g (Sum.elim (@grid N) (@grid L) i))
  rw [Fintype.sum_sum_type]
  rfl

private theorem grid_count (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ i : Fin k, if grid i ≤ x then (1:ℝ) else 0) ≤ k*x := by
  rw [sum_boole]
  let s := univ.filter (fun i : Fin k => grid i ≤ x)
  change (s.card : ℝ) ≤ k*x
  by_cases hs : s.Nonempty
  · let i := s.max' hs
    have hsub : s ⊆ Iic i := fun _ hj => mem_Iic.mpr (le_max' s _ hj)
    have hi : grid i ≤ x := (mem_filter.mp (s.max'_mem hs)).2
    have hk := Nat.zero_lt_of_lt i.isLt
    have hc := card_le_card hsub
    rw [Fin.card_Iic] at hc
    rw [mul_comm]
    refine le_trans ?_ ((div_le_iff₀ (by positivity : (0:ℝ) < k)).mp hi)
    exact_mod_cast hc
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp only [card_empty, Nat.cast_zero]
    positivity

theorem grid_le_paired (N L : ℕ) (i : Fin (N+L)) : grid i ≤ paired N L i := by
  let x := paired N L i
  have hx : 0 < x := by
    unfold x paired
    simp only [Function.comp_apply, parts]
    cases (finSumFinEquiv (m := N) (n := L)).symm (Tuple.sort (parts N L) i) with
    | inl a => exact grid_pos a
    | inr a => exact grid_pos a
  have hsub : Iic i ⊆ univ.filter (fun j => paired N L j ≤ x) :=
    fun j hj => mem_filter.mpr ⟨mem_univ _, Tuple.monotone_sort _ (mem_Iic.mp hj)⟩
  have hc := card_le_card hsub
  rw [Fin.card_Iic] at hc
  have hk := Nat.zero_lt_of_lt i.isLt
  apply (div_le_iff₀ (by positivity : (0:ℝ) < ((N+L:ℕ):ℝ))).mpr
  calc
    _ ≤ ∑ j, if paired N L j ≤ x then (1:ℝ) else 0 := by rw [sum_boole]; exact_mod_cast hc
    _ = _ := paired_sum N L (fun y => if y ≤ x then (1:ℝ) else 0)
    _ ≤ (N:ℝ)*x + (L:ℝ)*x := add_le_add (grid_count N hx.le) (grid_count L hx.le)
    _ = _ := by rw [Nat.cast_add, mul_comm (paired N L i), add_mul]

end
end RefinedBMVShift
end AssembledGridMatch

-- BinomialScale.lean
section AssembledBinomialScale

/-! Sharp support bound and cancellation of all three Gamma grids. -/
namespace RefinedBMVShift
open Real Set
noncomputable section

def logScale (r : ℝ) := (1+r)*log (1+r)-r*log r

theorem scale_bound {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (0:ℝ) 1) :
    exp (logScale r) * bump r t ≤ 1 := by
  have h := ht.1
  have h' := sub_pos.mpr ht.2
  have hr' : 0 < 1+r := by positivity
  have ha := log_le_sub_one_of_pos (show 0 < (1+r)*t/r by positivity)
  have hb := log_le_sub_one_of_pos (show 0 < (1+r)*(1-t) by positivity)
  rw [log_div (by positivity) hr.ne', log_mul hr'.ne' h.ne'] at ha
  rw [log_mul hr'.ne' h'.ne'] at hb
  rw [bump, rpow_def_of_pos h, ← exp_log h', ← exp_add, ← exp_add, exp_le_one_iff]
  unfold logScale
  have he : r*((1+r)*t/r-1)+((1+r)*(1-t)-1)=0 := by field_simp; ring
  linarith [mul_le_mul_of_nonneg_left ha hr.le]

private theorem ratio_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logScale (a/b) = (1+a/b)*log (a+b) - (a/b)*log a - log b := by
  have he : log (1+a/b) = log (a+b)-log b := by
    rw [show 1+a/b=(a+b)/b by field_simp; ring, log_div (by positivity) hb.ne']
  rw [logScale, he, log_div ha.ne' hb.ne']
  ring

def combined (N L : ℕ) (v : ℝ) :=
  ∑ i : Fin (N+L), (gammaDiff v (grid i) - gammaDiff v (paired N L i))

theorem cancel_grid {N L : ℕ} (hN : 0 < N) (hL : 0 < L) (j : ℕ) :
    exp (j * logScale ((N:ℝ)/L) + combined N L (1/(L:ℝ)*j)) = binMoment ((N:ℝ)/L) j := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hv : 0 ≤ 1/(L:ℝ)*j := by positivity
  have he : ((N:ℝ)+L)*(1/L*j)=(1+(N:ℝ)/L)*j := by field_simp; ring
  have he' : (N:ℝ)*(1/L*j)=(N:ℝ)/L*j := by ring
  have he'' : (L:ℝ)*(1/L*j)=j := by field_simp
  rw [combined, Finset.sum_sub_distrib, paired_sum N L (gammaDiff _),
    gamma_grid (Nat.add_pos_left hN L) hv, gamma_grid hN hv, gamma_grid hL hv,
    Nat.cast_add, he, he', he'', ratio_scale hn hl]
  trans exp (log (Gamma ((1+(N:ℝ)/L)*j+1)) -
    (log (Gamma ((N:ℝ)/L*j+1))+log (Gamma ((j:ℝ)+1))))
  · congr 1
    ring
  · rw [exp_sub, exp_add, exp_log (Gamma_pos_of_pos (by positivity)),
      exp_log (Gamma_pos_of_pos (by positivity)), exp_log (Gamma_pos_of_pos (by positivity))]
    rfl

end
end RefinedBMVShift
end AssembledBinomialScale

-- BetaFactors.lean
section AssembledBetaFactors

/-! Beta factors and independent products on (0,1]. Using all nonnegative
real moments lets us take fractional powers at the end. -/
namespace RefinedBMVShift
open Real ProbabilityTheory MeasureTheory Set
noncomputable section

def unitMoments (f : ℝ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Ioc (0:ℝ) 1) ∧
    ∀ v : ℝ, 0 ≤ v → (∫ x, x^v ∂μ) = exp (f v)

theorem unit_zero : unitMoments (fun _ => 0) := by
  refine ⟨Measure.dirac 1, inferInstance, by simp, ?_⟩
  intro v hv
  simp

theorem unit_beta {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    unitMoments (fun v => gammaDiff v a - gammaDiff v b) := by
  rcases hab.eq_or_lt with he | h
  · subst b
    simpa using unit_zero
  have hp := sub_pos.mpr h
  have hb := ha.trans h
  have hs : a+(b-a) = b := by ring
  have hn : 0 < beta a (b-a) := by
    rw [beta, hs]
    exact div_pos (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hp)) (Gamma_pos_of_pos hb)
  let ρ := fun t : ℝ => t^(a-1)*(1-t)^(b-a-1) / beta a (b-a)
  let μ := (volume.restrict (Ioo (0:ℝ) 1)).withDensity (fun t => ENNReal.ofReal (ρ t))
  have hm : ∀ v : ℝ, 0 ≤ v → (∫ x, x^v ∂μ) = exp (gammaDiff v a - gammaDiff v b) := by
    intro v hv
    have ha' : 0 < a+v := by positivity
    have hb' : 0 < b+v := by positivity
    unfold μ
    rw [integral_withDensity_eq_integral_toReal_smul
        (by unfold ρ; fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    calc
      _ = ∫ t in Ioo (0:ℝ) 1, t^(a+v-1)*(1-t)^(b-a-1) / beta a (b-a) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have ht₁ := ht.1
        have ht₂ := sub_pos.mpr ht.2
        have ht₃ : 0 ≤ ρ t := by unfold ρ; positivity
        rw [ENNReal.toReal_ofReal ht₃, smul_eq_mul, show a+v-1=a-1+v by ring, rpow_add ht₁]
        unfold ρ
        ring
      _ = _ := by
        rw [integral_div, beta_real_integral ha' hp, gammaDiff, gammaDiff, exp_sub,
          exp_sub, exp_sub, exp_log (Gamma_pos_of_pos ha'), exp_log (Gamma_pos_of_pos ha),
          exp_log (Gamma_pos_of_pos hb'), exp_log (Gamma_pos_of_pos hb), beta, beta,
          hs, show a+v+(b-a)=b+v by ring]
        have hg := (Gamma_pos_of_pos hp).ne'
        have hg₁ := (Gamma_pos_of_pos ha).ne'
        have hg₂ := (Gamma_pos_of_pos hb).ne'
        have hg₃ := (Gamma_pos_of_pos hb').ne'
        field_simp
  refine ⟨μ, ?_, ?_, hm⟩
  · have hh := hm 0 le_rfl
    simp only [rpow_zero, integral_const, smul_eq_mul, mul_one, Measure.real, gammaDiff,
      add_zero, sub_self, exp_zero] at hh
    constructor
    exact lt_top_iff_ne_top.mpr (fun he => by simp [he] at hh)
  · exact ((ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))).mono
      (fun _ ht => Ioo_subset_Ioc_self ht)).filter_mono
      (withDensity_absolutelyContinuous _ (fun t => ENNReal.ofReal (ρ t))).ae_le

theorem unit_add {f g : ℝ → ℝ} (hf : unitMoments f) (hg : unitMoments g) :
    unitMoments (fun v => f v + g v) := by
  obtain ⟨A,hA,a,fa⟩ := hf
  obtain ⟨B,hB,b,fb⟩ := hg
  let P := fun z : ℝ × ℝ => z.1*z.2
  have hP : Measurable P := by unfold P; fun_prop
  have ha := (Measure.quasiMeasurePreserving_fst (ν := B)).ae a
  have hb := (Measure.quasiMeasurePreserving_snd (μ := A)).ae b
  refine ⟨(A.prod B).map P, inferInstance, ?_, ?_⟩
  · apply (ae_map_iff hP.aemeasurable measurableSet_Ioc).mpr
    filter_upwards [ha,hb] with z h₁ h₂
    exact ⟨mul_pos h₁.1 h₂.1, mul_le_one₀ h₁.2 h₂.1.le h₂.2⟩
  · intro v hv
    rw [integral_map hP.aemeasurable (by fun_prop), exp_add, ← fa v hv, ← fb v hv,
        ← integral_prod_mul (fun x => x^v) (fun x => x^v)]
    apply integral_congr_ae
    filter_upwards [ha,hb] with z h₁ h₂
    exact mul_rpow h₁.1.le h₂.1.le

theorem unit_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, unitMoments (f i)) :
    unitMoments (fun v => ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using unit_zero
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using unit_add (hf i) ih

end
end RefinedBMVShift
end AssembledBetaFactors

-- RationalLaw.lean
section AssembledRationalLaw

/-! An explicit binomial moment law for every positive rational r.
There is no coprimality condition or upper bound on r. -/
namespace RefinedBMVShift
open Real MeasureTheory Set
noncomputable section

theorem binLaw_ratio {N L : ℕ} (hN : 0 < N) (hL : 0 < L) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ BinLaw ((N:ℝ)/L) ν := by
  let r := (N:ℝ)/L
  have hr : 0 < r := by unfold r; positivity
  have h : unitMoments (combined N L) :=
    unit_sum Finset.univ (fun i v => gammaDiff v (grid i) - gammaDiff v (paired N L i))
      (fun i => unit_beta (grid_pos i) (grid_le_paired N L i))
  obtain ⟨μ,hμ,hs,hm⟩ := h
  let X := fun z : ℝ => exp (logScale r) * z^(1/(L:ℝ))
  have hX : Measurable X := by unfold X; fun_prop
  have hb : ∀ᵐ x ∂μ.map X, x ∈ Ioc (0:ℝ) (exp (logScale r)) := by
    apply (ae_map_iff hX.aemeasurable measurableSet_Ioc).mpr
    filter_upwards [hs] with z hz
    have hz' : 0 < z := hz.1
    unfold X
    exact ⟨by positivity, mul_le_of_le_one_right (exp_pos _).le
      (rpow_le_one hz'.le hz.2 (by positivity))⟩
  refine ⟨μ.map X, inferInstance, ?_, ?_⟩
  · filter_upwards [hb] with x hx
    refine ⟨hx.1, fun t ht => ?_⟩
    have hp : 0 ≤ bump r t := mul_nonneg (rpow_nonneg ht.1.le _) (sub_nonneg.mpr ht.2.le)
    exact (mul_le_mul_of_nonneg_right hx.2 hp).trans (scale_bound hr ht)
  · intro j
    rw [integral_map hX.aemeasurable (continuous_pow j).aestronglyMeasurable,
        ← cancel_grid hN hL, exp_add, exp_nat_mul, ← hm _ (by positivity), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hs] with z hz
    unfold X
    rw [mul_pow, rpow_mul_natCast hz.1.le]

end
end RefinedBMVShift
end AssembledRationalLaw

-- SmoothComparison.lean
section AssembledSmoothComparison

/-! Use the same scalar law for the clipped and the original input.
No coupling between the two planar measures is required. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Set Real
noncomputable section
variable {d : ℕ} {U : Rotation d} {p : ℝ} {x : Fin d → ℝ}
  {ν : Measure ℝ} [IsFiniteMeasure ν]

private theorem kernel_mono {ι : Type} [Fintype ι] (P : LowerKernel ι) (u : ℝ) (hu : 0 ≤ u)
    (V W : ι → ℝ) (hv : ∀ i, 0 < V i) (h : V ≤ W) :
    lo P.K (P.pencil W) u ≤ lo P.K (P.pencil V) u := by
  apply setIntegral_mono_on (P.outerInt u W hu (fun i => (hv i).trans_le (h i)))
    (P.outerInt u V hu hv) measurableSet_Ioi
  intro s hs
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact setIntegral_mono_set (P.innerInt u s _ hu hs)
    (Filter.Eventually.of_forall fun t => P.pos u s t hu hs)
    (Filter.Eventually.of_forall fun _ ht => Ioi_subset_Ioi (P.ordered V W hv h s hs i) ht)

private theorem smooth_clip (geom : SmoothProjections d) (U : Rotation d) (x y : Fin d → ℝ)
    (hp : -1 < p) (law : BinLaw (1+p) ν) (u : ℝ) (hu : 0 ≤ u) :
    lo (betaKernel ν (1+p)) (orderedPencil U p x (fun i => exp (y i))) u ≤
    entryForm (U : CMatrix d) (L p x) (negativePart y u) := by
  rcases hu.eq_or_lt with h|h
  · subst u
    have hn : negativePart y 0 = fun _ => 0 := by
      funext i
      simp [negativePart, max_eq_right (neg_nonpos.mpr (exp_pos (y i)).le)]
    simp [hn, lo, pencilSum, betaKernel, entryForm, component]
  let V := fun i => min (exp (y i)) u
  have hv : ∀ i, 0 < V i := fun i => lt_min (exp_pos _) h
  have hl : V ≤ (fun i => exp (y i)) := fun _ => min_le_left _ _
  have he : (fun i => V i-u) = fun i => -negativePart y u i := by
    funext i
    unfold V negativePart
    rcases le_total (exp (y i)) u with hi|hi
    · rw [min_eq_left hi, max_eq_left (sub_nonneg.mpr hi), neg_sub]
    · rw [min_eq_right hi, max_eq_right (sub_nonpos.mpr hi), neg_zero, sub_self]
  obtain ⟨D⟩ := geom U p x V hv
  have hq := D.split_exact hp law hv D.ordinary hu
  rw [he, entry_neg (U : CMatrix d) (L p x) (negativePart y u)] at hq
  exact (kernel_mono (betaLower U x hp law) u hu V _ hv hl).trans
    (le_of_le_of_eq (le_add_of_nonneg_left (D.upper_pos _)) hq)

theorem smooth_comparison (geom : SmoothProjections d)
    {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) {H K : CMatrix d} (F : Frame H K (offset n m)) :
    spectralForm (F.U : CMatrix d) (L (offset n m) F.x) (integrated m F.y) ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) := by
  let p := offset n m
  have he : 1+p = (n:ℝ)/((m-1:ℕ):ℝ) := by
    unfold p
    rw [offset, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    ring
  have hp : -1 < p := by
    have hl : 0 < m-1 := by omega
    have hr : 0 < 1+p := he.symm ▸ (by positivity : 0 < (n:ℝ)/((m-1:ℕ):ℝ))
    linarith
  obtain ⟨μ,hμ,law⟩ := binLaw_ratio hn (by omega : 0 < m-1)
  rw [← he] at law
  let V := fun i => exp (F.y i)
  have hv : ∀ i, 0 < V i := fun i => exp_pos _
  obtain ⟨D⟩ := geom F.U p F.x V hv
  obtain ⟨T,ht,hy,hs⟩ := D.cutoff F.y
  rw [← word_formula D.W _ _ (frame_projection F D.ordinary),
    ← SmoothPlanar.layer_upper hm D ht hs, ← integrate_rhs (F.U : CMatrix d) (L p F.x) F.y m hm T hy]
  have hc : Continuous (rhs (F.U : CMatrix d) (L p F.x) F.y) := by
    unfold rhs spectralForm clippedPair
    fun_prop
  refine layer_mono m hm T ht hc (D.upper_int T) ?_
  intro u hu _
  have hq := D.split_exact hp law hv D.ordinary hu
  have hb := smooth_clip geom F.U F.x F.y hp law u hu
  rw [rhs_diff (F.U : CMatrix d) (L p F.x) F.y u, sub_le_iff_le_add]
  exact hq.symm.trans_le (add_le_add le_rfl hb)

end
end RefinedBMVShift
end AssembledSmoothComparison

-- SmoothReduction.lean
section AssembledSmoothReduction

/-! The general and quantitative lower bounds with just the smooth
planar projection as input. See SmoothPlanar and ForwardProjection. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace
noncomputable section
variable {d : ℕ}

private theorem offset_dichotomy {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m) :
    (n < m ∧ -1 < offset n m ∧ offset n m ≤ 0) ∨
    (n = m ∧ 0 < offset n m ∧ offset n m ≤ 1 ∧ ((m:ℝ)-1)*offset n m = 1) := by
  have h₁ : (0:ℝ) < n := by exact_mod_cast hn
  have h₂ : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h₃ : (0:ℝ) < (m:ℝ)-1 := by linarith
  unfold offset
  rcases h.eq_or_lt with he|hl
  · subst n
    right
    have hp : (m:ℝ)/((m:ℝ)-1)-1 = 1/((m:ℝ)-1) := by field_simp; ring
    rw [hp]
    exact ⟨rfl, by positivity, (div_le_iff₀ h₃).mpr (by linarith),
      mul_div_cancel₀ _ h₃.ne'⟩
  · have h₄ : (n:ℝ)+1 ≤ m := by exact_mod_cast hl
    left
    exact ⟨hl, by linarith only [div_pos h₁ h₃],
      sub_nonpos.mpr ((div_le_iff₀ h₃).mpr (by linarith))⟩

/-- The quantitative product bound retains all the slack from section 6. -/
theorem quantitative_of_smooth (rep : SmoothProjections d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) := by
  have hu := rotation_relations F.U
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  refine le_trans (add_le_add (product_le_middle (alt_proved d) n m hm F) (le_refl _)) ?_
  refine le_trans ?_ (smooth_comparison rep hn hm F)
  unfold gap
  rcases offset_dichotomy hn h hm with ⟨hl,hp,hp'⟩|⟨he,hp,hp',hpm⟩
  · rw [if_pos hl]
    exact unequal_finite hu _ _ hp hp' hm' F.x F.y
  · rw [if_neg (not_lt.mpr he.ge)]
    exact equal_finite hu _ _ hp hp' hm' hpm F.x F.y

theorem ordered_of_smooth (rep : SmoothProjections d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m)
    {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    (exp (n • H + m • K)).trace.re ≤ averageTrace n m (exp H) (exp K) := by
  apply le_trans (exp_le_product (alt_proved d) hH hK n m (hn.trans_le h))
  by_cases hm : 2 ≤ m
  · obtain ⟨F⟩ := frame_exists H K hH hK (offset n m)
    refine le_trans (le_add_of_nonneg_right ?_) (quantitative_of_smooth rep hn h hm F)
    apply mul_nonneg
    · unfold gap
      split <;> positivity
    · unfold energy entryForm
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  · have hn' : n = 1 := by omega
    have hm' : m = 1 := by omega
    subst n m
    rw [product_single, single_pair]

/-- The proposed target, conditional only on the smooth planar projection theorem. -/
theorem general_of_smooth (d n m : ℕ) (_hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (rep : SmoothProjections d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) := by
  rcases le_total n m with h|h
  · exact ordered_of_smooth rep hn h hH hK
  · rw [exchange, add_comm (n • H)]
    exact ordered_of_smooth rep hm h hK hH

end
end RefinedBMVShift
end AssembledSmoothReduction

-- MomentReduction.lean
section AssembledMomentReduction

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

end
end RefinedBMVShift
end AssembledMomentReduction

-- PositiveExtension.lean
section AssembledPositiveExtension

/-! A compact moment problem in dual form. The input is just an
inequality on finite linear combinations of the prescribed functions.
Relations between those functions need no separate consistency check. -/
namespace RefinedBMVShift
open MeasureTheory Set CompactlySupported CompactlySupportedContinuousMap
noncomputable section

theorem positive_extension {X ι : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (v : ι → X → ℝ) (hv : ∀ i, Continuous (v i))
    (unit : ∃ i, ∀ x, v i x = 1) (w : ι → ℝ)
    (hp : ∀ c : ι →₀ ℝ, (∀ x, 0 ≤ ∑ i ∈ c.support, c i * v i x) →
      0 ≤ ∑ i ∈ c.support, c i * w i) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ i, (∫ x, v i x ∂μ) = w i := by
  let V : ι → C_c(X, ℝ) := fun i => ⟨⟨v i,hv i⟩, HasCompactSupport.of_compactSpace _⟩
  let A := Finsupp.linearCombination ℝ V
  let B := Finsupp.linearCombination ℝ w
  have hpos (c : ι →₀ ℝ) (h : 0 ≤ A c) : 0 ≤ B c := by
    change 0 ≤ ∑ i ∈ c.support, c i • w i
    apply hp
    intro x
    have hx : 0 ≤ A c x := h x
    change 0 ≤ (∑ i ∈ c.support, c i • V i) x at hx
    simp only [CompactlySupportedContinuousMap.sum_apply, CompactlySupportedContinuousMap.smul_apply,
      smul_eq_mul] at hx
    exact hx
  let : Module.Projective ℝ A.range := Module.Projective.of_basis (Module.Basis.ofVectorSpace ℝ A.range)
  obtain ⟨S,hS⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hsec (z : A.range) : A (S z) = z.val := congrArg Subtype.val (LinearMap.congr_fun hS z)
  have hB (c : ι →₀ ℝ) : B (S (A.rangeRestrict c)) = B c := by
    have he : A (S (A.rangeRestrict c)) = A c := hsec _
    apply le_antisymm
    · rw [← sub_nonneg, ← map_sub]
      exact hpos _ (by rw [map_sub, he, sub_self])
    · rw [← sub_nonneg, ← map_sub]
      exact hpos _ (by rw [map_sub, he, sub_self])
  let cone : PointedCone ℝ C_c(X, ℝ) :=
    { carrier := {f | 0 ≤ f}
      zero_mem' := show (0 : C_c(X, ℝ)) ≤ 0 from le_rfl
      add_mem' := by
        intro f g hf hg
        change 0 ≤ f + g
        change 0 ≤ f at hf
        change 0 ≤ g at hg
        exact add_nonneg hf hg
      smul_mem' := by
        intro r f hf
        change 0 ≤ f at hf
        change 0 ≤ (r.val : ℝ) • f
        intro x
        change 0 ≤ r.val * f x
        exact mul_nonneg r.property (hf x) }
  let P : C_c(X, ℝ) →ₗ.[ℝ] ℝ := ⟨A.range,B.comp S⟩
  have nonneg : ∀ z : P.domain, z.val ∈ cone → 0 ≤ P z :=
    fun z hz => hpos (S z) (by rw [hsec]; exact hz)
  have full : ∀ y, ∃ z : P.domain, z.val + y ∈ cone := by
    intro y
    obtain ⟨i,hi⟩ := unit
    obtain ⟨m,hm⟩ := isCompact_univ.bddBelow_image (map_continuous y).continuousOn
    refine ⟨A.rangeRestrict (Finsupp.single i (-m)), ?_⟩
    change 0 ≤ (Finsupp.linearCombination ℝ V) (Finsupp.single i (-m)) + y
    rw [Finsupp.linearCombination_single]
    intro x
    change 0 ≤ -m * v i x + y x
    rw [hi, mul_one, neg_add_eq_sub]
    exact sub_nonneg.mpr (hm (mem_image_of_mem _ (mem_univ x)))
  obtain ⟨L,hL,hl⟩ := riesz_extension cone P nonneg full
  have hm : Monotone L := by
    intro f g hfg
    rw [← sub_nonneg, ← map_sub]
    exact hl _ (sub_nonneg.mpr hfg)
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := ⟨L,hm⟩
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun i => ?_⟩
  have hi (c : ι →₀ ℝ) : L (A c) = B c := (hL (A.rangeRestrict c)).trans (hB c)
  change (∫ x, V i x ∂RealRMK.rieszMeasure Λ) = _
  rw [RealRMK.integral_rieszMeasure]
  change L (V i) = _
  simpa only [A,B,Finsupp.linearCombination_single,one_smul] using hi (Finsupp.single i 1)

end
end RefinedBMVShift
end AssembledPositiveExtension

-- AlgebraicReduction.lean
section AssembledAlgebraicReduction

/-! An algebraic alternative to the planar measure theorem. Positivity
of a finite sum of line powers must imply the corresponding sign for
the normalized trace differences. The coefficients may have either sign. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Set Matrix
noncomputable section
variable {d : ℕ}

def lineMon (q : ℝ × ℕ) (z : ℝ × ℝ) := (q.1*z.1+z.2)^q.2

def traceMoment (e a : ℝ → Fin d → ℝ) (q : ℝ × ℕ) :=
  ((∑ i, e q.1 i^(q.2+2)) - ∑ i, a q.1 i^(q.2+2)) / (((q.2:ℝ)+2)*((q.2:ℝ)+1))

def boxPositive (l R : ℝ) (e a : ℝ → Fin d → ℝ) : Prop :=
  ∀ c : (ℝ × ℕ) →₀ ℝ,
    (∀ z ∈ Icc l R ×ˢ Icc l R, 0 ≤ ∑ q ∈ c.support, c q * lineMon q z) →
    0 ≤ ∑ q ∈ c.support, c q * traceMoment e a q

theorem boxPositive_iff {l R : ℝ} {e a : ℝ → Fin d → ℝ}
    (ht : ∀ s, ∑ i, e s i = ∑ i, a s i) :
    boxPositive l R e a ↔ ∃ ζ : Measure (ℝ × ℝ), IsFiniteMeasure ζ ∧ boxSupport ζ l R ∧
      ∀ s : ℝ, PowerLine ζ s (e s) (a s) := by
  let K := Icc l R ×ˢ Icc l R
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hm (q : ℝ × ℕ) : Continuous (lineMon q) := by unfold lineMon; fun_prop
  constructor
  · intro hp
    let : CompactSpace K := isCompact_iff_compactSpace.mp hc
    let v := fun (q : ℝ × ℕ) (z : K) => lineMon q z.val
    have hv (q : ℝ × ℕ) : Continuous (v q) := (hm q).comp continuous_subtype_val
    have h₀ : ∃ q, ∀ z, v q z = 1 := ⟨(0,0),fun _ => pow_zero _⟩
    obtain ⟨μ,hμ,hvμ⟩ := positive_extension v hv h₀ (traceMoment e a)
      (fun c h => hp c (fun z hz => h ⟨z,hz⟩))
    have hval : Measurable (Subtype.val : K → ℝ × ℝ) := measurable_subtype_coe
    refine ⟨μ.map Subtype.val, inferInstance, ?_, fun s => ⟨ht s, fun n => ?_⟩⟩
    · change ∀ᵐ z ∂μ.map Subtype.val, z ∈ K
      exact (ae_map_iff hval.aemeasurable hc.measurableSet).mpr
        (Filter.Eventually.of_forall fun z => z.property)
    · have he : (∫ z, lineMon (s,n) z ∂μ.map Subtype.val) = traceMoment e a (s,n) := by
        rw [integral_map hval.aemeasurable (hm _).aestronglyMeasurable]
        exact hvμ _
      rw [mul_comm]
      exact (eq_div_iff (by positivity : ((n:ℝ)+2)*((n:ℝ)+1) ≠ 0)).mp he
  · rintro ⟨ζ,hζ,hb,P⟩ c h
    have hi (q : ℝ × ℕ) : Integrable (lineMon q) ζ := by
      have hz := (hm q).continuousOn.integrableOn_compact (μ := ζ) hc
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
        (show ∀ᵐ z ∂ζ, z ∈ K from hb)] at hz
    have he (q : ℝ × ℕ) : traceMoment e a q = ∫ z, lineMon q z ∂ζ := by
      rw [traceMoment, div_eq_iff (by positivity), mul_comm]
      exact ((P q.1).moments q.2).symm
    simp_rw [he, ← integral_const_mul]
    rw [← integral_finsetSum _ (fun q _ => (hi q).const_mul (c q))]
    exact integral_nonneg_of_ae (hb.mono fun z hz => h z hz)

def AlgebraicProjections (d : ℕ) : Prop :=
  ∀ (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ), (∀ i, 0 < V i) →
    ∃ (l R : ℝ) (b : Fin d → ℝ), 0 < l ∧
    (∀ i, Real.exp (x i) ∈ Icc l R) ∧ (∀ i, b i ∈ Icc l R) ∧
    (∀ s, ∑ i, orderedPencil U p x V s i = ∑ i, (s*Real.exp (x i)+b i)) ∧
    boxPositive l R (orderedPencil U p x V) (fun s i => s*Real.exp (x i)+b i)

theorem algebraic_iff : AlgebraicProjections d ↔ SmoothProjections d := by
  rw [← projections_iff]
  constructor
  · intro P U p x V hv
    obtain ⟨l,R,b,hl,hx,hb,ht,hp⟩ := P U p x V hv
    obtain ⟨ζ,hζ,box,lines⟩ := (boxPositive_iff ht).mp hp
    exact ⟨l,R,b,ζ,hl,hx,hb,hζ,box,lines⟩
  · intro P U p x V hv
    obtain ⟨l,R,b,ζ,hl,hx,hb,hζ,box,lines⟩ := P U p x V hv
    refine ⟨l,R,b,hl,hx,hb,fun s => (lines s).trace,?_⟩
    exact (boxPositive_iff (fun s => (lines s).trace)).mpr ⟨ζ,hζ,box,lines⟩

theorem general_of_algebraic (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (geom : AlgebraicProjections d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_smooth d n m hd hn hm H K hH hK (algebraic_iff.mp geom)

end
end RefinedBMVShift
end AssembledAlgebraicReduction

-- BernsteinPositive.lean
section AssembledBernsteinPositive

/-! Countably many scalar signs suffice for the entire positive planar
projection. The two grid limits are taken successively. -/
namespace RefinedBMVShift
open Filter Finset Set
open scoped Topology
noncomputable section
variable {l R : ℝ} {L : Functional}

theorem grid_fin {ι : Type} (s : Finset ι) (c : ι → ℝ) (f : ι → Tests)
    (h : ∀ i, gridConverges l R L (f i)) :
    gridConverges l R L (∑ i ∈ s, c i • f i) := by
  choose g hg hk using h
  refine ⟨fun n => ∑ i ∈ s, c i * g i n, ?_, ?_⟩
  · rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    exact tendsto_finsetSum s (fun i _ => (hg i).const_mul (c i))
  · intro n
    refine (tendsto_finsetSum s (fun i _ => (hk i n).const_mul (c i))).congr' ?_
    filter_upwards with m
    unfold tensorValue
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := s)]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm (s := s)]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem ridge_expansion (s : ℝ) (n : ℕ) :
    lineMon (s,n) = ∑ j ∈ range (n+1), (s^j*(n.choose j:ℝ)) • mon j (n-j) := by
  funext z
  simp only [lineMon, add_pow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mon, mul_pow]
  exact Finset.sum_congr rfl fun j _ => by ring

def boxTerm (l R : ℝ) (α β γ δ : ℕ) : Tests :=
  fun z => (z.1-l)^α*(R-z.1)^β*(z.2-l)^γ*(R-z.2)^δ

def boxSigns (l R : ℝ) (L : Functional) : Prop :=
  ∀ α β γ δ : ℕ, 0 ≤ L (boxTerm l R α β γ δ)

theorem bernWeight_pos (hl : l < R) (hs : boxSigns l R L) (n i m j : ℕ) :
    0 ≤ L (xyWeight l R n i m j) := by
  have hd := sub_pos.mpr hl
  let c := ((n.choose i : ℝ)/(R-l)^i/(R-l)^(n-i)) *
    ((m.choose j : ℝ)/(R-l)^j/(R-l)^(m-j))
  have he : xyWeight l R n i m j = c • boxTerm l R i (n-i) j (m-j) := by
    funext z
    have ht (x : ℝ) : 1-(x-l)/(R-l) = (R-x)/(R-l) := by field_simp; ring
    simp only [xyWeight, gridWeight, bern, ht, div_pow, Pi.smul_apply, smul_eq_mul, boxTerm, c]
    ring
  rw [he, map_smul, smul_eq_mul]
  exact mul_nonneg (by unfold c; positivity) (hs _ _ _ _)

theorem grid_nonneg (hl : l < R) (hs : boxSigns l R L) {f : Tests}
    (hf : gridConverges l R L f) (hp : ∀ z ∈ Icc l R ×ˢ Icc l R, 0 ≤ f z) :
    0 ≤ L f := by
  obtain ⟨g,hg,hg'⟩ := hf
  apply ge_of_tendsto hg
  filter_upwards with n
  apply ge_of_tendsto (hg' n)
  filter_upwards with m
  exact Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
    mul_nonneg (hp _ ⟨gridNode_mem hl n i hi,gridNode_mem hl m j hj⟩) (bernWeight_pos hl hs _ _ _ _)

theorem positive_of_signs {d : ℕ} {e a : ℝ → Fin d → ℝ} (hl : l < R)
    (hs : boxSigns l R L) (he : ∀ s n, L (lineMon (s,n)) = traceMoment e a (s,n)) :
    boxPositive l R e a := by
  intro c hc
  have ht (q : ℝ × ℕ) : gridConverges l R L (lineMon q) := by
    obtain ⟨s,n⟩ := q
    rw [ridge_expansion]
    exact grid_fin _ _ _ fun _ => mon_converges hl L _ _
  have hh := grid_nonneg hl hs (grid_fin c.support (fun q => c q) lineMon ht)
    (fun z hz => by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc z hz)
  rw [map_sum] at hh
  have eq (q : ℝ × ℕ) : L (lineMon q) = traceMoment e a q := he _ _
  simpa only [map_smul, smul_eq_mul, eq] using hh

end
end RefinedBMVShift
end AssembledBernsteinPositive

-- BoxDifferences.lean
section AssembledBoxDifferences

/-! Each test uses only a finite rectangle of the array of moments.
The four operations are forward differences in the two coordinates. -/
namespace RefinedBMVShift
noncomputable section
abbrev MomentArray := ℕ → ℕ → ℝ

def dx (u v : ℝ) (M : MomentArray) : MomentArray :=
  fun j k => u*M (j+1) k + v*M j k

def dy (u v : ℝ) (M : MomentArray) : MomentArray :=
  fun j k => u*M j (k+1) + v*M j k

def differenceTest (M : MomentArray) (l R : ℝ) (α β γ δ : ℕ) :=
  (dx 1 (-l))^[α] ((dx (-1) R)^[β] ((dy 1 (-l))^[γ] ((dy (-1) R)^[δ] M))) 0 0

def wordSigns (M : MomentArray) (l R : ℝ) : Prop :=
  ∀ α β γ δ : ℕ, 0 ≤ differenceTest M l R α β γ δ

def momentsOf (L : Functional) (f : Tests) : MomentArray :=
  fun j k => L (fun z => f z * mon j k z)

theorem moments_dx (L : Functional) (f : Tests) (u v : ℝ) (n : ℕ) :
    (dx u v)^[n] (momentsOf L f) =
      momentsOf L (fun z => (u*z.1+v)^n * f z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext j k
    simp only [dx, momentsOf]
    rw [← smul_eq_mul, ← smul_eq_mul v, ← map_smul, ← map_smul, ← map_add]
    congr 1
    funext z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mon,pow_succ]
    ring

theorem moments_dy (L : Functional) (f : Tests) (u v : ℝ) (n : ℕ) :
    (dy u v)^[n] (momentsOf L f) =
      momentsOf L (fun z => (u*z.2+v)^n * f z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext j k
    simp only [dy, momentsOf]
    rw [← smul_eq_mul, ← smul_eq_mul v, ← map_smul, ← map_smul, ← map_add]
    congr 1
    funext z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mon,pow_succ]
    ring

theorem difference_eq {L : Functional} {M : MomentArray} (hm : ∀ i j, L (mon i j) = M i j)
    (l R : ℝ) (α β γ δ : ℕ) :
    differenceTest M l R α β γ δ = L (boxTerm l R α β γ δ) := by
  have he : M = momentsOf L (fun _ => 1) := by
    funext j k
    simp only [momentsOf, one_mul]
    exact (hm j k).symm
  rw [differenceTest, he, moments_dy, moments_dy, moments_dx, moments_dx]
  unfold momentsOf
  congr 1
  funext z
  simp only [mon, pow_zero, boxTerm, mul_one, one_mul, neg_mul, neg_add_eq_sub, ← sub_eq_add_neg]
  ring

theorem wordSigns_iff (M : MomentArray) (l R : ℝ) :
    wordSigns M l R ↔ boxSigns l R (momentFunctional M) := by
  unfold wordSigns boxSigns
  simp_rw [difference_eq (momentFunctional_mon M)]

end
end RefinedBMVShift
end AssembledBoxDifferences

-- CutTransfer.lean
section AssembledCutTransfer

/-! Signed one-dimensional moment functions suffice. Only integrability
of the individual weighted moments is needed. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section

open MeasureTheory
variable {M : MomentArray} {Q : ℝ → ℕ → ℝ} {μ : Measure ℝ} {l R : ℝ}

def cutMatches (μ : Measure ℝ) (M : MomentArray) (Q : ℝ → ℕ → ℝ) :=
  ∀ j k, Integrable (fun t => t^j * Q t k) μ ∧ M j k = ∫ t, t^j * Q t k ∂μ

theorem combine_moments {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {p : ℝ → ℝ} (u v : ℝ) (he : ∀ t, p t = u*f t + v*g t) :
    Integrable p μ ∧ u*(∫ t, f t ∂μ)+v*(∫ t, g t ∂μ) = ∫ t, p t ∂μ := by
  rw [funext he]
  refine ⟨(hf.const_mul u).add (hg.const_mul v),?_⟩
  rw [integral_add (hf.const_mul u) (hg.const_mul v),integral_const_mul,integral_const_mul]

theorem cutMatches.y (h : cutMatches μ M Q) (u v : ℝ) (n : ℕ) :
    cutMatches μ ((dy u v)^[n] M) (fun t => (stepQ u v)^[n] (Q t)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro j k
    rw [Function.iterate_succ_apply', dy,(ih j (k+1)).2,(ih j k).2]
    refine combine_moments (ih j (k+1)).1 (ih j k).1 u v (fun t => ?_)
    dsimp only
    rw [Function.iterate_succ_apply',stepQ]
    ring

theorem cutMatches.x (h : cutMatches μ M Q) (u v : ℝ) (n : ℕ) :
    cutMatches μ ((dx u v)^[n] M) (fun t k => (u*t+v)^n * Q t k) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro j k
    rw [Function.iterate_succ_apply', dx,(ih (j+1) k).2,(ih j k).2]
    refine combine_moments (ih (j+1) k).1 (ih j k).1 u v (fun t => ?_)
    dsimp only
    ring

theorem cutMatches.sign (h : cutMatches (volume.restrict (Icc l R)) M Q)
    (hs : ∀ t ∈ Icc l R, ∀ γ δ, 0 ≤ signQ l R (Q t) γ δ) :
    wordSigns M l R := by
  intro α β γ δ
  have e := (((((h.y (-1) R δ).y 1 (-l) γ).x (-1) R β).x 1 (-l) α) 0 0).2
  rw [differenceTest, e]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [pow_zero, one_mul, neg_mul, neg_add_eq_sub, ← sub_eq_add_neg]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.1) _)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (hs t ht γ δ))

end
end RefinedBMVShift
end AssembledCutTransfer

-- CutPiece.lean
section AssembledCutPiece

/-! Exact integration of all truncated powers from a finite table of
principal parts. The value at a spectral level will play no role. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section

open MeasureTheory Finset
variable {d : ℕ} {R : ℝ}

def cutPiece (a : ℝ) (c : ℕ → ℝ) (k : ℕ) (t : ℝ) :=
  (Ioc 0 a).indicator
    (fun x => ∑ r ∈ range (k+1), c r * ((k.choose r:ℝ)*(a-x)^(k-r))) t

def cutTable (a : Fin d → ℝ) (c : ℕ → Fin d → ℕ → ℝ) (t : ℝ) (k : ℕ) :=
  (∑ i, cutPiece (a i) (c k i) k t)/((k:ℝ)+2)

theorem integrate_piece {a : ℝ} (ha : 0 < a) (hb : a ≤ R) (c : ℕ → ℝ) (j k : ℕ) :
    Integrable (fun t => t^j * cutPiece a c k t) (volume.restrict (Ioc 0 R)) ∧
    (∫ t in Ioc (0:ℝ) R, t^j * cutPiece a c k t) = cutIntegral a c j k := by
  let f := fun r : ℕ => fun t : ℝ => c r * ((k.choose r:ℝ)*(t^j*(a-t)^(k-r)))
  let s := fun t : ℝ => ∑ r ∈ range (k+1), f r t
  have hf (r : ℕ) : Continuous (f r) := by unfold f; fun_prop
  have hs : Continuous s := continuous_finsetSum _ (fun r _ => hf r)
  have he : (fun t => t^j * cutPiece a c k t) = (Ioc 0 a).indicator s := by
    funext t
    unfold cutPiece
    by_cases h : t ∈ Ioc 0 a
    · rw [indicator_of_mem h, indicator_of_mem h, Finset.mul_sum]
      exact sum_congr rfl fun r _ => by unfold f; ring
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  rw [he]
  refine ⟨(hs.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable.indicator
    measurableSet_Ioc,?_⟩
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hb),
    ← intervalIntegral.integral_of_le ha.le]
  unfold s
  rw [intervalIntegral.integral_finsetSum (fun r _ => (hf r).intervalIntegrable _ _)]
  refine sum_congr rfl fun r _ => ?_
  simp only [f,intervalIntegral.integral_const_mul]

theorem integrate_table {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i ≤ R)
    (c : ℕ → Fin d → ℕ → ℝ) (j k : ℕ) :
    Integrable (fun t => t^j * cutTable a c t k) (volume.restrict (Ioc 0 R)) ∧
    (∫ t in Ioc (0:ℝ) R, t^j * cutTable a c t k) =
      (∑ i, cutIntegral (a i) (c k i) j k)/((k:ℝ)+2) := by
  have he (i : Fin d) := integrate_piece (ha i) (hb i) (c k i) j k
  simp only [cutTable, ← mul_div_assoc, Finset.mul_sum]
  refine ⟨(integrable_finsetSum _ fun i _ => (he i).1).div_const _,?_⟩
  rw [integral_div, integral_finsetSum _ (fun i _ => (he i).1)]
  exact congrArg (fun x : ℝ => x/((k:ℝ)+2)) (sum_congr rfl fun i _ => (he i).2)

end
end RefinedBMVShift
end AssembledCutPiece

-- CutOutside.lean
section AssembledCutOutside

/-! The sign of the outer integral tolerates the finitely many values
where the quotient pencil is undefined. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section

open MeasureTheory Finset
variable {d : ℕ} {l R : ℝ} {a : Fin d → ℝ} {Q : ℝ → ℕ → ℝ} {M : MomentArray}

theorem cutMatches.away (h : cutMatches (volume.restrict (Ioc 0 R)) M Q)
    (hz : ∀ t, 0 < t → t < l → ∀ k, Q t k = 0)
    (hs : ∀ t ∈ Icc l R, (∀ i, a i ≠ t) → ∀ γ δ, 0 ≤ signQ l R (Q t) γ δ) :
    wordSigns M l R := by
  intro α β γ δ
  have e := (((((h.y (-1) R δ).y 1 (-l) γ).x (-1) R β).x 1 (-l) α) 0 0).2
  rw [differenceTest, e]
  have he : ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) R)), ∀ i, a i ≠ t := by
    apply ae_restrict_of_ae
    apply eventually_all.mpr
    intro i
    simp [ae_iff]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc, he] with t ht hn
  simp only [pow_zero, one_mul, neg_mul, neg_add_eq_sub, ← sub_eq_add_neg]
  rcases lt_or_ge t l with hl|hl
  · have he' : Q t = (fun _ => 0) := funext (hz t ht.1 hl)
    have h0 (u v : ℝ) (n : ℕ) : (stepQ u v)^[n] (fun _ => 0) = (fun _ => 0) :=
      Function.iterate_fixed (show stepQ u v (fun _ => 0) = (fun _ => 0) by funext j; simp [stepQ]) n
    simp only [he', h0, mul_zero]
    exact le_refl (0:ℝ)
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hl) _)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (hs t ⟨hl,ht.2⟩ hn γ δ))

theorem zero_below {c : ℕ → Fin d → ℕ → ℝ} (ha : ∀ i, l ≤ a i)
    (h : ∀ k t, (∑ i, ∑ r ∈ range (k+1), c k i r *
      ((k.choose r:ℝ)*(a i-t)^(k-r))) = 0) (t : ℝ) (ht : 0 < t) (hl : t < l) (k : ℕ) :
    cutTable a c t k = 0 := by
  unfold cutTable
  have he (i : Fin d) : t ∈ Ioc 0 (a i) := ⟨ht,hl.le.trans (ha i)⟩
  simp only [cutPiece, indicator_of_mem (he _), h, zero_div]

end
end RefinedBMVShift
end AssembledCutOutside

-- PoleExpansion.lean
section AssembledPoleExpansion

/-! The remaining input consists of coefficient identities and a Laurent
expansion for simple first spectrum. No positivity of the sums is assumed. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
open Matrix MeasureTheory Finset OMA.Physics.refined_bmv_general_lower_bound
open scoped ComplexOrder
variable {d : ℕ} {a : Fin d → ℝ} {B : CMatrix d} {l R : ℝ}
variable {c : ℕ → Fin d → ℕ → ℝ}

def inverseCut (a : Fin d → ℝ) (t : ℝ) :=
  diagR (fun i => (a i - t)⁻¹)

structure PoleExpansion (a : Fin d → ℝ) (B : CMatrix d)
    (c : ℕ → Fin d → ℕ → ℝ) : Prop where
  highest : ∀ k i, c k i (k+1) = (B i i).re^(k+2)
  below : ∀ k t, (∑ i, ∑ r ∈ range (k+1), c k i r *
    ((k.choose r:ℝ)*(a i-t)^(k-r))) = 0
  marked : ∀ j k : ℕ, (∑ i, poleSum (a i) (c k i) j k) =
    ((j+k+1).choose (k+1):ℝ)*averageTrace j (k+2) (diagR a) B
  expansion : ∀ t : ℝ, 0 < t → (∀ i, a i ≠ t) → ∃ r : ℂ → Fin d → ℂ,
    quotientRoots (inverseCut a t) B r ∧ tailMoments r 1 (cutTable a c t)

def CutExpansion (d : ℕ) : Prop :=
  ∀ (a : Fin d → ℝ) (B : CMatrix d), Function.Injective a → (∀ i, 0 < a i) →
    B.PosDef → ∃ c, PoleExpansion a B c

theorem PoleExpansion.integrated (h : PoleExpansion a B c) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, a i ≤ R) :
    cutMatches (volume.restrict (Ioc 0 R)) (mixedMoment a B) (cutTable a c) := by
  intro j k
  obtain ⟨hi,hm⟩ := integrate_table ha hb c j k
  refine ⟨hi,?_⟩
  rw [hm, reconstruct_cut ha B (c k) j k (h.marked j k)]
  simp [h.highest]

theorem PoleExpansion.signs (h : PoleExpansion a B c) (hl : 0 < l)
    (ha : ∀ i, a i ∈ Ioo l R) (hb : B.IsHermitian)
    (h₁ : (B - l • (1 : CMatrix d)).PosSemidef)
    (h₂ : (R • (1 : CMatrix d) - B).PosSemidef) :
    wordSigns (mixedMoment a B) l R := by
  have he := h.integrated (fun i => hl.trans (ha i).1) (fun i => (ha i).2.le)
  refine he.away (a := a) (zero_below (fun i => (ha i).1.le) h.below) ?_
  intro t ht hn γ δ
  obtain ⟨r,hr,hs⟩ := h.expansion t (hl.trans_le ht.1) hn
  let D := diagR (fun i => a i - t)
  have hd : D.IsHermitian := by
    unfold D diagR
    simp [IsHermitian]
  have hi : D * inverseCut a t = 1 := by
    unfold D inverseCut diagR
    rw [diagonal_mul_diagonal]
    have e : (fun i => (↑(a i-t) : ℂ) * ↑((a i-t)⁻¹)) = (fun _ => (1:ℂ)) := by
      funext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (hn i)), Complex.ofReal_one]
    rw [e, diagonal_one]
  exact spectral_sign (hr.family hi hd hb h₁ h₂) hs γ δ

end
end RefinedBMVShift
end AssembledPoleExpansion

-- WordContinuity.lean
section AssembledWordContinuity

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

end
end RefinedBMVShift
end AssembledWordContinuity

-- RidgeMoments.lean
section AssembledRidgeMoments

/-! Compute every ridge moment from words with at least two copies
of the second letter. No restriction on the diagonal multiplicities. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset
noncomputable section
variable {d : ℕ}

private theorem spectral_powers {A : CMatrix d} (h : A.IsHermitian) (n : ℕ) :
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

theorem ridge_loss (a : Fin d → ℝ) (B : CMatrix d) (s : ℝ) (n : ℕ) :
    ((s • diagR a + B)^n).trace.re - (∑ i, (s*a i+(B i i).re)^n) =
    ∑ j ∈ range (n+1), s^j*(n.choose j:ℝ)*wordLoss a B j (n-j) := by
  have he : ((s • diagR a + B)^n).trace.re = wordDual (diagR a) B (lineMon (s,n)) :=
    (wordDual_projects (diagR a) B s n).symm
  have ha (i : Fin d) : (s*a i+(B i i).re)^n =
      (∑ j ∈ range (n+1), s^j*(n.choose j:ℝ)*(a i^j*(B i i).re^(n-j))) := by
    rw [add_pow]
    exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
  rw [he, ridge_expansion, map_sum]
  simp_rw [ha]
  rw [Finset.sum_comm (s := univ), ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun j _ => by
    rw [map_smul, smul_eq_mul, wordDual_mon, wordLoss, mul_sub, Finset.mul_sum]

theorem normalized_loss (a : Fin d → ℝ) (B : CMatrix d) (s : ℝ) (n : ℕ) :
    ((s • diagR a + B)^(n+2)).trace.re - (∑ i, (s*a i+(B i i).re)^(n+2)) =
    ((n:ℝ)+2)*((n:ℝ)+1)*momentFunctional (mixedMoment a B) (lineMon (s,n)) := by
  rw [ridge_loss, ridge_expansion, map_sum, Finset.mul_sum, Finset.sum_range_succ,
    Finset.sum_range_succ, Nat.sub_self, loss_zero, mul_zero, add_zero,
    show n+2-(n+1)=1 by omega, loss_one, mul_zero, add_zero]
  apply sum_congr rfl
  intro j hj
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  have hc : (n.choose j:ℝ)*((n:ℝ)+1) = ((n+1).choose j:ℝ)*(((n-j:ℕ):ℝ)+1) := by
    exact_mod_cast (show n.choose j*(n+1) = (n+1).choose j*(n-j+1) by
      rw [Nat.choose_mul_succ_eq, show n+1-j=n-j+1 by omega])
  have hd : ((n+1).choose j:ℝ)*((n:ℝ)+2) = ((n+2).choose j:ℝ)*(((n-j:ℕ):ℝ)+2) := by
    exact_mod_cast (show (n+1).choose j*(n+2) = (n+2).choose j*(n-j+2) by
      rw [Nat.choose_mul_succ_eq (n+1), show n+1+1-j=n-j+2 by omega])
  rw [map_smul, smul_eq_mul, momentFunctional_mon, mixedMoment, show n+2-j=n-j+2 by omega]
  have he : ((n+2).choose j:ℝ)*(((n-j:ℕ):ℝ)+2)*(((n-j:ℕ):ℝ)+1) =
      (n.choose j:ℝ)*((n:ℝ)+1)*((n:ℝ)+2) := by rw [← hd, hc]; ring
  field_simp
  linear_combination s^j*wordLoss a B j (n-j+2)*he

theorem spectral_moments (a : Fin d → ℝ) (B : CMatrix d)
    (h : ∀ s : ℝ, (s • diagR a + B).IsHermitian) (s : ℝ) (n : ℕ) :
    momentFunctional (mixedMoment a B) (lineMon (s,n)) =
      traceMoment (fun t => (h t).eigenvalues) (fun t i => t*a i+(B i i).re) (s,n) := by
  have he := normalized_loss a B s n
  rw [spectral_powers (h s)] at he
  simp only [traceMoment]
  rw [eq_div_iff (by positivity), mul_comm]
  exact he.symm

end
end RefinedBMVShift
end AssembledRidgeMoments

-- CountableReduction.lean
section AssembledCountableReduction

/-! The only open hypothesis of these bounds is now an explicit family
of four-index finite differences of real word averages. It has no unknown
functional, spectral slope, or measure. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix MeasureTheory Set
open scoped ComplexOrder
noncomputable section
variable {d : ℕ}

/-- Use the actual diagonal entries of B, including in repeated first eigenspaces. -/
def CountableSigns (d : ℕ) : Prop :=
  ∀ (a : Fin d → ℝ) (B : CMatrix d), (∀ i, 0 < a i) → B.PosDef →
    ∃ l R : ℝ, 0 < l ∧ l < R ∧ (∀ i, a i ∈ Icc l R) ∧
      (∀ i, (B i i).re ∈ Icc l R) ∧ wordSigns (mixedMoment a B) l R

private theorem word_diag_positive {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) : (diagR v).PosDef :=
  posDef_diagonal_iff.mpr fun i => Complex.pos_iff.mpr ⟨hv i,rfl⟩

private theorem word_second_positive (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ)
    (hv : ∀ i, 0 < V i) : (secondMatrix U p x V).PosDef := by
  have hu : IsUnit (U : CMatrix d) := Unitary.isUnit_coe
  have hd : (diagR (roots p x)).PosDef := word_diag_positive (fun i => Real.exp_pos _)
  have hz : (synth U V).PosDef := by
    rw [synth, star_eq_conjTranspose]
    exact (word_diag_positive hv).mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.mpr hu)
  have hh := hz.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hd.isUnit)
  rwa [hd.1.eq] at hh

theorem lines_trace (a : Fin d → ℝ) (B : CMatrix d) (s : ℝ)
    (h : (s • diagR a + B).IsHermitian) :
    ∑ i, h.eigenvalues i = ∑ i, (s*a i+(B i i).re) := by
  have he := congrArg Complex.re h.trace_eq_sum_eigenvalues
  simpa only [Matrix.trace, Complex.re_sum, Matrix.diag_apply, Matrix.add_apply,
    Matrix.smul_apply, Complex.add_re, Complex.smul_re, smul_eq_mul, diagR,
    Matrix.diagonal_apply_eq, Complex.ofReal_re, RCLike.ofReal_eq_complex_ofReal] using he.symm

theorem algebraic_of_countable (h : CountableSigns d) : AlgebraicProjections d := by
  intro U p x V hv
  let a := fun i => Real.exp (x i)
  let B := secondMatrix U p x V
  obtain ⟨l,R,hl,hr,ha,hb,hs⟩ := h a B (fun i => Real.exp_pos _) (word_second_positive U p x V hv)
  refine ⟨l,R,(fun i => (B i i).re),hl,ha,hb,?_,?_⟩
  · intro s
    exact lines_trace a B s (local_hermitian U p x V s)
  · exact positive_of_signs hr ((wordSigns_iff _ _ _).mp hs)
      (fun s n => spectral_moments a B (local_hermitian U p x V) s n)

theorem smooth_of_countable (h : CountableSigns d) : SmoothProjections d :=
  algebraic_iff.mp (algebraic_of_countable h)

open NormedSpace in
theorem quantitative_of_countable (rep : CountableSigns d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) := by
  exact quantitative_of_smooth (smooth_of_countable rep) hn h hm F

theorem general_of_countable (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (geom : CountableSigns d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_smooth d n m hd hn hm H K hH hK (smooth_of_countable geom)

end
end RefinedBMVShift
end AssembledCountableReduction

-- SegmentSigns.lean
section AssembledSegmentSigns

/-! No powers in the second coordinate. The diagonal terms cancel,
leaving nonnegative segment integrals for every first degree. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ} {l R : ℝ} {a : Fin d → ℝ} {B : CMatrix d}

theorem line_inside (ha : ∀ i, a i ∈ Icc l R) (i j : Fin d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    linePt (a i) (a j) t ∈ Icc l R := by
  unfold linePt
  constructor
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr (ha j).1),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (ha i).1)]
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr (ha j).2),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (ha i).2)]

theorem seg_step (a : Fin d → ℝ) (B : CMatrix d) {f : ℝ → ℝ} (hf : Continuous f)
    (j : ℕ) (u v : ℝ) :
    segEval a B (fun t => ((u*t+v)*f t)*t^j) =
    u * segEval a B (fun t => f t*t^(j+1)) + v * segEval a B (fun t => f t*t^j) := by
  simp only [segEval, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  have hc (n : ℕ) : Continuous (fun t => f (linePt (a i) (a k) t) * linePt (a i) (a k) t^n) := by
    unfold linePt
    fun_prop
  rw [mul_left_comm u, mul_left_comm v, ← mul_add]
  congr 1
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (((hc (j+1)).const_mul u).intervalIntegrable _ _) (((hc j).const_mul v).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [pow_succ]
  ring

def matchesX (a : Fin d → ℝ) (B : CMatrix d) (M : MomentArray) (f : ℝ → ℝ) :=
  ∀ j, 2 * M j 0 = segEval a B (fun t => f t*t^j) -
    ∑ i, f (a i)*a i^j*(B i i).re^2

theorem matchesX.mul {M : MomentArray} {f : ℝ → ℝ} (h : matchesX a B M f)
    (hf : Continuous f) (u v : ℝ) (n : ℕ) :
    matchesX a B ((dx u v)^[n] M) (fun t => (u*t+v)^n*f t) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro j
    rw [Function.iterate_succ_apply', dx, mul_add, mul_left_comm (2:ℝ) u,
      mul_left_comm (2:ℝ) v, ih, ih]
    simp_rw [pow_succ' (u*_+v), mul_assoc (u*_+v) ((_+_)^n)]
    rw [seg_step a B (f := fun t => (u*t+v)^n*f t) (by fun_prop)]
    rw [mul_sub, mul_sub v, sub_add_sub_comm, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    exact sum_congr rfl (fun i _ => by rw [pow_succ]; ring)

theorem segment_sign (ha : ∀ i, a i ∈ Icc l R) (hb : B.IsHermitian) (α β : ℕ) :
    0 ≤ differenceTest (mixedMoment a B) l R α β 0 0 := by
  have h : matchesX a B (mixedMoment a B) (fun _ => 1) := by
    intro j
    have he := segment_moments hb (wordDual_power (diagR a) B) j
    change wordDual (diagR a) B (mon j 2) = _ at he
    rw [wordDual_mon] at he
    norm_num [mixedMoment, wordLoss, he]
    ring
  have hm := ((h.mul continuous_const (-1) R β).mul (by fun_prop) 1 (-l) α) 0
  unfold differenceTest
  simp only [Function.iterate_zero_apply]
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 2)
  rw [hm]
  simp only [one_mul, mul_one, neg_mul, pow_zero, neg_add_eq_sub, ← sub_eq_add_neg]
  apply sub_nonneg.mpr
  refine Finset.sum_le_sum (fun i _ => le_trans ?_ (Finset.single_le_sum
    (f := fun j => Complex.normSq (B i j) * ∫ t in (0:ℝ)..1,
      (linePt (a i) (a j) t-l)^α * (R-linePt (a i) (a j) t)^β) ?_ (mem_univ i)))
  · have hi : (B i i).re^2 ≤ Complex.normSq (B i i) := by
      rw [Complex.normSq_apply]; nlinarith [sq_nonneg (B i i).im]
    simp only [linePt, sub_self, mul_zero, add_zero, intervalIntegral.integral_const,
      sub_zero, one_smul]
    rw [mul_comm (Complex.normSq _)]
    exact mul_le_mul_of_nonneg_left hi (mul_nonneg (pow_nonneg (sub_nonneg.mpr (ha i).1) _)
      (pow_nonneg (sub_nonneg.mpr (ha i).2) _))
  · intro j _
    apply mul_nonneg (Complex.normSq_nonneg _)
    refine intervalIntegral.integral_nonneg zero_le_one (fun t ht => ?_)
    have hh := line_inside ha i j ht
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hh.1) _) (pow_nonneg (sub_nonneg.mpr hh.2) _)

end
end RefinedBMVShift
end AssembledSegmentSigns

-- SegmentHinge.lean
section AssembledSegmentHinge

/-! A hinge averaged along a segment. Its mixed-sign remainder is
exactly one squared norm, including arbitrary complex entries. -/
namespace RefinedBMVShift
open MeasureTheory Set
noncomputable section

def segHinge (x y : ℝ) := ∫ t in (0:ℝ)..1, max (linePt x y t) 0

private theorem linear_area (x y c : ℝ) :
    (∫ t in (0:ℝ)..c, linePt x y t) = x*c+c^2*(y-x)/2 := by
  unfold linePt
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((show Continuous (fun t : ℝ => t*(y-x)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id, smul_eq_mul]
  ring

theorem segHinge_symm (x y : ℝ) : segHinge x y = segHinge y x := by
  have he : ∀ t, max (linePt y x (1-t)) 0 = max (linePt x y t) 0 := by
    intro t
    unfold linePt
    congr 1
    ring
  have hi := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
    (fun t => max (linePt y x t) 0) 1
  simpa only [segHinge, he, sub_self, sub_zero] using hi

theorem segHinge_cross {x y : ℝ} (hx : 0 < x) (hy : y ≤ 0) :
    segHinge x y = x^2/(2*(x-y)) := by
  have hd : 0 < x-y := by linarith
  let c := x/(x-y)
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : c*(x-y) = x := div_mul_cancel₀ x hd.ne'
  have hi : Continuous (fun t => max (linePt x y t) 0) := by unfold linePt; fun_prop
  rw [segHinge, ← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable 0 c) (hi.intervalIntegrable c 1)]
  have left : (∫ t in (0:ℝ)..c, max (linePt x y t) 0) = ∫ t in (0:ℝ)..c, linePt x y t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hc] at ht
    apply max_eq_left
    unfold linePt
    linarith [mul_le_mul_of_nonneg_right ht.2 hd.le]
  have right : (∫ t in c..1, max (linePt x y t) 0) = ∫ _ in c..(1:ℝ), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hc'] at ht
    apply max_eq_right
    unfold linePt
    linarith [mul_le_mul_of_nonneg_right ht.1 hd.le]
  rw [left, right, linear_area]
  simp only [intervalIntegral.integral_zero, add_zero]
  unfold c
  field_simp
  ring

def segResidual (x y : ℝ) (H L : ℂ) :=
  segHinge x y * Complex.normSq (H+L) - (x+y)/2 * Complex.normSq H -
    (max x 0 + max y 0) * innerR H L

theorem cross_square {x y : ℝ} (hx : 0 < x) (hy : y ≤ 0) (H L : ℂ) :
    segResidual x y H L = Complex.normSq ((y:ℂ)*H+(x:ℂ)*L) / (2*(x-y)) := by
  have hd : 0 < x-y := by linarith
  rw [segResidual, segHinge_cross hx hy, max_eq_left hx.le, max_eq_right hy]
  simp only [innerR, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
  field_simp
  ring

private theorem ordered_residual {x y : ℝ} (h : y ≤ x) (H L : ℂ) :
    0 ≤ segResidual x y H L := by
  rcases le_or_gt x 0 with hx|hx
  · have hy := h.trans hx
    have he : segHinge x y = 0 := by
      unfold segHinge
      conv_rhs => rw [← intervalIntegral.integral_zero (a := (0:ℝ)) (b := 1) (μ := volume) (E := ℝ)]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      apply max_eq_right
      unfold linePt
      exact add_nonpos hx (mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr h))
    rw [segResidual, he, max_eq_right hx, max_eq_right hy]
    simpa only [zero_mul, zero_add, sub_zero, zero_sub, neg_nonneg] using
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (add_nonpos hx hy)
        (by norm_num : (0:ℝ) ≤ 2)) (Complex.normSq_nonneg H)
  rcases le_or_gt y 0 with hy|hy
  · rw [cross_square hx hy]
    exact div_nonneg (Complex.normSq_nonneg _) (by linarith)
  have he : segHinge x y = (x+y)/2 := by
    trans ∫ t in (0:ℝ)..1, linePt x y t
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      apply max_eq_left
      unfold linePt
      linarith [mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr h)]
    rw [linear_area]
    ring
  have he' : segResidual x y H L = (x+y)/2*Complex.normSq L := by
    rw [segResidual, he, max_eq_left hx.le, max_eq_left hy.le]
    simp only [innerR, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  rw [he']
  exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)

theorem segResidual_nonneg (x y : ℝ) (H L : ℂ) : 0 ≤ segResidual x y H L := by
  rcases le_total y x with h|h
  · exact ordered_residual h H L
  · rw [segResidual, segHinge_symm, add_comm x y, add_comm (max x 0)]
    exact ordered_residual h H L

end
end RefinedBMVShift
end AssembledSegmentHinge

-- OrthogonalHinge.lean
section AssembledOrthogonalHinge

/-! Matrix form of the mixed square. The cross term vanishes globally
because each pair of corresponding rows and columns is orthogonal. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix
noncomputable section
variable {d : ℕ}

private theorem row_inner_zero {H L : CMatrix d} (h : H * Lᴴ = 0) (i : Fin d) :
    (∑ j, innerR (H i j) (L i j)) = 0 := by
  have e := congrArg (fun M : CMatrix d => (M i i).re) h
  simp only [mul_apply, conjTranspose_apply, Complex.star_def, Complex.re_sum,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
    Matrix.zero_apply, Complex.zero_re] at e
  exact e

private theorem col_inner_zero {H L : CMatrix d} (h : Hᴴ * L = 0) (j : Fin d) :
    (∑ i, innerR (H i j) (L i j)) = 0 := by
  have e := congrArg (fun M : CMatrix d => (M j j).re) h
  simp only [mul_apply, conjTranspose_apply, Complex.star_def, Complex.re_sum,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add,
    Matrix.zero_apply, Complex.zero_re] at e
  exact e

theorem orthogonal_hinge (x : Fin d → ℝ) (H L : CMatrix d)
    (hr : H * Lᴴ = 0) (hc : Hᴴ * L = 0) :
    (∑ i, ∑ j, (x i+x j)/2 * Complex.normSq (H i j)) ≤
      ∑ i, ∑ j, segHinge (x i) (x j) * Complex.normSq ((H+L) i j) := by
  have h₁ : (∑ i, ∑ j, max (x i) 0 * innerR (H i j) (L i j)) = 0 := by
    simp_rw [← Finset.mul_sum, row_inner_zero hr, mul_zero, Finset.sum_const_zero]
  have h₂ : (∑ i, ∑ j, max (x j) 0 * innerR (H i j) (L i j)) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, col_inner_zero hc, mul_zero, Finset.sum_const_zero]
  have h : 0 ≤ ∑ i, ∑ j, segResidual (x i) (x j) (H i j) (L i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => segResidual_nonneg _ _ _ _
  simp only [segResidual, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, h₁, h₂, zero_add, sub_zero] at h
  simp only [Matrix.add_apply]
  exact sub_nonneg.mp h

theorem orthogonal_hinge_hermitian (x : Fin d → ℝ) {H L : CMatrix d}
    (hH : H.IsHermitian) (hL : L.IsHermitian) (hp : H*L = 0) :
    (∑ i, x i * ((H^2) i i).re) ≤
      ∑ i, ∑ j, segHinge (x i) (x j) * Complex.normSq ((H+L) i j) := by
  have hsq (i : Fin d) : ((H^2) i i).re = ∑ j, Complex.normSq (H i j) := by
    rw [sq, show H*H = H*Hᴴ by rw [hH.eq]]
    simp only [mul_apply, conjTranspose_apply, Complex.star_def, Complex.re_sum,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add, Complex.normSq_apply]
  have hs (i j : Fin d) : Complex.normSq (H j i) = Complex.normSq (H i j) := by
    rw [show H j i = star (H i j) from (congrArg (fun M : CMatrix d => M j i) hH.eq).symm]
    simp
  apply le_of_eq_of_le _ (orthogonal_hinge x H L (by rw [hL.eq, hp]) (by rw [hH.eq, hp]))
  have he : (∑ i, ∑ j, x j * Complex.normSq (H i j)) =
      ∑ i, ∑ j, x i * Complex.normSq (H i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs i j]
  simp_rw [hsq, Finset.mul_sum, show ∀ i j, (x i+x j)/2 * Complex.normSq (H i j) =
    (x i * Complex.normSq (H i j) + x j * Complex.normSq (H i j))/2 from fun _ _ => by ring]
  simp only [← Finset.sum_div, Finset.sum_add_distrib, he]
  ring

end
end RefinedBMVShift
end AssembledOrthogonalHinge

-- RotateDiagonal.lean
section AssembledRotateDiagonal

/-! Conjugation of real diagonal matrices and transport of their diagonal moments. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable (U : Rotation d) (a b : Fin d → ℝ)

theorem synth_herm : (synth U a).IsHermitian := by
  have hh : star (fun i => (a i : ℂ)) = (fun i => (a i : ℂ)) := by ext i; simp
  simp [IsHermitian, synth, diagR, star_eq_conjTranspose, Matrix.mul_assoc, hh]

theorem synth_add : synth U (fun i => a i + b i) = synth U a + synth U b := by
  simp [synth, diagR, ← diagonal_add, ← Matrix.mul_add, ← Matrix.add_mul]

theorem synth_mul : synth U a * synth U b = synth U (fun i => a i * b i) := by
  have hu : star (U : CMatrix d) * (U : CMatrix d) = 1 := U.property.1
  unfold synth diagR
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (star _), ← Matrix.mul_assoc (star _), hu,
    Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (U : CMatrix d), diagonal_mul_diagonal]
  simp

theorem synth_const (r : ℝ) : synth U (fun _ => r) = r • (1 : CMatrix d) := by
  have he : diagR (fun _ : Fin d => r) = r • (1 : CMatrix d) := by
    ext i j
    by_cases e : i = j <;> simp [diagR, e]
  rw [synth, he, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    show (U : CMatrix d)*star (U : CMatrix d) = 1 from U.property.2]

def rotDiag (U : Rotation d) (a : Fin d → ℝ) (i : Fin d) := (synth U a i i).re

theorem rotDiag_sum (i : Fin d) :
    rotDiag U a i = ∑ j, Complex.normSq ((U : CMatrix d) i j) * a j := by
  simp only [rotDiag, synth_apply, component, proj, Complex.re_sum]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem rotDiag_one (i : Fin d) : (∑ j, Complex.normSq ((U : CMatrix d) i j)) = 1 := by
  simpa [rotDiag, synth_const] using (rotDiag_sum U (fun _ => 1) i).symm

theorem rotDiag_shift (t : ℝ) (i : Fin d) :
    rotDiag U (fun j => a j - t) i = rotDiag U a i - t := by
  simp only [rotDiag_sum, mul_sub, sum_sub_distrib, ← sum_mul, rotDiag_one, one_mul]

theorem rotDiag_dual :
    (∑ i, b i * ((synth (star U) a ^ 2) i i).re) =
      ∑ i, a i ^ 2 * rotDiag U b i := by
  rw [sq, synth_mul]
  change (∑ i, b i * rotDiag (star U) (fun j => a j*a j) i) = _
  simp only [rotDiag_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  change b j * (Complex.normSq (star (U : CMatrix d) j i) * (a i*a i)) = _
  simp only [star_eq_conjTranspose, conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
  ring

end
end RefinedBMVShift
end AssembledRotateDiagonal

-- AffinePencil.lean
section AssembledAffinePencil

/-! Pull word moments through an affine substitution and a unitary rotation. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

theorem shifted_power {W : Functional} {A B : CMatrix d} (hw : powerLines W A B)
    (s t r : ℝ) (n : ℕ) :
    W (fun z => (s*z.1+t*z.2+r)^n) =
      (((s • A+t • B)+r • (1 : CMatrix d))^n).trace.re := by
  let M := s • A + t • B
  have he : Commute M (r • (1 : CMatrix d)) := by
    show M * _ = _ * M
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have hp : (fun z : ℝ × ℝ => (s*z.1+t*z.2+r)^n) =
      ∑ k ∈ range (n+1), (r^(n-k) * (n.choose k : ℝ)) •
        (fun z : ℝ × ℝ => (s*z.1+t*z.2)^k) := by
    funext z
    rw [add_pow, Finset.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hp, map_sum, he.add_pow, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul, hw, smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one,
      ← nsmul_eq_mul' (r^(n-k) • M ^ k) (n.choose k), trace_smul, trace_smul]
  simp [M, -Complex.ofReal_pow]
  ring

def affinePull (W : Functional) (u v : ℝ) : Functional where
  toFun f := W (fun z => f (z.2,u*z.1+v))
  map_add' f g := map_add W (fun z => f (z.2,u*z.1+v)) (fun z => g (z.2,u*z.1+v))
  map_smul' r f := map_smul W r (fun z => f (z.2,u*z.1+v))

theorem affine_power (U : Rotation d) (y a : Fin d → ℝ) (u v : ℝ) :
    powerLines (affinePull (wordDual (diagR a) (synth U y)) u v) (diagR y)
      (synth (star U) (fun i => u*a i+v)) := by
  let G := Unitary.conjStarAlgAut ℝ (CMatrix d) (star U)
  have he (M : CMatrix d) : G M = star (U : CMatrix d) * M * (U : CMatrix d) :=
    Unitary.conjStarAlgAut_star_apply _ _
  have hy : G (synth U y) = diagR y := by
    rw [he, synth, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (star _) _,
      show star (U : CMatrix d)*(U : CMatrix d) = 1 from U.property.1,
      Matrix.one_mul, Matrix.mul_one]
  have ha : G (u • diagR a + v • (1 : CMatrix d)) = synth (star U) (fun i => u*a i+v) := by
    have e : u • diagR a + v • (1 : CMatrix d) = diagR (fun i => u*a i+v) := by
      ext i j
      by_cases e : i = j <;> simp [diagR,e]
    rw [e, he, synth]
    change _ = star (U : CMatrix d) * _ * star (star (U : CMatrix d))
    rw [star_star]
  intro s t n
  change wordDual _ _ (fun z => (s*z.2+t*(u*z.1+v))^n) = _
  rw [← hy, ← ha, ← map_smul, ← map_smul, ← map_add, ← map_pow, he, Matrix.trace_mul_cycle,
    show (U : CMatrix d) * star (U : CMatrix d) = 1 from U.property.2, Matrix.one_mul,
    smul_add, smul_smul, smul_smul, ← add_assoc, add_comm (s • _),
    ← shifted_power (wordDual_power _ _)]
  congr 1
  funext z
  ring

end
end RefinedBMVShift
end AssembledAffinePencil

-- HingeDensity.lean
section AssembledHingeDensity

/-! Pointwise lower bound for every real diagonal multiplier, including
multipliers that change sign, in an arbitrary eigenbasis of B. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable (U : Rotation d) (y c : Fin d → ℝ)

def hingeLoss (U : Rotation d) (y c : Fin d → ℝ) (F : ℝ → ℝ) :=
  segEval y (synth (star U) c) F - ∑ i, c i^2 * F (rotDiag U y i)

def sqDensity (U : Rotation d) (y c : Fin d → ℝ) (t : ℝ) :=
  hingeLoss U y c (fun v => max (v-t) 0)

theorem shifted_hinge (C : CMatrix d) (t : ℝ) :
    segEval y C (fun v => max (v-t) 0) =
    ∑ i, ∑ j, segHinge (y i-t) (y j-t) * Complex.normSq (C i j) := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm, segHinge]
  congr 1
  apply intervalIntegral.integral_congr
  intro w _
  dsimp only [linePt]
  congr 1
  ring

theorem sqDensity_nonneg (t : ℝ) : 0 ≤ sqDensity U y c t := by
  let h := fun i => if t < rotDiag U y i then c i else 0
  let n := fun i => c i - h i
  have hn : synth (star U) h * synth (star U) n = 0 := by
    rw [synth_mul, show (fun i => h i*n i) = (fun _ => (0:ℝ)) by
      funext i; unfold n h; split <;> simp, synth_const, zero_smul]
  have he := orthogonal_hinge_hermitian (fun i => y i-t) (synth_herm _ h) (synth_herm _ n) hn
  rw [← synth_add, show (fun i => h i+n i) = c by funext i; simp [n],
    rotDiag_dual] at he
  unfold sqDensity hingeLoss
  rw [shifted_hinge]
  apply sub_nonneg.mpr
  refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) he
  dsimp only [h]
  rw [rotDiag_shift]
  split
  · rename_i hi
    rw [max_eq_left (sub_nonneg.mpr hi.le)]
  · rename_i hi
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]
    ring

end
end RefinedBMVShift
end AssembledHingeDensity

-- SquareWords.lean
section AssembledSquareWords

/-! Exact coefficient comparison for the two marked positions after swapping A and B. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable (U : Rotation d) (y a : Fin d → ℝ) (u v : ℝ)

def quadAt (M : MomentArray) (u v : ℝ) (k : ℕ) :=
  u^2*M 2 k + (2*u*v)*M 1 k + v^2*M 0 k

theorem loss_quad (k : ℕ) :
    hingeLoss U y (fun i => u*a i+v) (fun x => x^k) =
      quadAt (wordLoss a (synth U y)) u v k := by
  have he := segment_moments (synth_herm _ _) (affine_power U y a u v) k
  change wordDual (diagR a) (synth U y) (fun z => z.2^k * (u*z.1+v)^2) = _ at he
  have hp : (fun z : ℝ × ℝ => z.2^k * (u*z.1+v)^2) =
      u^2 • mon 2 k + (2*u*v) • mon 1 k + v^2 • mon 0 k := by
    funext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mon]
    ring
  rw [hp, map_add, map_add, map_smul, map_smul, map_smul, wordDual_mon, wordDual_mon,
    wordDual_mon, smul_eq_mul, smul_eq_mul, smul_eq_mul] at he
  rw [hingeLoss, ← he, quadAt, wordLoss, wordLoss, wordLoss, mul_sub, mul_sub, mul_sub,
    sub_add_sub_comm, sub_add_sub_comm]
  congr 1
  simp only [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold rotDiag
  ring

theorem loss_affine_zero :
    hingeLoss U y (fun i => u*a i+v) (fun x => x^0) = 0 ∧
    hingeLoss U y (fun i => u*a i+v) (fun x => x^1) = 0 := by
  simp only [loss_quad, quadAt, loss_zero, loss_one, mul_zero, add_zero, and_self]

end
end RefinedBMVShift
end AssembledSquareWords

-- HingeIntegral.lean
section AssembledHingeIntegral

/-! Continuous hinge superpositions. The endpoints need no nondegeneracy assumption. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable {l R : ℝ} {f : ℝ → ℝ}

def liftHinge (l R : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ t in l..R, f t * max (x-t) 0

theorem liftHinge_pow {x : ℝ} (hx : x ∈ Icc l R) (k : ℕ) :
    liftHinge l R (fun t => t^k) x =
      (x^(k+2) - (l^(k+2)+(x-l)*(((k:ℝ)+2)*l^(k+1))))/(((k:ℝ)+1)*((k:ℝ)+2)) := by
  rw [eq_div_iff (by positivity), mul_comm, mul_comm ((k:ℝ)+1), ← rem_pow]
  congr 1
  have hc : Continuous (fun t : ℝ => t^k * max (x-t) 0) := by fun_prop
  unfold liftHinge remAt
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable l x) (hc.intervalIntegrable x R)]
  have hz : (∫ t in x..R, t^k * max (x-t) 0) = 0 := by
    conv_rhs => rw [← intervalIntegral.integral_zero (a := x) (b := R) (μ := volume) (E := ℝ)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.2] at ht
    simp [max_eq_right (sub_nonpos.mpr ht.1)]
  rw [hz, add_zero]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hx.1] at ht
  dsimp only
  rw [max_eq_left (sub_nonneg.mpr ht.2), mul_comm]

theorem cont_segment (x y : ℝ) :
    Continuous (fun t => ∫ w in (0:ℝ)..1, max (linePt x y w-t) 0) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t w => max (linePt x y w-t) 0)
  unfold Function.uncurry linePt
  fun_prop

theorem lift_segment (h : l ≤ R) (hf : Continuous f) (x y : ℝ) :
    (∫ t in l..R, f t * ∫ w in (0:ℝ)..1, max (linePt x y w-t) 0) =
      ∫ w in (0:ℝ)..1, liftHinge l R f (linePt x y w) := by
  let F := fun t w => f t * max (linePt x y w-t) 0
  have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F linePt; fun_prop
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc l R)).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := l) (b := R)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))
      (μ := volume.prod volume)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [liftHinge, intervalIntegral.integral_of_le h,
    intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  exact integral_integral_swap hi

end
end RefinedBMVShift
end AssembledHingeIntegral

-- DensityIntegral.lean
section AssembledDensityIntegral

/-! Integration through the two finite sums of the density. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable {l R : ℝ} {f : ℝ → ℝ}
variable (U : Rotation d) (y c : Fin d → ℝ)

theorem seg_cont (y : Fin d → ℝ) (C : CMatrix d) :
    Continuous (fun t => segEval y C (fun v => max (v-t) 0)) := by
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
    continuous_const.mul (cont_segment (y i) (y j))))

theorem density_cont : Continuous (sqDensity U y c) := by
  unfold sqDensity hingeLoss
  exact (seg_cont _ _).sub (continuous_finsetSum _ fun i _ => by fun_prop)

theorem lift_sum {ι : Type} [Fintype ι] (hf : Continuous f)
    {g : ι → ℝ → ℝ} (hg : ∀ i, Continuous (g i)) :
    (∫ t in l..R, f t * ∑ i, g i t) = ∑ i, ∫ t in l..R, f t * g i t := by
  simp only [Finset.mul_sum]
  exact intervalIntegral.integral_finsetSum (fun i _ => (hf.mul (hg i)).intervalIntegrable _ _)

theorem lift_eq (h : l ≤ R) (hf : Continuous f) :
    (∫ t in l..R, f t * sqDensity U y c t) = hingeLoss U y c (liftHinge l R f) := by
  let C := synth (star U) c
  let S := fun i j (t : ℝ) => Complex.normSq (C i j) *
    ∫ w in (0:ℝ)..1, max (linePt (y i) (y j) w-t) 0
  let D := fun i (t : ℝ) => c i^2 * max (rotDiag U y i-t) 0
  have hs (i j : Fin d) : Continuous (S i j) :=
    continuous_const.mul (cont_segment _ _)
  have hs' (i : Fin d) : Continuous (fun t => ∑ j, S i j t) :=
    continuous_finsetSum _ fun j _ => hs i j
  have hd (i : Fin d) : Continuous (D i) := by unfold D; fun_prop
  change (∫ t in l..R, f t * ((∑ i, ∑ j, S i j t) - ∑ i, D i t)) = _
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun t => f t * ∑ i, ∑ j, S i j t) from hf.mul (seg_cont y C)).intervalIntegrable _ _)
    ((show Continuous (fun t => f t * ∑ i, D i t) from hf.mul (continuous_finsetSum _ fun i _ => hd i)).intervalIntegrable _ _),
    lift_sum hf hs', lift_sum hf hd, hingeLoss]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [lift_sum hf (hs i)]
    refine sum_congr rfl fun j _ => ?_
    simp only [S, mul_left_comm (f _) (Complex.normSq _), intervalIntegral.integral_const_mul,
      lift_segment h hf, C]
  · refine sum_congr rfl fun i _ => ?_
    simp only [D, mul_left_comm (f _) (c i^2), intervalIntegral.integral_const_mul, liftHinge]

end
end RefinedBMVShift
end AssembledDensityIntegral

-- DensityMoments.lean
section AssembledDensityMoments

/-! Taylor subtraction kills the first two terms of the signed word loss. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable {l R : ℝ} {U : Rotation d} {y : Fin d → ℝ}

theorem loss_linear (hy : ∀ i, y i ∈ Icc l R) (hb : ∀ i, rotDiag U y i ∈ Icc l R)
    (c : Fin d → ℝ) {f g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) (u v : ℝ)
    (hf : ∀ x ∈ Icc l R, f x = u*g x + v*h x) :
    hingeLoss U y c f = u * hingeLoss U y c g + v * hingeLoss U y c h := by
  unfold hingeLoss
  rw [mul_sub, mul_sub, sub_add_sub_comm]
  congr 1
  · simp only [segEval, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_left_comm u, mul_left_comm v, ← mul_add]
    congr 1
    have hi : Continuous (fun t => u*g (linePt (y i) (y j) t)) := by unfold linePt; fun_prop
    have hj : Continuous (fun t => v*h (linePt (y i) (y j) t)) := by unfold linePt; fun_prop
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hf _ (line_inside hy i j ht)
  · simp only [Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hf _ (hb i)]
    ring

theorem density_moment (hl : l ≤ R) (hy : ∀ i, y i ∈ Icc l R)
    (hb : ∀ i, rotDiag U y i ∈ Icc l R) (a : Fin d → ℝ) (u v : ℝ) (k : ℕ) :
    (∫ t in l..R, t^k * sqDensity U y (fun i => u*a i+v) t) =
      quadAt (mixedMoment a (synth U y)) u v k := by
  let p := ((k:ℝ)+2)*l^(k+1)
  let D := ((k:ℝ)+1)*((k:ℝ)+2)
  let F := fun x => l^(k+2)+(x-l)*p
  let c := fun i => u*a i+v
  have hF : hingeLoss U y c F = 0 := by
    rw [loss_linear hy hb c (g := fun x => x^0) (h := fun x => x^1) (by fun_prop)
      (by fun_prop) (l^(k+2)-l*p) p (by intros; unfold F; ring)]
    rw [(loss_affine_zero U y a u v).1, (loss_affine_zero U y a u v).2]
    ring
  rw [lift_eq U y _ hl (by fun_prop), loss_linear hy hb c (g := fun x => x^(k+2))
    (h := F) (by fun_prop) (by unfold F; fun_prop) (1/D) (-1/D) (by
      intro x hx
      rw [liftHinge_pow hx]
      unfold D F p
      ring), hF, loss_quad]
  unfold quadAt mixedMoment D
  ring

end
end RefinedBMVShift
end AssembledDensityMoments

-- HingeUpper.lean
section AssembledHingeUpper

/-! The chord bound and the sharp comparison with a constant multiplier. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

theorem chord_hinge (x y : ℝ) : segHinge x y ≤ (max x 0 + max y 0)/2 := by
  trans ∫ t in (0:ℝ)..1, linePt (max x 0) (max y 0) t
  · apply intervalIntegral.integral_mono_on zero_le_one
      ((show Continuous (fun t => max (linePt x y t) 0) by unfold linePt; fun_prop).intervalIntegrable _ _)
      ((show Continuous (linePt (max x 0) (max y 0)) by unfold linePt; fun_prop).intervalIntegrable _ _)
    intro t ht
    unfold linePt
    apply max_le
    · nlinarith [mul_le_mul_of_nonneg_left (le_max_left y 0) ht.1,
        mul_le_mul_of_nonneg_left (le_max_left x 0) (sub_nonneg.mpr ht.2)]
    · nlinarith [mul_nonneg ht.1 (le_max_right y 0),
        mul_nonneg (sub_nonneg.mpr ht.2) (le_max_right x 0)]
  unfold linePt
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((show Continuous (fun t : ℝ => t*(max y 0-max x 0)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id, smul_eq_mul]
  exact le_of_eq (by ring)

theorem chord_matrix (x : Fin d → ℝ) {H : CMatrix d} (hH : H.IsHermitian) :
    (∑ i, ∑ j, segHinge (x i) (x j) * Complex.normSq (H i j)) ≤
      ∑ i, max (x i) 0 * ((H^2) i i).re := by
  have hsq (i : Fin d) : ((H^2) i i).re = ∑ j, Complex.normSq (H i j) := by
    rw [sq, show H*H = H*Hᴴ by rw [hH.eq]]
    simp only [mul_apply, conjTranspose_apply, Complex.star_def, Complex.re_sum,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add, Complex.normSq_apply]
  have hs (i j : Fin d) : Complex.normSq (H j i) = Complex.normSq (H i j) := by
    rw [show H j i = star (H i j) from (congrArg (fun M : CMatrix d => M j i) hH.eq).symm]
    simp
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (chord_hinge (x i) (x j)) (Complex.normSq_nonneg (H i j))) ?_
  have he : (∑ i, ∑ j, max (x j) 0 * Complex.normSq (H i j)) =
      ∑ i, ∑ j, max (x i) 0 * Complex.normSq (H i j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs i j]
  simp_rw [hsq, mul_sum, show ∀ i j, (max (x i) 0 + max (x j) 0)/2 * Complex.normSq (H i j) =
    (max (x i) 0 * Complex.normSq (H i j) + max (x j) 0 * Complex.normSq (H i j))/2
      from fun _ _ => by ring]
  simp only [← sum_div, sum_add_distrib, he]
  exact le_of_eq (by ring)

variable (U : Rotation d) (y c : Fin d → ℝ)

theorem rotDiag_hinge (i : Fin d) (t : ℝ) :
    max (rotDiag U y i-t) 0 ≤ rotDiag U (fun j => max (y j-t) 0) i := by
  rw [← rotDiag_shift, rotDiag_sum, rotDiag_sum]
  exact max_le (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_left _ _)
    (Complex.normSq_nonneg _)) (sum_nonneg fun j _ => mul_nonneg (Complex.normSq_nonneg _)
      (le_max_right _ _))

theorem sqDensity_le (r : ℝ) (hc : ∀ i, c i ^ 2 ≤ r ^ 2) (t : ℝ) :
    sqDensity U y c t ≤ sqDensity U y (fun _ => r) t := by
  have h := chord_matrix (fun i => y i-t) (synth_herm (star U) c)
  rw [rotDiag_dual] at h
  have he : segEval y (synth (star U) (fun _ => r)) (fun v => max (v-t) 0) =
      ∑ i, r^2 * rotDiag U (fun j => max (y j-t) 0) i := by
    have ht := rotDiag_dual U (fun _ => r) (fun j => max (y j-t) 0)
    rw [← ht, sq, synth_mul, synth_const, synth_const]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i]
    · simp [linePt, Complex.normSq_apply]; ring
    · intro j _ hj
      simp [Matrix.one_apply_ne (Ne.symm hj)]
    · simp
  unfold sqDensity hingeLoss
  rw [he, shifted_hinge]
  refine le_trans (sub_le_sub h (le_refl _)) ?_
  simp only [← sum_sub_distrib, ← mul_sub]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i)
    (sub_nonneg.mpr (rotDiag_hinge U y i t))

end
end RefinedBMVShift
end AssembledHingeUpper

-- DensityDifferences.lean
section AssembledDensityDifferences

/-! Transport a density through arbitrary finite differences in the second coordinate. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable {l R u v : ℝ} {M : MomentArray} {D : ℝ → ℝ}

def quadDensity (l R u v : ℝ) (M : MomentArray) (D : ℝ → ℝ) :=
  ∀ k : ℕ, (∫ t in l..R, t^k * D t) = quadAt M u v k

theorem quadDensity.mul (h : quadDensity l R u v M D) (hc : Continuous D) (w z : ℝ) (n : ℕ) :
    quadDensity l R u v ((dy w z)^[n] M) (fun t => (w*t+z)^n*D t) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro k
    let D' := fun t => (w*t+z)^n*D t
    have hd : Continuous D' := by unfold D'; fun_prop
    have hi : Continuous (fun t => w*(t^(k+1)*D' t)) := by fun_prop
    have hj : Continuous (fun t => z*(t^k*D' t)) := by fun_prop
    have he : (fun t => t^k*((w*t+z)^(n+1)*D t)) =
        fun t => w*(t^(k+1)*D' t) + z*(t^k*D' t) := by
      funext t
      unfold D'
      ring
    rw [he, intervalIntegral.integral_add (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ih (k+1), ih k, Function.iterate_succ_apply']
    unfold quadAt dy
    ring

def yWeight (l R : ℝ) (γ δ : ℕ) (t : ℝ) := (t-l)^γ * (R-t)^δ
def yDiff (l R : ℝ) (γ δ : ℕ) (M : MomentArray) :=
  (dy 1 (-l))^[γ] ((dy (-1) R)^[δ] M)

variable {U : Rotation d} {y : Fin d → ℝ}
theorem quad_eq (hl : l ≤ R) (hy : ∀ i, y i ∈ Icc l R)
    (hb : ∀ i, rotDiag U y i ∈ Icc l R) (a : Fin d → ℝ) (u v : ℝ) (γ δ : ℕ) :
    quadAt (yDiff l R γ δ (mixedMoment a (synth U y))) u v 0 =
    ∫ t in l..R, yWeight l R γ δ t * sqDensity U y (fun i => u*a i+v) t := by
  have h : quadDensity l R u v (mixedMoment a (synth U y)) (sqDensity U y (fun i => u*a i+v)) :=
    density_moment hl hy hb a u v
  have hc := density_cont U y (fun i => u*a i+v)
  have e := ((h.mul hc (-1) R δ).mul (by fun_prop) 1 (-l) γ) 0
  simpa only [one_mul, neg_mul, neg_add_eq_sub, ← sub_eq_add_neg, pow_zero, yWeight,
    yDiff, mul_assoc] using e.symm

theorem yWeight_pos (γ δ : ℕ) {t : ℝ} (ht : t ∈ Icc l R) :
    0 ≤ yWeight l R γ δ t :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.1) _) (pow_nonneg (sub_nonneg.mpr ht.2) _)

theorem quad_pos (hl : l ≤ R) (hy : ∀ i, y i ∈ Icc l R)
    (hb : ∀ i, rotDiag U y i ∈ Icc l R) (a : Fin d → ℝ) (u v : ℝ) (γ δ : ℕ) :
    0 ≤ quadAt (yDiff l R γ δ (mixedMoment a (synth U y))) u v 0 := by
  rw [quad_eq hl hy hb]
  exact intervalIntegral.integral_nonneg hl fun _ ht =>
    mul_nonneg (yWeight_pos _ _ ht) (sqDensity_nonneg _ _ _ _)

theorem quad_le (hl : l ≤ R) (hy : ∀ i, y i ∈ Icc l R)
    (hb : ∀ i, rotDiag U y i ∈ Icc l R) (a : Fin d → ℝ) (u v r : ℝ)
    (hc : ∀ i, (u*a i+v)^2 ≤ r^2) (γ δ : ℕ) :
    quadAt (yDiff l R γ δ (mixedMoment a (synth U y))) u v 0 ≤
      quadAt (yDiff l R γ δ (mixedMoment a (synth U y))) 0 r 0 := by
  rw [quad_eq hl hy hb, quad_eq hl hy hb]
  simp only [zero_mul, zero_add]
  have hi (c : Fin d → ℝ) : Continuous (fun t => yWeight l R γ δ t * sqDensity U y c t) :=
    (show Continuous (yWeight l R γ δ) by unfold yWeight; fun_prop).mul (density_cont U y c)
  exact intervalIntegral.integral_mono_on hl ((hi _).intervalIntegrable _ _)
    ((hi _).intervalIntegrable _ _) fun t ht =>
      mul_le_mul_of_nonneg_left (sqDensity_le U y _ r hc t) (yWeight_pos _ _ ht)

end
end RefinedBMVShift
end AssembledDensityDifferences

-- QuadraticSigns.lean
section AssembledQuadraticSigns

/-! Unconditional Bernstein word signs on the full quadratic strip. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

variable {l R : ℝ} {M : MomentArray}

theorem quadratic_strip (hl : l < R) (h : ∀ u v, 0 ≤ quadAt M u v 0)
    (he : quadAt M 2 (-l-R) 0 ≤ quadAt M 0 (R-l) 0) (α β : ℕ) (hα : α+β ≤ 2) :
    0 ≤ (dx 1 (-l))^[α] ((dx (-1) R)^[β] M) 0 0 := by
  have h0 := h 0 1
  have h1 := h 1 (-l)
  have h2 := h (-1) R
  unfold quadAt at h0 h1 h2 he
  have hp := sub_pos.mpr hl
  have hα' : α ≤ 2 := by omega
  have hβ' : β ≤ 2 := by omega
  interval_cases α <;> interval_cases β <;> try omega
  all_goals simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, dx]
  · linarith only [h0]
  · apply nonneg_of_mul_nonneg_right _ hp
    linarith only [h2, he]
  · linarith only [h2]
  · apply nonneg_of_mul_nonneg_right _ hp
    linarith only [h1, he]
  · linarith only [he]
  · linarith only [h1]

theorem quadratic_sign {U : Rotation d} {y a : Fin d → ℝ} (hl : l < R)
    (ha : ∀ i, a i ∈ Icc l R) (hy : ∀ i, y i ∈ Icc l R)
    (hb : ∀ i, rotDiag U y i ∈ Icc l R) (α β γ δ : ℕ) (hα : α+β ≤ 2) :
    0 ≤ differenceTest (mixedMoment a (synth U y)) l R α β γ δ := by
  have hc (i : Fin d) : (2*a i+(-l-R))^2 ≤ (R-l)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (ha i).1) (sub_nonneg.mpr (ha i).2)]
  exact quadratic_strip hl (fun u v => quad_pos hl.le hy hb a u v γ δ)
    (quad_le hl.le hy hb a 2 (-l-R) (R-l) hc γ δ) α β hα

theorem quadratic_spectral {B : CMatrix d} {a : Fin d → ℝ} (hB : B.IsHermitian)
    (hl : l < R) (ha : ∀ i, a i ∈ Icc l R) (hy : ∀ i, hB.eigenvalues i ∈ Icc l R)
    (hb : ∀ i, (B i i).re ∈ Icc l R) (α β γ δ : ℕ) (hα : α+β ≤ 2) :
    0 ≤ differenceTest (mixedMoment a B) l R α β γ δ := by
  have he : synth hB.eigenvectorUnitary hB.eigenvalues = B := by
    have hh := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hh
    exact hh.symm
  have hb' : ∀ i, rotDiag hB.eigenvectorUnitary hB.eigenvalues i ∈ Icc l R := by
    unfold rotDiag
    rwa [he]
  simpa only [he] using quadratic_sign hl ha hy hb' α β γ δ hα

end
end RefinedBMVShift
end AssembledQuadraticSigns

-- MixedReduction.lean
section AssembledMixedReduction

/-! Only signs outside the two verified strips are needed. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

open scoped ComplexOrder
def MixedSigns (d : ℕ) : Prop :=
  ∀ (a : Fin d → ℝ) (B : CMatrix d), (∀ i, 0 < a i) → ∀ hB : B.PosDef,
    ∃ l R : ℝ, 0 < l ∧ l < R ∧ (∀ i, a i ∈ Icc l R) ∧
      (∀ i, hB.1.eigenvalues i ∈ Icc l R) ∧ (∀ i, (B i i).re ∈ Icc l R) ∧
      ∀ α β γ δ : ℕ, 3 ≤ α+β → 1 ≤ γ+δ →
        0 ≤ differenceTest (mixedMoment a B) l R α β γ δ

theorem countable_of_mixed (h : MixedSigns d) : CountableSigns d := by
  intro a B ha hb
  obtain ⟨l,R,hl,hr,ha',hy,hb',hs⟩ := h a B ha hb
  refine ⟨l,R,hl,hr,ha',hb',?_⟩
  intro α β γ δ
  by_cases hx : α+β ≤ 2
  · exact quadratic_spectral hb.1 hr ha' hy hb' _ _ _ _ hx
  by_cases hz : 1 ≤ γ+δ
  · exact hs α β γ δ (by omega) hz
  rw [show γ = 0 by omega, show δ = 0 by omega]
  exact segment_sign ha' hb.1 α β

open NormedSpace in
theorem quantitative_of_mixed (rep : MixedSigns d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) := by
  exact quantitative_of_smooth (smooth_of_countable (countable_of_mixed rep)) hn h hm F

theorem general_of_mixed (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (geom : MixedSigns d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_smooth d n m hd hn hm H K hH hK (smooth_of_countable (countable_of_mixed geom))

end
end RefinedBMVShift
end AssembledMixedReduction

-- GramChart.lean
section AssembledGramChart

/-! A polynomial parametrization by unrestricted real numbers. The Gram
factor avoids any appeal to continuity of ordered eigenvalues. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

open scoped ComplexOrder

abbrev Coord (d : ℕ) := Option (Fin d ⊕ Fin d × Fin d × Bool)
abbrev Params (d : ℕ) := Coord d → ℝ

def leftEnd (p : Params d) := (p none)^2
def firstDiag (p : Params d) (i : Fin d) := leftEnd p + (p (some (.inl i)))^2
def gramFactor (p : Params d) : CMatrix d := Matrix.of fun i j =>
  (p (some (.inr (i,j,false))) : ℂ) + (p (some (.inr (i,j,true))) : ℂ) * Complex.I
def secondGram (p : Params d) : CMatrix d :=
  leftEnd p • (1 : CMatrix d) + gramFactor p * (gramFactor p)ᴴ

def rightEnd (p : Params d) :=
  1 + leftEnd p + (∑ i, firstDiag p i) + (secondGram p).trace.re

def coords (r : ℝ) (x : Fin d → ℝ) (Z : CMatrix d) : Params d
  | none => r
  | some (.inl i) => x i
  | some (.inr (i,j,false)) => (Z i j).re
  | some (.inr (i,j,true)) => (Z i j).im

theorem gram_chart {a : Fin d → ℝ} {B : CMatrix d} (ha : ∀ i, 0 < a i) (hb : B.PosDef) :
    ∃ p : Params d, 0 < leftEnd p ∧ firstDiag p = a ∧ secondGram p = B ∧
      (∀ i, leftEnd p ≤ a i) ∧ (∀ i, leftEnd p ≤ hb.1.eigenvalues i) := by
  let y := hb.1.eigenvalues
  let U : Rotation d := hb.1.eigenvectorUnitary
  have he : synth U y = B := by
    have hh := hb.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hh
    exact hh.symm
  have hy (i : Fin d) : 0 < y i := hb.eigenvalues_pos i
  obtain ⟨l,hl,hla,hly⟩ : ∃ l : ℝ, 0 < l ∧ (∀ i, l ≤ a i) ∧ (∀ i, l ≤ y i) := by
    by_cases hd : Nonempty (Fin d)
    · obtain ⟨i,_,hi⟩ := Finset.exists_min_image univ (fun i => min (a i) (y i))
        (Finset.univ_nonempty_iff.mpr hd)
      exact ⟨_,lt_min (ha i) (hy i),fun j => (hi j (mem_univ _)).trans (min_le_left _ _),
        fun j => (hi j (mem_univ _)).trans (min_le_right _ _)⟩
    · exact ⟨1,one_pos,fun i => (hd ⟨i⟩).elim,fun i => (hd ⟨i⟩).elim⟩
  let x := fun i => Real.sqrt (a i-l)
  let z := fun i => Real.sqrt (y i-l)
  let Z := synth U z
  let p := coords (Real.sqrt l) x Z
  have hp : leftEnd p = l := Real.sq_sqrt hl.le
  have hZ : gramFactor p = Z := by
    ext i j
    exact Complex.re_add_im _
  refine ⟨p, hp.symm ▸ hl, ?_, ?_, by rw [hp]; exact hla, by rw [hp]; exact hly⟩
  · funext i
    change leftEnd p + (Real.sqrt (a i-l))^2 = a i
    rw [hp, Real.sq_sqrt (sub_nonneg.mpr (hla i))]
    ring
  · rw [secondGram, hp, hZ, (synth_herm U z).eq, synth_mul, ← synth_const U l, ← synth_add, ← he]
    congr 1
    funext i
    unfold z
    rw [← sq, Real.sq_sqrt (sub_nonneg.mpr (hly i))]
    ring

end
end RefinedBMVShift
end AssembledGramChart

-- GramBox.lean
section AssembledGramBox

/-! A single box computed from the parameters by polynomials. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}

open scoped ComplexOrder

theorem gram_box {a : Fin d → ℝ} {B : CMatrix d} (ha : ∀ i, 0 < a i) (hb : B.PosDef) :
    ∃ p : Params d, firstDiag p = a ∧ secondGram p = B ∧
      0 < leftEnd p ∧ leftEnd p < rightEnd p ∧
      (∀ i, a i ∈ Icc (leftEnd p) (rightEnd p)) ∧
      (∀ i, hb.1.eigenvalues i ∈ Icc (leftEnd p) (rightEnd p)) ∧
      (∀ i, (B i i).re ∈ Icc (leftEnd p) (rightEnd p)) := by
  obtain ⟨p,hl,hp,hq,hla,hly⟩ := gram_chart ha hb
  let U : Rotation d := hb.1.eigenvectorUnitary
  let y := hb.1.eigenvalues
  have he : synth U y = B := by
    have hh := hb.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hh
    exact hh.symm
  have ht : B.trace.re = ∑ i, y i := by
    simpa only [Complex.re_sum, Complex.ofReal_re, RCLike.ofReal_eq_complex_ofReal] using
      congrArg Complex.re hb.1.trace_eq_sum_eigenvalues
  have hr : rightEnd p = 1 + leftEnd p + (∑ i, a i) + ∑ i, y i := by
    rw [rightEnd, hp, hq, ht]
  have hsa := fun i (_ : i ∈ (univ : Finset (Fin d))) => (ha i).le
  have hsy : ∀ i ∈ Finset.univ, 0 ≤ y i := fun i _ => (hb.eigenvalues_pos i).le
  have hpa := sum_nonneg hsa
  have hpy := sum_nonneg hsy
  have hY (i : Fin d) : y i ∈ Icc (leftEnd p) (rightEnd p) :=
    ⟨hly i,by linarith [single_le_sum hsy (mem_univ i)]⟩
  refine ⟨p,hp,hq,hl,by linarith,fun i => ⟨hla i,by linarith [single_le_sum hsa (mem_univ i)]⟩,
    hY,?_⟩
  intro i
  rw [← he]
  change rotDiag U y i ∈ _
  rw [rotDiag_sum]
  constructor
  · calc
      _ = ∑ j, Complex.normSq ((U : CMatrix d) i j) * leftEnd p := by
        rw [← sum_mul, rotDiag_one, one_mul]
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hY j).1 (Complex.normSq_nonneg _)
  · calc
      _ ≤ ∑ j, Complex.normSq ((U : CMatrix d) i j) * rightEnd p :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hY j).2 (Complex.normSq_nonneg _)
      _ = _ := by rw [← sum_mul, rotDiag_one, one_mul]

end
end RefinedBMVShift
end AssembledGramBox

-- SeparateLevels.lean
section AssembledSeparateLevels

/-! A common box with room to perturb the first levels. All word signs
pass to the limit one test at a time, including repeated first levels. -/
namespace RefinedBMVShift
open Polynomial Filter Topology Set
noncomputable section
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open scoped ComplexOrder
variable {d : ℕ} {a : Fin d → ℝ} {B : CMatrix d} {l R : ℝ}

def separateAt (a : Fin d → ℝ) (t : ℝ) (i : Fin d) := a i+t*(i.val:ℝ)

theorem eventually_distinct (a : Fin d → ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (separateAt a t) := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → separateAt a t i ≠ separateAt a t j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : a i = a j
    · filter_upwards [eventually_mem_nhdsWithin] with t ht hij hh
      have ht' : 0 < t := ht
      rw [separateAt, separateAt, h] at hh
      have he := mul_left_cancel₀ ht'.ne' (add_left_cancel hh)
      exact hij (Fin.ext (by exact_mod_cast he))
    · have hc : Continuous (fun t => separateAt a t i - separateAt a t j) := by unfold separateAt; fun_prop
      have hn : separateAt a 0 i - separateAt a 0 j ≠ 0 := by simpa [separateAt] using sub_ne_zero.mpr h
      have hp := (hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
        (isOpen_ne.mem_nhds hn)
      filter_upwards [hp] with t ht _
      exact sub_ne_zero.mp ht
  filter_upwards [he] with t ht
  exact fun i j e => Classical.byContradiction fun hij => ht i j hij e

theorem signs_of_distinct (ha : ∀ i, a i ∈ Ioo l R)
    (h : ∀ b : Fin d → ℝ, Function.Injective b → (∀ i, b i ∈ Ioo l R) →
      wordSigns (mixedMoment b B) l R) : wordSigns (mixedMoment a B) l R := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, separateAt a t i ∈ Ioo l R := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun t => separateAt a t i) := by unfold separateAt; fun_prop
    exact (hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (isOpen_Ioo.mem_nhds (by simpa [separateAt] using ha i))
  intro α β γ δ
  have hc := continuous_test (a := separateAt a) (B := fun _ => B)
    (l := fun _ => l) (R := fun _ => R) (by unfold separateAt; fun_prop)
    continuous_const continuous_const continuous_const α β γ δ
  have hz : separateAt a 0 = a := by funext i; simp [separateAt]
  rw [← hz]
  apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi 0) (x := 0))
  filter_upwards [he, eventually_distinct a] with t ht hs
  exact h _ hs ht α β γ δ

theorem synth_psd (U : Rotation d) (a b : Fin d → ℝ) (h : ∀ i, b i ≤ a i) :
    (synth U a - synth U b).PosSemidef := by
  have he : (diagR a - diagR b).PosSemidef := by
    rw [diagR, diagR, diagonal_sub]
    apply posSemidef_diagonal_iff.mpr
    intro i
    rw [← Complex.ofReal_sub]
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (h i),rfl⟩
  have hh := he.mul_mul_conjTranspose_same (U : CMatrix d)
  rwa [Matrix.mul_sub, Matrix.sub_mul, ← star_eq_conjTranspose] at hh

end
end RefinedBMVShift
end AssembledSeparateLevels

-- AlgebraicCut.lean
section AssembledAlgebraicCut

/-! Both BMV bounds from simple-spectrum coefficient identities alone.
The positivity of the cut moments is proved in AlgebraicSigns. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix Finset MeasureTheory Set
noncomputable section
variable {d : ℕ}
open scoped ComplexOrder

theorem countable_of_cut (h : CutExpansion d) : CountableSigns d := by
  intro a B ha hb
  obtain ⟨p,_,_,hl,hr,ha',hy,hb'⟩ := gram_box ha hb
  let l := leftEnd p / 2
  let R := rightEnd p + 1
  have hp : 0 < l := half_pos hl
  have hbox {x : ℝ} (hx : x ∈ Icc (leftEnd p) (rightEnd p)) : x ∈ Ioo l R := by
    unfold l R
    constructor <;> linarith [hx.1,hx.2]
  refine ⟨l,R,hp,by unfold l R; linarith,fun i => Ioo_subset_Icc_self (hbox (ha' i)),
    fun i => Ioo_subset_Icc_self (hbox (hb' i)),?_⟩
  apply signs_of_distinct (fun i => hbox (ha' i))
  intro b hi hbi
  obtain ⟨c,hc⟩ := h b B hi (fun i => hp.trans (hbi i).1) hb
  let U : Rotation d := hb.1.eigenvectorUnitary
  have he : synth U hb.1.eigenvalues = B := by
    have hh := hb.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hh
    exact hh.symm
  apply hc.signs hp hbi hb.1
  · have ht := synth_psd U hb.1.eigenvalues (fun _ => l) (fun i => (hbox (hy i)).1.le)
    rwa [he,synth_const] at ht
  · have ht := synth_psd U (fun _ => R) hb.1.eigenvalues (fun i => (hbox (hy i)).2.le)
    rwa [he,synth_const] at ht

open NormedSpace in
theorem quantitative_of_cut (rep : CutExpansion d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) := by
  exact quantitative_of_smooth (smooth_of_countable (countable_of_cut rep)) hn h hm F

theorem general_of_cut (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (geom : CutExpansion d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_smooth d n m hd hn hm H K hH hK (smooth_of_countable (countable_of_cut geom))

end
end RefinedBMVShift
end AssembledAlgebraicCut

-- CutReversion.lean
section AssembledCutReversion

/-! A coefficient change of variables for the reciprocal quotient roots.
This is a formal Lagrange inversion argument using a single shift. -/
namespace RefinedBMVShift
open PowerSeries
noncomputable section

variable {h g : PowerSeries ℝ}

def cutJac (g h : PowerSeries ℝ) := 1 - X * derivative ℝ g * h

theorem jac_zero (he : h*g = 1) (m : ℕ) :
    coeff (m+1) (g^(m+1)*cutJac g h) = 0 := by
  have e : g^(m+1)*cutJac g h = g^(m+1)-X*(g^m*derivative ℝ g) := by
    unfold cutJac
    rw [mul_sub, mul_one]
    congr 1
    rw [pow_succ]
    calc
      _ = X*(g^m*derivative ℝ g)*(h*g) := by ring
      _ = _ := by rw [he,mul_one]
  have hd := coeff_derivative (g^(m+1)) m
  rw [derivative_pow, Nat.add_sub_cancel, mul_assoc,
    ← map_natCast (C : ℝ →+* PowerSeries ℝ), coeff_C_mul, Nat.cast_succ] at hd
  rw [e,map_sub,coeff_succ_X_mul,sub_eq_zero]
  apply mul_left_cancel₀ (by positivity : (m:ℝ)+1 ≠ 0)
  rw [hd, mul_comm]

theorem change_coeff (he : h*g = 1) (m : ℕ) (f : PowerSeries ℝ) :
    coeff m (subst (X*h) f * g^m * cutJac g h) = coeff m f := by
  have hs : HasSubst (X*h) := HasSubst.of_constantCoeff_zero' (by simp)
  obtain ⟨p,hp⟩ : ∃ p : PowerSeries ℝ, f = X*p+C (constantCoeff f) := by
    exact ⟨_, (eq_shift_mul_X_add_const f).trans (by rw [mul_comm _ X])⟩
  induction m generalizing f p with
  | zero =>
    rw [hp,subst_add hs,subst_mul hs,subst_X hs,subst_C]
    change coeff 0 (((X*h)*subst (X*h) p + C (constantCoeff f))*g^0*cutJac g h) = _
    simp [cutJac]
  | succ m ih =>
    have ih' : coeff m (subst (X*h) p * g^m * cutJac g h) = coeff m p := by
      exact ih p _ ((eq_shift_mul_X_add_const p).trans (by rw [mul_comm _ X]))
    rw [hp,subst_add hs,subst_mul hs,subst_X hs,subst_C]
    change coeff (m+1) (((X*h)*subst (X*h) p + C (constantCoeff f))*g^(m+1)*cutJac g h) = _
    have hx : (X*h)*subst (X*h) p * g^(m+1)*cutJac g h =
        X*(subst (X*h) p * g^m * cutJac g h) := by
      rw [pow_succ]
      calc
        _ = X*(subst (X*h) p * g^m * cutJac g h)*(h*g) := by ring
        _ = _ := by rw [he,mul_one]
    rw [add_mul, add_mul, hx, map_add, coeff_succ_X_mul, ih', mul_assoc (C _),
      coeff_C_mul, jac_zero he, map_add, coeff_succ_X_mul]
    simp

theorem reciprocal_coeff {f : PowerSeries ℝ} (he : h*g = 1) (hf : subst (X*h) f = h) (k : ℕ) :
    coeff (k+2) (f^(k+1)) = -((k:ℝ)+1)*coeff (k+2) g := by
  have hs : HasSubst (X*h) := HasSubst.of_constantCoeff_zero' (by simp)
  have hpow : h^(k+1)*g^(k+2) = g := by
    rw [pow_succ g (k+1), ← mul_assoc, ← mul_pow, he, one_pow, one_mul]
  have hj : g*cutJac g h = g-X*derivative ℝ g := by
    unfold cutJac
    rw [mul_sub, mul_one]
    congr 1
    calc
      _ = X*derivative ℝ g*(h*g) := by ring
      _ = _ := by rw [he,mul_one]
  rw [← change_coeff he, subst_pow hs, hf, hpow, hj, map_sub, coeff_succ_X_mul, coeff_derivative]
  push_cast
  ring

end
end RefinedBMVShift
end AssembledCutReversion

-- LevelSeries.lean
section AssembledLevelSeries

/-! Compute the entries of a principal-part table from a formal
eigenvalue series. The boundary coefficient depends only on its slope. -/
namespace RefinedBMVShift
open PowerSeries
noncomputable section

open Finset
variable {L : PowerSeries ℝ} {a : ℝ}

def levelCoeff (L : PowerSeries ℝ) (a : ℝ) (k r : ℕ) :=
  coeff (k+1) (derivative ℝ L * (L-C a)^r)

theorem subtract_level (ha : constantCoeff L = a) :
    ∃ p : PowerSeries ℝ, L - C a = p*X ∧ constantCoeff p = coeff 1 L := by
  refine ⟨mk (fun n => coeff (n+1) L), ?_, ?_⟩
  · rw [sub_eq_iff_eq_add, ← ha]
    exact eq_shift_mul_X_add_const L
  · rw [← coeff_zero_eq_constantCoeff, coeff_mk]

theorem level_highest (ha : constantCoeff L = a) (k : ℕ) :
    levelCoeff L a k (k+1) = (coeff 1 L)^(k+2) := by
  obtain ⟨p,hp,hc⟩ := subtract_level ha
  rw [levelCoeff, hp, mul_pow, ← mul_assoc, coeff_mul_X_pow', if_pos (le_refl _),
    tsub_self, coeff_zero_eq_constantCoeff, map_mul, map_pow, hc]
  have hD : constantCoeff (derivative ℝ L) = coeff 1 L := by
    rw [← coeff_zero_eq_constantCoeff, coeff_derivative]
    simp
  rw [hD,pow_succ' _ (k+1)]

theorem level_zero (ha : constantCoeff L = a) {r k : ℕ} (hr : k+1 < r) :
    levelCoeff L a k r = 0 := by
  obtain ⟨p,hp,_⟩ := subtract_level ha
  rw [levelCoeff, hp, mul_pow, ← mul_assoc, coeff_mul_X_pow', if_neg hr.not_ge]

theorem level_expand (L : PowerSeries ℝ) (a t : ℝ) (n k : ℕ) :
    coeff (k+1) (derivative ℝ L * (L-C t)^n) =
      ∑ r ∈ range (n+1), levelCoeff L a k r * ((n.choose r:ℝ)*(a-t)^(n-r)) := by
  rw [show L-C t = (L-C a)+C (a-t) by rw [map_sub]; ring, add_pow, Finset.mul_sum, map_sum]
  refine sum_congr rfl fun r _ => ?_
  have he : derivative ℝ L * ((L-C a)^r * C (a-t)^(n-r) * (n.choose r : PowerSeries ℝ)) =
      C ((n.choose r:ℝ)*(a-t)^(n-r)) * (derivative ℝ L * (L-C a)^r) := by
    rw [map_mul, map_natCast, map_pow]
    ring
  rw [he, coeff_C_mul, levelCoeff, mul_comm]

theorem level_truncated (ha : constantCoeff L = a) (j k : ℕ) :
    coeff (k+1) (derivative ℝ L * L^(j+k+1)) =
      ∑ r ∈ range (k+2), levelCoeff L a k r * (((j+k+1).choose r:ℝ)*a^(j+k+1-r)) := by
  have he := level_expand L a 0 (j+k+1) k
  simp only [map_zero, sub_zero] at he
  rw [he]
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro r _ h
  rw [level_zero ha (k := k) (r := r) (by rw [mem_range] at h; omega), zero_mul]

theorem level_power (L : PowerSeries ℝ) (n k : ℕ) :
    ((n:ℝ)+1)*coeff (k+1) (derivative ℝ L * L^n) =
      ((k:ℝ)+2)*coeff (k+2) (L^(n+1)) := by
  have h := coeff_derivative (L^(n+1)) (k+1)
  rw [derivative_pow, Nat.add_sub_cancel, mul_assoc,
    ← map_natCast (C : ℝ →+* PowerSeries ℝ), coeff_C_mul, Nat.cast_succ, Nat.cast_succ,
    mul_comm (L^n)] at h
  rw [h]
  ring

theorem level_reciprocal (t : ℝ) {h g : PowerSeries ℝ} (he : h*g = 1)
    (hf : subst (X*h) (L-C t) = h) (k : ℕ) :
    coeff (k+1) (derivative ℝ L * (L-C t)^k) =
      -((k:ℝ)+2)*coeff (k+2) g := by
  have hp := level_power (L-C t) k k
  rw [map_sub, derivative_C, sub_zero, reciprocal_coeff he hf] at hp
  apply mul_left_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0)
  rw [hp]
  ring

end
end RefinedBMVShift
end AssembledLevelSeries

-- TraceSeries.lean
section AssembledTraceSeries

/-! The trace identities of ordinary eigenvalue power series imply
every global coefficient condition for the cut table. -/
namespace RefinedBMVShift
open PowerSeries Finset OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {L : Fin d → PowerSeries ℝ} {a : Fin d → ℝ} {B : CMatrix d}

def traceSeries (a : Fin d → ℝ) (B : CMatrix d) (L : Fin d → PowerSeries ℝ) :=
  ∀ n m : ℕ, (∑ i, coeff m ((L i)^n)) =
    (n.choose m:ℝ) * averageTrace (n-m) m (diagR a) B

def seriesTable (a : Fin d → ℝ) (L : Fin d → PowerSeries ℝ) (k : ℕ) (i : Fin d) :=
  levelCoeff (L i) (a i) k

theorem series_mark (h : traceSeries a B L) (n k : ℕ) :
    (∑ i, coeff (k+1) (derivative ℝ (L i) * L i^n)) =
      (n.choose (k+1):ℝ) * averageTrace (n-(k+1)) (k+2) (diagR a) B := by
  apply mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
  rw [Finset.mul_sum]
  simp_rw [level_power]
  rw [← Finset.mul_sum, h, show n+1-(k+2) = n-(k+1) by omega]
  have e : ((k:ℝ)+2) * ((n+1).choose (k+2):ℝ) =
      ((n:ℝ)+1) * (n.choose (k+1):ℝ) := by
    have he := Nat.add_one_mul_choose_eq n (k+1)
    have ht := congrArg (fun t : ℕ => (t:ℝ)) he
    push_cast at ht
    linarith
  rw [← mul_assoc, ← mul_assoc, e]

theorem series_below (h : traceSeries a B L) (k : ℕ) (t : ℝ) :
    (∑ i, ∑ r ∈ range (k+1), seriesTable a L k i r *
      ((k.choose r:ℝ)*(a i-t)^(k-r))) = 0 := by
  have he (i : Fin d) :
      (∑ r ∈ range (k+1), seriesTable a L k i r * ((k.choose r:ℝ)*(a i-t)^(k-r))) =
      ∑ r ∈ range (k+1), coeff (k+1) (derivative ℝ (L i) * L i^r) *
        ((k.choose r:ℝ)*(0-t)^(k-r)) := by
    unfold seriesTable
    rw [← level_expand]
    simpa only [levelCoeff, map_zero, sub_zero] using level_expand (L i) 0 t k k
  simp_rw [he]
  rw [sum_comm]
  apply sum_eq_zero
  intro r hr
  rw [← sum_mul, series_mark h, Nat.choose_eq_zero_of_lt (mem_range.mp hr), Nat.cast_zero,
    zero_mul, zero_mul]

theorem series_pole_sum (h : traceSeries a B L) (hc : ∀ i, constantCoeff (L i) = a i)
    (j k : ℕ) :
    (∑ i, poleSum (a i) (seriesTable a L k i) j k) =
      ((j+k+1).choose (k+1):ℝ)*averageTrace j (k+2) (diagR a) B := by
  have he (i : Fin d) : poleSum (a i) (seriesTable a L k i) j k =
      coeff (k+1) (derivative ℝ (L i) * L i^(j+k+1)) := (level_truncated (hc i) j k).symm
  simp_rw [he]
  rw [series_mark h, show j+k+1-(k+1)=j by omega]

end
end RefinedBMVShift
end AssembledTraceSeries

-- FirstSlope.lean
section AssembledFirstSlope

/-! For a simple first spectrum the ordinary trace power series determine
each slope. No differentiable eigenvector selection is involved. -/
namespace RefinedBMVShift
open PowerSeries Finset OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {L : Fin d → PowerSeries ℝ} {a : Fin d → ℝ} {B : CMatrix d}

theorem first_series_power (f : PowerSeries ℝ) (n : ℕ) :
    coeff 1 (f^(n+1)) = ((n:ℝ)+1) * coeff 1 f * (constantCoeff f)^n := by
  have e := coeff_derivative (f^(n+1)) 0
  rw [derivative_pow, Nat.add_sub_cancel, coeff_zero_eq_constantCoeff,
    map_mul, map_mul, map_pow, map_natCast] at e
  have he : constantCoeff (derivative ℝ f) = coeff 1 f := by
    rw [← coeff_zero_eq_constantCoeff, coeff_derivative]
    simp
  rw [he] at e
  simp only [Nat.cast_succ, Nat.cast_zero, zero_add, mul_one] at e
  rw [← e]
  ring

theorem first_slope (hi : Function.Injective a) (hc : ∀ i, constantCoeff (L i) = a i)
    (ht : traceSeries a B L) (i : Fin d) : coeff 1 (L i) = (B i i).re := by
  let v := fun i => coeff 1 (L i) - (B i i).re
  have he : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
    intro j
    have hh := ht (j.val+1) 1
    have hw := sub_eq_zero.mp (loss_one a B j.val)
    simp only [first_series_power, hc, Nat.add_sub_cancel, Nat.choose_one_right, Nat.cast_succ,
      hw, pow_one, mul_assoc, ← Finset.mul_sum] at hh
    have hh' := mul_left_cancel₀ (by positivity : (j.val:ℝ)+1 ≠ 0) hh
    simp only [v, sub_mul, sum_sub_distrib, hh']
    exact sub_eq_zero.mpr (sum_congr rfl fun i _ => mul_comm _ _)
  exact sub_eq_zero.mp (congrFun he i)

end
end RefinedBMVShift
end AssembledFirstSlope

-- OrdinarySeries.lean
section AssembledOrdinarySeries

/-! Traces of ordinary powers as formal series determine the whole word
array. All variables in the spectral input refer to one pencil. -/
namespace RefinedBMVShift
open PowerSeries Finset OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {L : Fin d → PowerSeries ℝ} {a : Fin d → ℝ} {B : CMatrix d}

def ordinarySeries (A B : CMatrix d) (L : Fin d → PowerSeries ℝ) :=
  ∀ n : ℕ, ∃ p : Polynomial ℝ, (∀ s : ℝ, p.eval s = ((A+s • B)^n).trace.re) ∧
    (∑ i, L i^n) = (p : PowerSeries ℝ)

open Polynomial in
theorem ordinary_coeff (A B : CMatrix d) (n m : ℕ) (p : Polynomial ℝ)
    (hp : ∀ s : ℝ, p.eval s = ((A+s • B)^n).trace.re) :
    p.coeff m = (n.choose m:ℝ)*averageTrace (n-m) m A B := by
  let v := fun i => (n.choose i:ℝ)*averageTrace (n-i) i A B
  have h : p = ∑ i ∈ range (n+1), Polynomial.C (v i) * Polynomial.X^i := by
    apply Polynomial.funext
    intro s
    have he : (fun z : ℝ × ℝ => (1*z.1+s*z.2)^n) =
        ∑ i ∈ range (n+1), ((n.choose i:ℝ)*s^i) • mon (n-i) i := by
      funext z
      rw [one_mul, add_comm, add_pow, Finset.sum_apply]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, mon, mul_pow]
      ring
    rw [hp, ← one_smul ℝ A, ← wordDual_power A B, he, map_sum]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, wordDual_mon, smul_eq_mul]
    unfold v
    ring
  rw [h, finsetSum_coeff]
  change _ = v m
  by_cases hm : m ≤ n
  · simp [Nat.lt_succ_of_le hm]
  · have he : v m = 0 := by simp [v,Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)]
    simp [show ¬ m < n+1 by omega, he]

theorem ordinary_trace (h : ordinarySeries (diagR a) B L) : traceSeries a B L := by
  intro n m
  obtain ⟨p,hp,he⟩ := h n
  rw [← map_sum, he, ← ordinary_coeff _ _ _ _ _ hp]
  simp

end
end RefinedBMVShift
end AssembledOrdinarySeries

-- LevelCut.lean
section AssembledLevelCut

/-! Lagrange inversion identifies the cut table with the coefficient of
the selected quotient roots. The negative sign comes from reversion. -/
namespace RefinedBMVShift
open PowerSeries Finset OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {L : Fin d → PowerSeries ℝ} {a : Fin d → ℝ} {B : CMatrix d}

variable {t : ℝ} {h g : Fin d → PowerSeries ℝ}

def reciprocalData (L h g : Fin d → PowerSeries ℝ) (t : ℝ) :=
  ∀ i, h i*g i = 1 ∧ subst (X*h i) (L i-C t) = h i

theorem piece_from_series (he : reciprocalData L h g t) (ht : 0 < t)
    (i : Fin d) (k : ℕ) :
    cutPiece (a i) (seriesTable a L k i) k t =
      -((k:ℝ)+2)*(if t ≤ a i then coeff (k+2) (g i) else 0) := by
  unfold cutPiece
  by_cases hn : t ≤ a i
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 (a i) from ⟨ht,hn⟩), if_pos hn]
    unfold seriesTable
    rw [← level_expand, level_reciprocal t (he i).1 (he i).2]
  · rw [Set.indicator_of_notMem (show t ∉ Set.Ioc 0 (a i) from fun e => hn e.2),
      if_neg hn, mul_zero]

theorem table_from_series (he : reciprocalData L h g t) (ht : 0 < t) (ha : ∀ i, a i ≠ t) :
    cutTable a (seriesTable a L) t = fun k =>
      -(∑ i, if t < a i then coeff (k+2) (g i) else 0) := by
  funext k
  have hh (i : Fin d) : t ≤ a i ↔ t < a i := ⟨fun e => lt_of_le_of_ne e (ha i).symm, le_of_lt⟩
  simp only [cutTable, piece_from_series he ht, hh, ← Finset.mul_sum]
  field_simp

end
end RefinedBMVShift
end AssembledLevelCut

-- BranchTails.lean
section AssembledBranchTails

/-! Combine individual expansions only after selecting the appropriate
side of the cut. Every finite sum preserves the uniform remainder. -/
namespace RefinedBMVShift
open PowerSeries Finset OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {L : Fin d → PowerSeries ℝ} {a : Fin d → ℝ} {B : CMatrix d}

variable {r : ℂ → Fin d → ℂ} {g h : Fin d → PowerSeries ℝ} {t : ℝ}

def branchTail (f : ℂ → ℂ) (g : PowerSeries ℝ) :=
  ∀ k : ℕ, ∃ H : Polynomial ℂ, realAxis H ∧
    upperTail (fun z => z^k * f z - H.eval z) (-(coeff (k+2) g))

def upperChoice (r : ℂ → Fin d → ℂ) (a : Fin d → ℝ) (t : ℝ) :=
  ∃ R : ℝ, ∀ z : ℂ, 0 < z.im → R < ‖z‖ → ∀ i, 0 < (r z i).im ↔ t < a i

theorem branchTail.sum (h : ∀ i, branchTail (fun z => r z i) (g i)) (s : Finset (Fin d)) :
    ∀ k : ℕ, ∃ H : Polynomial ℂ, realAxis H ∧
      upperTail (fun z => z^k * (∑ i ∈ s, r z i) - H.eval z)
        (-(∑ i ∈ s, coeff (k+2) (g i))) := by
  intro k
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,by intro z _; simp,?_⟩
    intro ε he
    exact ⟨0,fun z _ _ => by simpa using he⟩
  | @insert i s hi ih =>
    obtain ⟨H,hH,ht⟩ := ih
    obtain ⟨A,hA,ha⟩ := h i k
    refine ⟨A+H,?_,?_⟩
    · intro z hz
      simp only [Polynomial.eval_add, Complex.add_im, hA z hz, hH z hz, add_zero]
    · have he := ha.linear ht 1 1
      simp only [Complex.ofReal_one,one_mul] at he
      simp only [sum_insert hi, Polynomial.eval_add, mul_add, neg_add, ← sub_add_sub_comm]
      exact he

theorem branch_combination (ht : 0 < t) (ha : ∀ i, a i ≠ t)
    (he : reciprocalData L h g t) (hc : upperChoice r a t)
    (hs : ∀ i, branchTail (fun z => r z i) (g i)) :
    tailMoments r 1 (cutTable a (seriesTable a L) t) := by
  intro k
  obtain ⟨H,hH,hq⟩ := branchTail.sum hs (univ.filter (fun i => t < a i)) k
  refine ⟨H,hH,?_⟩
  obtain ⟨R,hR⟩ := hc
  simp only [table_from_series he ht ha, ← Finset.sum_filter]
  intro ε hε
  obtain ⟨S,hS⟩ := hq ε hε
  refine ⟨max R S,fun z hz hw => ?_⟩
  have he' := hR z hz (lt_of_le_of_lt (le_max_left _ _) hw)
  have hset : upperSet (r z) = univ.filter (fun i => t < a i) :=
    Finset.ext fun i => by simp [upperSet, he' i]
  rw [weighted, upper_eq, hset, mul_one, Polynomial.eval_pow, Polynomial.eval_X]
  exact hS z hz (lt_of_le_of_lt (le_max_right _ _) hw)

end
end RefinedBMVShift
end AssembledBranchTails

-- SimpleSeries.lean
section AssembledSimpleSeries

/-! Reduction of both bounds to local expansions at simple spectrum.
The input contains no moment sign, integral formula or global choice
of continuous roots. -/
namespace RefinedBMVShift
open PowerSeries Finset OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {L : Fin d → PowerSeries ℝ} {a : Fin d → ℝ} {B : CMatrix d}
open scoped ComplexOrder

structure LocalBranches (a : Fin d → ℝ) (B : CMatrix d) (L : Fin d → PowerSeries ℝ) : Prop where
  start : ∀ i, constantCoeff (L i) = a i
  ordinary : ordinarySeries (diagR a) B L
  cuts : ∀ t : ℝ, 0 < t → (∀ i, a i ≠ t) → ∃ (r : ℂ → Fin d → ℂ) (h g : Fin d → PowerSeries ℝ),
    quotientRoots (inverseCut a t) B r ∧ reciprocalData L h g t ∧ upperChoice r a t ∧
    ∀ i, branchTail (fun z => r z i) (g i)

def SimpleSeries (d : ℕ) : Prop :=
  ∀ (a : Fin d → ℝ) (B : CMatrix d), Function.Injective a → (∀ i, 0 < a i) →
    B.PosDef → ∃ L, LocalBranches a B L

theorem cut_of_series (rep : SimpleSeries d) : CutExpansion d := by
  intro a B hi ha hb
  obtain ⟨L,hL⟩ := rep a B hi ha hb
  have hs := ordinary_trace hL.ordinary
  refine ⟨seriesTable a L,?_,series_below hs,series_pole_sum hs hL.start,?_⟩
  · intro k i
    rw [seriesTable, level_highest (hL.start i), first_slope hi hL.start hs i]
  · intro t ht hn
    obtain ⟨r,f,g,hr,he,hc,hg⟩ := hL.cuts t ht hn
    exact ⟨r,hr,branch_combination ht hn he hc hg⟩

open NormedSpace in
theorem quantitative_of_series (rep : SimpleSeries d)
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) := by
  exact quantitative_of_cut (cut_of_series rep) hn h hm F

theorem general_of_series (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (geom : SimpleSeries d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_cut d n m hd hn hm H K hH hK (cut_of_series geom)

end
end RefinedBMVShift
end AssembledSimpleSeries

-- SeriesFixed.lean
section AssembledSeriesFixed

namespace RefinedBMVShift
open PowerSeries Finset
noncomputable section
variable {d : ℕ}

def agrees (n : ℕ) (x y : PowerSeries ℂ) := ∀ k, k < n → coeff k x = coeff k y

theorem agrees.mul {n : ℕ} {x y a b : PowerSeries ℂ}
    (h : agrees n x y) (g : agrees n a b) : agrees n (x*a) (y*b) := by
  intro k hk
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  have e := Finset.mem_antidiagonal.mp hij
  rw [h _ (by omega),g _ (by omega)]

theorem agrees.sub {n : ℕ} {x y a b : PowerSeries ℂ}
    (h : agrees n x y) (g : agrees n a b) : agrees n (x-a) (y-b) := by
  intro k hk
  rw [map_sub,map_sub,h k hk,g k hk]

theorem agrees.sum {n : ℕ} {x y : Fin d → PowerSeries ℂ}
    (h : ∀ i, agrees n (x i) (y i)) : agrees n (∑ i, x i) (∑ i, y i) := by
  intro k hk
  rw [map_sum,map_sum]
  exact sum_congr rfl fun i _ => h i k hk

theorem agrees.step {n : ℕ} {x y : PowerSeries ℂ} (a : PowerSeries ℂ)
    (h : agrees n x y) : agrees (n+1) (a+X*x) (a+X*y) := by
  rintro (_|k) hk
  · simp
  · rw [map_add,map_add,coeff_succ_X_mul,coeff_succ_X_mul,h k (by omega)]

theorem fixed_series (F : (Fin d → PowerSeries ℂ) → Fin d → PowerSeries ℂ)
    (hf : ∀ n x y, (∀ i, agrees n (x i) (y i)) → ∀ i, agrees (n+1) (F x i) (F y i)) :
    ∃ x, F x = x := by
  let v (n : ℕ) := F^[n] 0
  have hs (n : ℕ) : v (n+1) = F (v n) := Function.iterate_succ_apply' _ _ _
  have hr (n m : ℕ) (hn : n ≤ m) : ∀ i, agrees n (v n i) (v m i) := by
    induction n generalizing m with
    | zero => exact fun i k hk => by omega
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m => rw [hs,hs m]; exact hf n _ _ (ih m (by omega))
  let x (i : Fin d) := mk (fun k => coeff k (v (k+1) i))
  have hx (n : ℕ) (i : Fin d) : agrees n (x i) (v n i) := by
    intro k hk
    unfold x
    rw [coeff_mk]
    exact hr (k+1) n hk i k (Nat.lt_succ_self _)
  refine ⟨x,?_⟩
  funext i
  ext k
  rw [hf k _ _ (hx k) i k (Nat.lt_succ_self _), ← hs]
  simp [x]

end
end RefinedBMVShift
end AssembledSeriesFixed

-- SeriesVector.lean
section AssembledSeriesVector

/-! Solve for a column with j-th component one, by iteration modulo
successive powers of X. The scalar correction is the j-th row of B times
that column. -/
namespace RefinedBMVShift
open PowerSeries Finset Matrix OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B : CMatrix d}

def rowSeries (B : CMatrix d) (v : Fin d → PowerSeries ℂ) (i : Fin d) :=
  ∑ k, C (B i k) * v k

def pencilSeries (a : Fin d → ℝ) (B : CMatrix d) : Matrix (Fin d) (Fin d) (PowerSeries ℂ) :=
  diagonal (fun i => C (a i : ℂ)) + (X : PowerSeries ℂ) • B.map (C : ℂ →+* PowerSeries ℂ)

theorem series_vector (hi : Function.Injective a) (B : CMatrix d) (j : Fin d) :
    ∃ (v : Fin d → PowerSeries ℂ) (μ : PowerSeries ℂ),
      (∀ i, constantCoeff (v i) = if i = j then 1 else 0) ∧
      constantCoeff μ = (a j : ℂ) ∧ ∀ i, (pencilSeries a B *ᵥ v) i = v i*μ := by
  let F (v : Fin d → PowerSeries ℂ) (i : Fin d) :=
    (if i = j then 1 else 0) + X*(C ((a j - a i : ℂ)⁻¹) *
      (rowSeries B v i - v i * rowSeries B v j))
  have hF : ∃ x, F x = x := by
    apply fixed_series
    intro n x y h i
    have hr (k) : agrees n (rowSeries B x k) (rowSeries B y k) :=
      agrees.sum fun l => agrees.mul (fun _ _ => rfl) (h l)
    exact agrees.step _ (agrees.mul (fun _ _ => rfl) ((hr i).sub ((h i).mul (hr j))))
  obtain ⟨v,hv⟩ := hF
  refine ⟨v,C (a j : ℂ) + X*rowSeries B v j,?_,by simp,?_⟩
  · intro i
    rw [← congrFun hv i]
    by_cases h : i = j <;> simp [F,h]
  intro i
  have e := congrFun hv i
  change (if i = j then 1 else 0) + X*(C ((a j - a i : ℂ)⁻¹) *
    (rowSeries B v i - v i * rowSeries B v j)) = v i at e
  rw [pencilSeries, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply,
    mulVec_diagonal]
  change C (a i : ℂ) * v i + X*rowSeries B v i = _
  by_cases hij : i = j
  · subst i
    simp at e
    rw [← e]
    ring
  · have hn : (a j - a i : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi.ne (Ne.symm hij))
    rw [if_neg hij, zero_add] at e
    have hh := congrArg (fun y => C (a j - a i : ℂ) * y) e
    rw [mul_left_comm, ← mul_assoc (C _), ← map_mul, mul_inv_cancel₀ hn, map_one,
      one_mul, map_sub] at hh
    linear_combination hh

end
end RefinedBMVShift
end AssembledSeriesVector

-- SeriesReality.lean
section AssembledSeriesReality

/-! Reality follows by applying conjugation to the formal eigenvector
equation. The Gram factor is a unit because the vector starts at e_j. -/
namespace RefinedBMVShift
open PowerSeries Finset Matrix OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B : CMatrix d}

def toComplexSeries := PowerSeries.map Complex.ofRealHom

theorem real_vector (hi : Function.Injective a) (hb : B.IsHermitian) (j : Fin d) :
    ∃ (v : Fin d → PowerSeries ℂ) (L : PowerSeries ℝ),
      (∀ i, constantCoeff (v i) = if i = j then 1 else 0) ∧
      constantCoeff L = a j ∧ ∀ i, (pencilSeries a B *ᵥ v) i = v i * toComplexSeries L := by
  obtain ⟨v,μ,hv,hm,he⟩ := series_vector hi B j
  let c := PowerSeries.map (starRingEnd ℂ)
  let A := pencilSeries a B
  have hA (i k : Fin d) : c (A i k) = A k i := by
    have h : starRingEnd ℂ (B i k) = B k i := hb.apply _ _
    by_cases e : i = k
    · subst i
      simp [A,pencilSeries,c,h]
    · simp [A,pencilSeries,c,h,e,Ne.symm e]
  let s := ∑ i, c (v i)*v i
  have hs : s ≠ 0 := by
    have h : constantCoeff s = 1 := by
      simp [s,c,hv,apply_ite]
      rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,hv,if_pos rfl,map_one]
    exact fun e => one_ne_zero (by rw [← h, e, map_zero])
  have hc : c μ = μ := by
    apply mul_left_cancel₀ hs
    calc
      s*c μ = ∑ i, c ((A *ᵥ v) i)*v i := by
        unfold s A
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [he,map_mul]
        ring
      _ = ∑ k, c (v k)*(A *ᵥ v) k := by
        simp only [mulVec,dotProduct,map_sum,map_mul,hA,sum_mul,mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
        ring
      _ = s*μ := by simp only [A,he,s,sum_mul,mul_assoc]
  let L : PowerSeries ℝ := mk fun k => (coeff k μ).re
  have hl : toComplexSeries L = μ := by
    ext k : 1
    have h := congrArg (coeff k) hc
    rw [toComplexSeries,coeff_map]
    unfold c at h
    rw [coeff_map] at h
    simpa [L] using Complex.conj_eq_iff_re.mp h
  refine ⟨v,L,hv,?_,by rw [hl]; exact he⟩
  simp [L,hm]

end
end RefinedBMVShift
end AssembledSeriesReality

-- SeriesTrace.lean
section AssembledSeriesTrace

/-! Take traces after the formal change of basis. Descend the polynomial
trace from complex to real coefficients by truncation. -/
namespace RefinedBMVShift
open PowerSeries Finset Matrix OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B : CMatrix d}

variable {L : Fin d → PowerSeries ℝ}

theorem transport_trace (V : Matrix (Fin d) (Fin d) (PowerSeries ℂ))
    (hv : V.map constantCoeff = 1)
    (he : pencilSeries a B * V = V * diagonal (fun i => toComplexSeries (L i))) (n : ℕ) :
    ((pencilSeries a B)^n).trace = toComplexSeries (∑ i, L i^n) := by
  have hu : IsUnit V := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_constantCoeff,RingHom.map_det]
    change IsUnit (V.map constantCoeff).det
    rw [hv,det_one]
    exact isUnit_one
  obtain ⟨W,hw⟩ := hu.exists_left_inv
  have hi := mul_eq_one_comm.mp hw
  have ht := SemiconjBy.pow_right (show SemiconjBy V _ _ from he.symm) n
  unfold SemiconjBy at ht
  calc
    _ = (W*((pencilSeries a B)^n*V)).trace := by
      rw [trace_mul_comm,Matrix.mul_assoc,hi,Matrix.mul_one]
    _ = _ := by
      rw [← ht, ← Matrix.mul_assoc,hw,Matrix.one_mul, diagonal_pow,trace_diagonal,map_sum]
      simp

theorem descend_trace (q : Polynomial ℂ) (f : PowerSeries ℝ)
    (he : (q : PowerSeries ℂ) = toComplexSeries f) :
    ∃ p : Polynomial ℝ, p.map Complex.ofRealHom = q ∧ (p : PowerSeries ℝ) = f := by
  let p := trunc (q.natDegree+1) f
  have hc (n) : q.coeff n = Complex.ofRealHom (coeff n f) := by
    rw [← Polynomial.coeff_coe,he,toComplexSeries,coeff_map]
  have hp : (p : PowerSeries ℝ) = f := by
    ext n
    unfold p
    rw [Polynomial.coeff_coe,coeff_trunc]
    split
    · rfl
    · apply Complex.ofReal_injective
      change Complex.ofRealHom 0 = Complex.ofRealHom _
      rw [map_zero,← hc,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  refine ⟨p,?_,hp⟩
  ext n
  rw [Polynomial.coeff_map,← Polynomial.coeff_coe,hp,hc]

end
end RefinedBMVShift
end AssembledSeriesTrace

-- FormalColumns.lean
section AssembledFormalColumns

namespace RefinedBMVShift
open PowerSeries Finset Matrix OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B : CMatrix d}

def formalColumns (a : Fin d → ℝ) (B : CMatrix d) (L : Fin d → PowerSeries ℝ)
    (V : Matrix (Fin d) (Fin d) (PowerSeries ℂ)) :=
  V.map constantCoeff = 1 ∧
  pencilSeries a B * V = V * diagonal (fun i => toComplexSeries (L i)) ∧
  ∀ i, constantCoeff (L i) = a i

theorem make_columns (hi : Function.Injective a) (hb : B.IsHermitian) :
    ∃ L V, formalColumns a B L V := by
  choose v L hv hl he using real_vector hi hb
  refine ⟨L, Matrix.of (fun i j => v j i),?_,?_,hl⟩
  · ext i j
    simp only [map_apply,of_apply,hv,one_apply]
  · ext i j : 1
    rw [mul_diagonal,Matrix.mul_apply]
    exact he j i

theorem formalColumns.ordinary {L : Fin d → PowerSeries ℝ}
    {V : Matrix (Fin d) (Fin d) (PowerSeries ℂ)}
    (h : formalColumns a B L V) : ordinarySeries (diagR a) B L := by
  intro n
  let M := (diagR a).map (Polynomial.C : ℂ →+* Polynomial ℂ) +
    (Polynomial.X : Polynomial ℂ) • B.map (Polynomial.C : ℂ →+* Polynomial ℂ)
  let q := (M^n).trace
  let c : Polynomial ℂ →+* PowerSeries ℂ := Polynomial.coeToPowerSeries.ringHom
  have hm : M.map c = pencilSeries a B := by
    ext i j : 1
    by_cases hij : i = j <;> simp [c,M,diagR,pencilSeries,hij,Polynomial.coeToPowerSeries.ringHom_apply] <;> exact mul_comm _ _
  have hq : c q = toComplexSeries (∑ i, L i^n) := by
    unfold q
    rw [AddMonoidHom.map_trace,Matrix.map_pow,hm,transport_trace V h.1 h.2.1]
  obtain ⟨p,hp,he⟩ := descend_trace q _ hq
  refine ⟨p,?_,he.symm⟩
  intro s
  let e := Polynomial.evalRingHom (Complex.ofRealHom s)
  have hs : M.map e = diagR a + s • B := by
    ext i j
    simp [M,e,Complex.real_smul]
    exact mul_comm _ _
  have ht : e q = ((diagR a + s • B)^n).trace := by
    unfold q
    rw [AddMonoidHom.map_trace,Matrix.map_pow,hs]
  rw [← ht, ← hp]
  change p.eval s = ((p.map Complex.ofRealHom).eval (Complex.ofRealHom s)).re
  rw [Polynomial.eval_map_apply]
  rfl

end
end RefinedBMVShift
end AssembledFormalColumns

-- SeriesInverse.lean
section AssembledSeriesInverse

namespace RefinedBMVShift
open PowerSeries
noncomputable section

theorem make_reciprocal (u : PowerSeries ℝ) (hu : constantCoeff u ≠ 0) :
    ∃ h g : PowerSeries ℝ, h*g = 1 ∧ subst (X*h) u = h ∧
      constantCoeff h = constantCoeff u ∧ constantCoeff g = (constantCoeff u)⁻¹ := by
  let P := X*u⁻¹
  have hp : constantCoeff P = 0 := by simp [P]
  have h1 : IsUnit (coeff 1 P) := by simp [P,coeff_succ_X_mul,hu]
  let Q := P.substInvOfIsUnit h1
  have hs : HasSubst Q := HasSubst.substInvOfIsUnit P h1
  let h : PowerSeries ℝ := subst Q u
  let g : PowerSeries ℝ := subst Q u⁻¹
  have he : h*g = 1 := by
    unfold h g
    rw [← subst_mul hs, PowerSeries.mul_inv_cancel u hu]
    simpa using (subst_C (a := Q) (1 : ℝ))
  have hQ : Q*g = X := by
    have hq := subst_substInvOfIsUnit_right P hp h1
    change subst Q (X*u⁻¹) = _ at hq
    rwa [subst_mul hs, subst_X hs] at hq
  have e : X*h = Q := by
    calc
      _ = Q*(h*g) := by rw [← hQ]; ring
      _ = Q := by rw [he, mul_one]
  have hh : constantCoeff h = constantCoeff u := by
    have eq := congrArg (coeff 1) e
    change coeff (0+1) (X*h) = coeff 1 Q at eq
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff] at eq
    rw [eq]
    simp [Q, coeff_one_substInvOfIsUnit, P, coeff_succ_X_mul]
  refine ⟨h,g,he,by rw [e],hh,?_⟩
  have h₁ := congrArg constantCoeff he
  rw [map_mul,map_one,hh] at h₁
  exact (inv_eq_of_mul_eq_one_right h₁).symm

end
end RefinedBMVShift
end AssembledSeriesInverse

-- SubstituteRoot.lean
section AssembledSubstituteRoot

namespace RefinedBMVShift
open PowerSeries Finset Matrix OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B : CMatrix d}

variable {L : Fin d → PowerSeries ℝ} {V : Matrix (Fin d) (Fin d) (PowerSeries ℂ)}

theorem formalColumns.root (hf : formalColumns a B L V) (j : Fin d) :
    (toComplexSeries (L j) • (1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ)) -
      pencilSeries a B).det = 0 := by
  let v := fun k => V k j
  have hj : constantCoeff (v j) = 1 := by
    change (V.map constantCoeff) j j = 1
    rw [hf.1,one_apply_eq]
  refine det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := v) (i := j) ?_
    (isUnit_iff_constantCoeff.mpr (by rw [hj]; exact isUnit_one)).mem_nonZeroDivisors
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  funext i
  have e := congrArg (fun M => M i j) hf.2.1
  change (pencilSeries a B * V) i j = (V * diagonal (fun k => toComplexSeries (L k))) i j at e
  rw [mul_diagonal,mul_apply] at e
  rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  exact e.symm

theorem formalColumns.substituted (hf : formalColumns a B L V) (j : Fin d)
    {h : PowerSeries ℝ} {t : ℝ} (he : subst (X*h) (L j-C t) = h) :
    ((toComplexSeries h + C (t:ℂ)) • (1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ)) -
      (diagonal (fun i => C (a i:ℂ)) + (X * toComplexSeries h) • B.map C)).det = 0 := by
  have hs : HasSubst (X*h) := HasSubst.of_constantCoeff_zero' (by simp)
  have hz : HasSubst (X * toComplexSeries h) := HasSubst.of_constantCoeff_zero' (by simp)
  let e : PowerSeries ℂ →+* PowerSeries ℂ := (substAlgHom (R := ℂ) hz).toRingHom
  have ev (x : PowerSeries ℂ) : e x = subst (X * toComplexSeries h) x := by
    rw [← coe_substAlgHom hz]
    rfl
  have eC (x : ℂ) : e (C x) = C x := by rw [ev,subst_C]; rfl
  have eX : e X = X * toComplexSeries h := by rw [ev,subst_X hz]
  have eh : e (toComplexSeries (L j)) = toComplexSeries h + C (t:ℂ) := by
    have he' := congrArg toComplexSeries he
    have hh : toComplexSeries (subst (X*h) (L j-C t)) =
        subst (toComplexSeries (X*h)) (toComplexSeries (L j-C t)) :=
      map_subst hs (h := Complex.ofRealHom) _
    rw [hh,map_mul,show toComplexSeries X = X from PowerSeries.map_X _,map_sub] at he'
    rw [← ev] at he'
    rw [map_sub,show toComplexSeries (C t) = C (t:ℂ) by simp [toComplexSeries],eC] at he'
    exact sub_eq_iff_eq_add.mp he'
  have ho := congrArg e (hf.root j)
  rw [RingHom.map_det,map_zero] at ho
  refine Eq.trans ?_ ho
  congr 1
  ext i k : 1
  change _ = e _
  by_cases hik : i = k <;> simp [pencilSeries,one_apply,hik,eC,eX,eh]

end
end RefinedBMVShift
end AssembledSubstituteRoot

-- ScaledRoot.lean
section AssembledScaledRoot

/-! A determinant over a coefficient ring. Its evaluation against a
truncated series records how far that series is from a quotient root. -/
namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}

def scaledDet {R : Type} [CommRing R] (c : ℂ →+* R)
    (E B : CMatrix d) (w y : R) :=
  (y • (1 : Matrix (Fin d) (Fin d) R) - E.map c + w • (E*B).map c).det

theorem map_scaled {R S : Type} [CommRing R] [CommRing S] (c : ℂ →+* R)
    (e : R →+* S) (b : ℂ →+* S) (he : ∀ x, e (c x) = b x) (E B : CMatrix d) (w y : R) :
    e (scaledDet c E B w y) = scaledDet b E B (e w) (e y) := by
  unfold scaledDet
  rw [RingHom.map_det]
  congr 1
  ext i j : 1
  change e _ = _
  by_cases hij : i = j <;> simp [he,hij,one_apply,-Matrix.map_mul]

theorem scaled_residual {f : PowerSeries ℂ} (hf : scaledDet C E B X f = 0) (n : ℕ) :
    (Polynomial.X:Polynomial ℂ)^n ∣ scaledDet Polynomial.C E B Polynomial.X (trunc n f) := by
  let c : Polynomial ℂ →+* PowerSeries ℂ := Polynomial.coeToPowerSeries.ringHom
  let M := (E.map C - (X : PowerSeries ℂ) • (E*B).map C : Matrix (Fin d) (Fin d) (PowerSeries ℂ))
  have h (y : PowerSeries ℂ) : scaledDet C E B X y = M.charpoly.eval y := by
    rw [Matrix.eval_charpoly]
    unfold scaledDet
    congr 1
    ext i j : 1
    by_cases e : i = j <;> simp [e,M,Matrix.scalar_apply,one_apply] <;> ring
  have hx : X^n ∣ (c (trunc n f) - f) := by
    rw [X_pow_dvd_iff]
    intro m hm
    simp [c,Polynomial.coeToPowerSeries.ringHom_apply,coeff_trunc,hm]
  have hd := hx.trans (Polynomial.sub_dvd_eval_sub (c (trunc n f)) f M.charpoly)
  rw [← h, ← h, hf, sub_zero] at hd
  have he := map_scaled Polynomial.C c C (by intro x; simp [c,Polynomial.coeToPowerSeries.ringHom_apply]) E B Polynomial.X (trunc n f)
  rw [show c Polynomial.X = X by simp [c,Polynomial.coeToPowerSeries.ringHom_apply]] at he
  rw [← he,X_pow_dvd_iff] at hd
  rw [Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [← Polynomial.coeff_coe]
  exact hd m hm

end
end RefinedBMVShift
end AssembledScaledRoot

-- QuotientSeries.lean
section AssembledQuotientSeries

/-! The formal reciprocal obtained by series reversion is a root of the
scaled quotient pencil. The determinant identity holds before truncation. -/
namespace RefinedBMVShift
open PowerSeries Finset Matrix OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B : CMatrix d}

variable {L : Fin d → PowerSeries ℝ} {V : Matrix (Fin d) (Fin d) (PowerSeries ℂ)}

theorem formalColumns.quotient (hf : formalColumns a B L V) (j : Fin d)
    {h g : PowerSeries ℝ} {t : ℝ} (ha : ∀ i, a i ≠ t)
    (hg : h*g = 1) (he : subst (X*h) (L j-C t) = h) :
    scaledDet C (inverseCut a t) B X (toComplexSeries g) = 0 := by
  let H := toComplexSeries h
  let G := toComplexSeries g
  let E := (inverseCut a t).map (C : ℂ →+* PowerSeries ℂ)
  let M := (H + C (t:ℂ)) • (1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ)) -
      (diagonal (fun i => C (a i:ℂ)) + (X * H) • B.map C)
  have hm : M.det = 0 := hf.substituted j he
  have eh : H*G = 1 := by unfold H G; rw [← map_mul,hg,map_one]
  have hE : E = diagonal (fun i => C (↑((a i-t)⁻¹):ℂ)) := by
    ext i k : 1
    by_cases e : i = k <;> simp [E,inverseCut,diagR,e]
  have e : G • (1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ)) - E +
      (X : PowerSeries ℂ) • (inverseCut a t * B).map C = (-G) • (E*M) := by
    rw [Matrix.map_mul]
    change _ - E + (X : PowerSeries ℂ) • (E * B.map C) = _
    rw [hE]
    ext i k : 1
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,diagonal_mul,smul_eq_mul,M,Matrix.map_apply]
    let u := C (↑((a i-t)⁻¹):ℂ)
    have hn : u * (C (a i:ℂ) - C (t:ℂ)) = 1 := by
      unfold u
      rw [← map_sub, ← Complex.ofReal_sub,← map_mul,← Complex.ofReal_mul,
        inv_mul_cancel₀ (sub_ne_zero.mpr (ha i)), Complex.ofReal_one,map_one]
    by_cases hik : i = k
    · subst k
      simp only [one_apply_eq,diagonal_apply_eq]
      change G*1 - u + X*(u*C (B i i)) =
        (-G)*(u*((H+C (t:ℂ))*1-(C (a i:ℂ)+X*H*C (B i i))))
      linear_combination (u-X*u*C (B i i))*eh - G*hn
    · simp only [one_apply_ne hik,diagonal_apply_ne _ hik]
      unfold u at *
      linear_combination -X*C (↑((a i-t)⁻¹):ℂ)*C (B i k)*eh
  change (G • (1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ)) - E +
      (X : PowerSeries ℂ) • (inverseCut a t * B).map C).det = _
  rw [e,det_smul,det_mul,hm,mul_zero,mul_zero]

end
end RefinedBMVShift
end AssembledQuotientSeries

-- ScaledProduct.lean
section AssembledScaledProduct

namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}
open Bornology Finset
variable {r : ℂ → Fin d → ℂ}

theorem exists_quotient (E B : CMatrix d) : ∃ r, quotientRoots E B r := by
  have h (s : Multiset ℂ) (hs : s.card = d) : ∃ v : Fin d → ℂ, entries v = s := by
    have hl : s.toList.length = d := by simpa using hs
    clear hs
    subst d
    refine ⟨s.toList.get,?_⟩
    rw [entries, Finset.val_univ_fin, ← List.ofFn_id, Multiset.map_coe,
      List.map_ofFn,Function.comp_id,List.ofFn_get,Multiset.coe_toList]
  have g (z : ℂ) : ∃ v : Fin d → ℂ, entries v = (quotientMatrix E B z).charpoly.roots := by
    apply h
    rw [(IsAlgClosed.splits _).natDegree_eq_card_roots.symm,charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  exact Classical.axiomOfChoice g

def scaled (r : ℂ → Fin d → ℂ) (i : Fin d) (z : ℂ) := z⁻¹ * r z i

theorem far_ne : ∀ᶠ z in cobounded ℂ, z ≠ 0 := by
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with z hz
  exact norm_pos_iff.mp hz

theorem quotientRoots.product (hr : quotientRoots E B r) (z : ℂ) (hz : z ≠ 0) (x : ℂ) :
    scaledDet (RingHom.id ℂ) E B z⁻¹ x = ∏ i, (x - scaled r i z) := by
  have h : x • (1 : CMatrix d) - E.map (RingHom.id ℂ) + z⁻¹ • (E*B).map (RingHom.id ℂ) =
      z⁻¹ • (Matrix.scalar (Fin d) (z*x) - quotientMatrix E B z) := by
    ext i j
    by_cases hij : i = j <;>
      simp [quotientMatrix,Matrix.scalar_apply,hij,one_apply,-Matrix.map_mul] <;>
      field_simp <;> ring
  rw [scaledDet,h,det_smul,← Matrix.eval_charpoly,(IsAlgClosed.splits _).eval_eq_prod_roots,
    (Matrix.charpoly_monic _).leadingCoeff,one_mul,← hr z,entries,Multiset.map_map]
  change z⁻¹^Fintype.card (Fin d) * (∏ i, (z*x - r z i)) = _
  rw [← card_univ,← prod_const,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [scaled,mul_sub,inv_mul_cancel_left₀ hz]

end
end RefinedBMVShift
end AssembledScaledProduct

-- UpperRay.lean
section AssembledUpperRay

/-! Inside the open upper half-plane and far from the origin, the
imaginary part of an eigenvalue and the real part of its scaled value
have the same sign. This also covers arbitrarily tangential approaches. -/
namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}
open Bornology Finset
variable {r : ℂ → Fin d → ℂ}

open scoped ComplexOrder

theorem upper_ray (hb : B.PosDef) {D : CMatrix d} (hi : D * E = 1) (hd : D.IsHermitian)
    (hr : quotientRoots E B r) :
    ∀ᶠ z in cobounded ℂ, 0 < z.im → ∀ i, 0 < (r z i).im ↔ 0 < (scaled r i z).re := by
  obtain ⟨p,_,_,hl,hR,_,hy,_⟩ := gram_box (a := (fun _ => 1)) (fun _ => one_pos) hb
  let R := rightEnd p
  let U : Rotation d := hb.1.eigenvectorUnitary
  have hu : (R • (1 : CMatrix d) - B).PosSemidef := by
    have he : synth U hb.1.eigenvalues = B := by
      have hh := hb.1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hh
      exact hh.symm
    have ht := synth_psd U (fun _ => R) hb.1.eigenvalues (fun i => (hy i).2)
    rwa [he,synth_const] at ht
  have ht : Tendsto (fun z : ℂ => (z⁻¹).re * R) (cobounded ℂ) (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Complex.continuous_re.tendsto 0).comp tendsto_inv₀_cobounded).mul_const R
  filter_upwards [far_ne,ht.eventually (gt_mem_nhds one_pos)] with z hn hR'
  intro hz i
  obtain ⟨x,hx,h⟩ := hr.equation hi z i
  obtain ⟨hp,h0⟩ := Complex.pos_iff.mp (Matrix.dotProduct_star_self_pos_iff.mpr hx)
  have hB : (star x ⬝ᵥ B *ᵥ x).im = 0 := hb.1.im_star_dotProduct_mulVec_self x
  have hD : (star x ⬝ᵥ D *ᵥ x).im = 0 := hd.im_star_dotProduct_mulVec_self x
  have h1 := (Complex.nonneg_iff.mp (hu.dotProduct_mulVec_nonneg x)).1
  have h2 : (star x ⬝ᵥ B *ᵥ x).re ≤ R*(star x ⬝ᵥ x).re := by
    simpa only [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      Complex.sub_re,Complex.smul_re,smul_eq_mul,sub_nonneg] using h1
  have h3 := (Complex.nonneg_iff.mp (hb.posSemidef.dotProduct_mulVec_nonneg x)).1
  have him : 0 < (r z i).im*(star x ⬝ᵥ D *ᵥ x).re := by
    have hm := congrArg Complex.im h
    simp [Complex.mul_im, ← h0, hB, hD] at hm
    exact hm ▸ mul_pos hz hp
  have hre : 0 < (scaled r i z).re*(star x ⬝ᵥ D *ᵥ x).re := by
    have he := congrArg (fun y => (z⁻¹*y).re) h
    simp only [mul_sub,inv_mul_cancel_left₀ hn,← mul_assoc z⁻¹ (r z i),Complex.sub_re] at he
    change _ = (scaled r i z * _).re at he
    rw [Complex.mul_re (scaled r i z),hD,mul_zero,sub_zero,Complex.mul_re,hB,mul_zero,sub_zero] at he
    rw [← he,sub_pos]
    rcases le_total 0 (z⁻¹).re with hle|hle
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 hle) ?_
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left hp hR'
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hle h3) hp
  rcases mul_pos_iff.mp him with h|h <;> rcases mul_pos_iff.mp hre with e|e <;>
    constructor <;> intro <;> linarith

end
end RefinedBMVShift
end AssembledUpperRay

-- UpperLimit.lean
section AssembledUpperLimit

namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}
open Bornology Finset
variable {r : ℂ → Fin d → ℂ}

open scoped ComplexOrder

theorem upper_limit {t : ℝ} (hb : B.PosDef) (ha : ∀ i, a i ≠ t)
    (hr : quotientRoots (inverseCut a t) B r)
    (ht : ∀ i, Tendsto (scaled r i) (cobounded ℂ) (𝓝 (↑((a i-t)⁻¹):ℂ))) :
    upperChoice r a t := by
  let D := diagR (fun i => a i - t)
  have hd : D.IsHermitian := by
    unfold D diagR
    simp [IsHermitian]
  have hi : D * inverseCut a t = 1 := by
    unfold D inverseCut diagR
    rw [diagonal_mul_diagonal]
    have e : (fun i => (↑(a i-t) : ℂ) * ↑((a i-t)⁻¹)) = (fun _ => (1:ℂ)) := by
      funext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (sub_ne_zero.mpr (ha i)), Complex.ofReal_one]
    rw [e, diagonal_one]
  have he : ∀ᶠ z in cobounded ℂ, ∀ i, 0 < (scaled r i z).re ↔ t < a i := by
    refine eventually_all.mpr fun i => ?_
    have h : Tendsto (fun z => (scaled r i z).re) (cobounded ℂ) (𝓝 ((a i-t)⁻¹)) :=
      (Complex.continuous_re.tendsto _).comp (ht i)
    rcases (ha i).lt_or_gt with ha'|ha'
    · have hn : (a i-t)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr ha')
      filter_upwards [h.eventually (gt_mem_nhds hn)] with z hz
      exact iff_of_false (not_lt_of_ge hz.le) (not_lt_of_ge ha'.le)
    · have hp : 0 < (a i-t)⁻¹ := inv_pos.mpr (sub_pos.mpr ha')
      filter_upwards [h.eventually (lt_mem_nhds hp)] with z hz
      exact iff_of_true hz ha'
  obtain ⟨R,_,hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp ((upper_ray hb hi hd hr).and he)
  refine ⟨R,fun z hz hu i => ?_⟩
  obtain ⟨h1,h2⟩ := @hR z hu.le
  exact (h1 hz i).trans (h2 i)

end
end RefinedBMVShift
end AssembledUpperLimit

-- RootError.lean
section AssembledRootError

/-! Truncation to order n leaves a polynomial residual divisible by
w^(n+1). Multiplication by z^n at w = 1/z still leaves a vanishing error. -/
namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}
open Bornology Finset
variable {r : ℂ → Fin d → ℂ}

def approxRoot (f : PowerSeries ℂ) (n : ℕ) (z : ℂ) := (trunc (n+1) f).eval z⁻¹

theorem approx_limit (f : PowerSeries ℂ) (n : ℕ) :
    Tendsto (approxRoot f n) (cobounded ℂ) (𝓝 (constantCoeff f)) := by
  have he : (trunc (n+1) f).eval 0 = constantCoeff f := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,coeff_trunc,if_pos (Nat.succ_pos n),
      coeff_zero_eq_constantCoeff]
  rw [← he]
  exact ((trunc (n+1) f).continuous.tendsto 0).comp tendsto_inv₀_cobounded

theorem residual_limit (hr : quotientRoots E B r) {f : PowerSeries ℂ}
    (hf : scaledDet C E B X f = 0) (n : ℕ) :
    Tendsto (fun z => z^n * ∏ i, (approxRoot f n z - scaled r i z))
      (cobounded ℂ) (𝓝 0) := by
  obtain ⟨p,hp⟩ := scaled_residual hf (n+1)
  have hi : Tendsto (fun z : ℂ => z⁻¹ * p.eval z⁻¹) (cobounded ℂ) (𝓝 0) := by
    simpa only [zero_mul,Function.comp_apply] using (tendsto_inv₀_cobounded (α := ℂ)).mul
      ((p.continuous.tendsto 0).comp tendsto_inv₀_cobounded)
  apply hi.congr'
  filter_upwards [far_ne] with z hz
  have he := map_scaled Polynomial.C (Polynomial.evalRingHom z⁻¹) (RingHom.id ℂ)
    (by simp) E B Polynomial.X (trunc (n+1) f)
  rw [hp,map_mul,map_pow] at he
  simp only [Polynomial.coe_evalRingHom,Polynomial.eval_X] at he
  rw [← hr.product z hz,approxRoot,← he,pow_succ]
  rw [← mul_assoc,← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow,one_mul]

theorem closest_limit (hr : quotientRoots E B r) {f : PowerSeries ℂ}
    (hf : scaledDet C E B X f = 0) (ι : ℂ → Fin d)
    (h : ∀ z j, ‖constantCoeff f - scaled r (ι z) z‖ ≤ ‖constantCoeff f - scaled r j z‖) :
    Tendsto (fun z => scaled r (ι z) z) (cobounded ℂ) (𝓝 (constantCoeff f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he := (residual_limit hr hf 0).eventually (Metric.ball_mem_nhds (0:ℂ)
    (pow_pos hε d))
  filter_upwards [he] with z hz
  rw [dist_comm,dist_eq_norm]
  by_contra! hu
  have hy : approxRoot f 0 z = constantCoeff f := by
    simp [approxRoot,trunc_succ]
  rw [dist_zero_right,pow_zero,one_mul,hy,norm_prod] at hz
  apply hz.not_ge
  calc
    _ = ∏ _i : Fin d, ε := by simp
    _ ≤ _ := prod_le_prod (by intros; positivity) (fun j _ => hu.trans (h z j))

end
end RefinedBMVShift
end AssembledRootError

-- OrderRoots.lean
section AssembledOrderRoots

/-! Matching by nearest constant term works simultaneously for all
sufficiently large arguments. Away from infinity any ordering suffices. -/
namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}
open Bornology Finset
variable {r : ℂ → Fin d → ℂ}

variable {f : Fin d → PowerSeries ℂ}

theorem order_roots (hf : ∀ i, scaledDet C E B X (f i) = 0)
    (hi : Function.Injective (fun i => constantCoeff (f i))) :
    ∃ r, quotientRoots E B r ∧
      ∀ i, Tendsto (scaled r i) (cobounded ℂ) (𝓝 (constantCoeff (f i))) := by
  classical
  obtain ⟨s,hs⟩ := exists_quotient E B
  have hx (i : Fin d) (z : ℂ) : ∃ k, ∀ j,
      ‖constantCoeff (f i) - scaled s k z‖ ≤ ‖constantCoeff (f i) - scaled s j z‖ := by
    obtain ⟨k,_,hk⟩ := exists_min_image univ
      (fun k => ‖constantCoeff (f i) - scaled s k z‖) ⟨i,mem_univ _⟩
    exact ⟨k,fun j => hk j (mem_univ _)⟩
  choose p hp using hx
  have ht (i) := closest_limit hs (hf i) (p i) (hp i)
  have hu : ∀ᶠ z in cobounded ℂ, Function.Injective (fun i => p i z) := by
    suffices h : ∀ᶠ z in cobounded ℂ, ∀ i j, p i z = p j z → i = j from
      h.mono fun _ hz _ _ => hz _ _
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ => he
    filter_upwards [((ht i).sub (ht j)).eventually
      (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds
        (show constantCoeff (f i) - constantCoeff (f j) ≠ 0 from sub_ne_zero.mpr (hi.ne he)))]
      with z hz
    intro h
    exact False.elim (hz (by simp [h]))
  let u (z) : Equiv.Perm (Fin d) :=
    if h : Function.Injective (fun i => p i z) then
      Equiv.ofBijective _ ⟨h,Finite.surjective_of_injective h⟩
    else Equiv.refl _
  refine ⟨fun z i => s z (u z i),?_,?_⟩
  · intro z
    rw [← hs z,entries,entries]
    have he := congrArg (Multiset.map (s z)) (Multiset.map_univ_val_equiv (u z))
    rw [Multiset.map_map] at he
    exact he
  intro i
  apply (ht i).congr'
  filter_upwards [hu] with z hz
  simp only [scaled,u,dif_pos hz]
  rfl

end
end RefinedBMVShift
end AssembledOrderRoots

-- MatchRoot.lean
section AssembledMatchRoot

namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}
open Bornology Finset
variable {r : ℂ → Fin d → ℂ}

variable {f : Fin d → PowerSeries ℂ}

theorem match_limit (hr : quotientRoots E B r)
    (hf : ∀ i, scaledDet C E B X (f i) = 0)
    (hi : Function.Injective (fun i => constantCoeff (f i)))
    (ht : ∀ i, Tendsto (scaled r i) (cobounded ℂ) (𝓝 (constantCoeff (f i))))
    (i : Fin d) (n : ℕ) :
    Tendsto (fun z => z^n * (approxRoot (f i) n z - scaled r i z)) (cobounded ℂ) (𝓝 0) := by
  let s := univ.erase i
  let v := ∏ j ∈ s, (constantCoeff (f i) - constantCoeff (f j))
  have hv : v ≠ 0 := prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (hi.ne (Ne.symm (mem_erase.mp hj).1))
  have hp : Tendsto (fun z => ∏ j ∈ s, (approxRoot (f i) n z - scaled r j z))
      (cobounded ℂ) (𝓝 v) :=
    tendsto_finsetProd s fun j _ => (approx_limit (f i) n).sub (ht j)
  have hl := (residual_limit hr (hf i) n).div hp hv
  rw [zero_div] at hl
  apply hl.congr'
  filter_upwards [hp.eventually (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hv)]
    with z hz
  simp only [Pi.div_apply, id_eq,s] at hz ⊢
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_assoc, mul_div_cancel_right₀ _ hz]

end
end RefinedBMVShift
end AssembledMatchRoot

-- TaylorTail.lean
section AssembledTaylorTail

/-! Reverse the finite polynomial of a Taylor approximation. Its real
coefficients preserve the boundary imaginary part. -/
namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}
open Bornology Finset
variable {r : ℂ → Fin d → ℂ}

theorem reverse_approx (g : PowerSeries ℝ) (n : ℕ) :
    ∃ p : Polynomial ℂ, realAxis p ∧ ∀ z : ℂ, z ≠ 0 →
      z^n * approxRoot (toComplexSeries g) n z = z*p.eval z + ↑(coeff n g) := by
  induction n with
  | zero =>
    refine ⟨0,fun z _ => by simp,fun z _ => ?_⟩
    simp [approxRoot,trunc_succ,toComplexSeries,coeff_map]
  | succ n ih =>
    obtain ⟨p,hp,h⟩ := ih
    refine ⟨Polynomial.X * p + Polynomial.C (↑(coeff n g):ℂ),?_,?_⟩
    · intro z hz
      simp [Complex.mul_im,hp z hz,hz]
    intro z hz
    have hh : approxRoot (toComplexSeries g) (n+1) z =
        approxRoot (toComplexSeries g) n z + (↑(coeff (n+1) g):ℂ)*(z⁻¹)^(n+1) := by
      unfold approxRoot
      rw [trunc_succ _ (n+1),Polynomial.eval_add,Polynomial.eval_monomial,toComplexSeries,coeff_map]
      rfl
    rw [hh,mul_add]
    have ee : z^(n+1)*((↑(coeff (n+1) g):ℂ)*(z⁻¹)^(n+1)) = (↑(coeff (n+1) g):ℂ) := by
      rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hz,one_pow,mul_one]
    rw [ee, pow_succ',mul_assoc z (z^n),h z hz,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_C]

theorem tail_of_match {g : PowerSeries ℝ} {i : Fin d}
    (h : ∀ n : ℕ, Tendsto (fun z => z^n * (approxRoot (toComplexSeries g) n z - scaled r i z))
      (cobounded ℂ) (𝓝 0)) : branchTail (fun z => r z i) g := by
  intro k
  obtain ⟨p,hp,he⟩ := reverse_approx g (k+2)
  refine ⟨p,hp,?_⟩
  intro ε hε
  obtain ⟨R,_,hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    ((h (k+2)).eventually (Metric.ball_mem_nhds (0:ℂ) hε))
  refine ⟨max R 0,fun z _ hz => ?_⟩
  rw [max_lt_iff] at hz
  have hn := norm_pos_iff.mp hz.2
  have hx := @hR z hz.1.le
  rw [dist_zero_right,mul_sub,he z hn, scaled,pow_add,show z^k*z^2*(z⁻¹*r z i) =
    z*(z^k*r z i) by field_simp] at hx
  rw [Complex.ofReal_neg,← norm_neg,show -(z*(z^k*r z i-p.eval z)+ -(↑(coeff (k+2) g):ℂ)) =
    z*p.eval z + (↑(coeff (k+2) g):ℂ) - z*(z^k*r z i) by ring]
  exact hx

end
end RefinedBMVShift
end AssembledTaylorTail

-- BuildSeries.lean
section AssembledBuildSeries

/-! Assemble the local expansions with their uniform tails, using
only distinctness of the first spectrum and definiteness of the second. -/
namespace RefinedBMVShift
open Matrix OMA.Physics.refined_bmv_general_lower_bound
open Filter Topology Set PowerSeries
noncomputable section
variable {d : ℕ} {a : Fin d → ℝ} {B E : CMatrix d}
open Bornology Finset
variable {r : ℂ → Fin d → ℂ}

open scoped ComplexOrder

theorem simple_series (d : ℕ) : SimpleSeries d := by
  intro a B hi _ hb
  obtain ⟨L,V,hv⟩ := make_columns hi hb.1
  refine ⟨L,hv.2.2,hv.ordinary,?_⟩
  intro t _ ha
  have hu (i) : constantCoeff (L i-C t) ≠ 0 := by
    rw [map_sub,hv.2.2,constantCoeff_C]
    exact sub_ne_zero.mpr (ha i)
  choose h g hg hh hc he using fun i => make_reciprocal _ (hu i)
  let f := fun i => toComplexSeries (g i)
  have hf (i) : scaledDet C (inverseCut a t) B X (f i) = 0 :=
    hv.quotient i ha (hg i) (hh i)
  have hs (i) : constantCoeff (f i) = (↑((a i-t)⁻¹):ℂ) := by
    unfold f toComplexSeries
    rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,he,
      map_sub,hv.2.2,constantCoeff_C]
    rfl
  have hj : Function.Injective (fun i => constantCoeff (f i)) := by
    intro i j hij
    change constantCoeff (f i) = constantCoeff (f j) at hij
    rw [hs,hs] at hij
    exact hi (sub_left_inj.mp (inv_injective (Complex.ofReal_injective hij)))
  obtain ⟨r,hr,ht⟩ := order_roots hf hj
  refine ⟨r,h,g,hr,fun i => ⟨hg i,hh i⟩,upper_limit hb ha hr ?_,?_⟩
  · intro i
    rw [← hs i]
    exact ht i
  · intro i
    exact tail_of_match (match_limit hr hf hj ht i)

end
end RefinedBMVShift
end AssembledBuildSeries

-- RefinedBMV.lean
section AssembledRefinedBMV

/-! Unconditional refined BMV lower bound. The statement of main and
the word definitions in WordMean follow the proposal in PR 217870.
The quantitative comparison is proved before exchanging the counts. -/

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
variable {d : ℕ}

theorem all_word_signs (d : ℕ) : CountableSigns d :=
  countable_of_cut (cut_of_series (simple_series d))

open NormedSpace in
theorem quantitative_bound
    {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (exp H) (exp K) := by
  exact quantitative_of_series (simple_series d) hn h hm F

end RefinedBMVShift

namespace OMA.Physics.refined_bmv_general_lower_bound

theorem main (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) := by
  exact RefinedBMVShift.general_of_series d n m hd hn hm H K hH hK
    (RefinedBMVShift.simple_series d)

end OMA.Physics.refined_bmv_general_lower_bound
end AssembledRefinedBMV

-- Rigidity.lean
section AssembledRigidity

/-! Equality in the product bound (larger count at least two) forces
commutation. All eigenvalues within a repeated level are treated together. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace Finset
noncomputable section
variable {d : ℕ} {H K : CMatrix d}

theorem diag_transfer {X : CMatrix d} {a b : Fin d → ℝ}
    (h : Commute (diagR a) X) (he : ∀ i j, a i = a j → b i = b j) :
    Commute (diagR b) X := by
  show diagR b * X = X * diagR b
  ext i j
  have hi := congrArg (fun A => A i j) h.eq
  simp only [diagR,diagonal_mul,mul_diagonal] at hi ⊢
  by_cases hx : X i j = 0
  · simp [hx]
  rw [mul_comm (X i j)] at hi ⊢
  rw [he i j (Complex.ofReal_injective (mul_right_cancel₀ hx hi))]

theorem rot_comm (U : Rotation d) {A B : CMatrix d} :
    Commute (star (U : CMatrix d)*A*U) (star (U : CMatrix d)*B*U) ↔ Commute A B := by
  let e := (Unitary.conjStarAlgAut ℂ (CMatrix d) U).symm
  change Commute (e A) (e B) ↔ Commute A B
  simp only [Commute,SemiconjBy,← map_mul]
  exact e.injective.eq_iff

theorem synth_transfer {X : CMatrix d} {a b : Fin d → ℝ} (U : Rotation d)
    (h : Commute (synth U a) X) (he : ∀ i j, a i = a j → b i = b j) :
    Commute (synth U b) X := by
  have hs (v) : star (U : CMatrix d) * synth U v * U = diagR v := by
    have hu : star (U : CMatrix d)*(U : CMatrix d) = 1 := U.property.1
    simp only [synth,Matrix.mul_assoc,hu,Matrix.mul_one]
    rw [← Matrix.mul_assoc,hu,Matrix.one_mul]
  rw [← rot_comm U,hs] at h ⊢
  exact diag_transfer h he

theorem exp_transfer (hH : H.IsHermitian) {t : ℝ} (ht : t ≠ 0)
    (h : Commute (exp (t • H)) K) : Commute H K := by
  let U : Rotation d := hH.eigenvectorUnitary
  have he : star (U : CMatrix d) * H * U = diagR hH.eigenvalues := by
    have h₀ := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h₀
    exact h₀
  rw [← rot_comm U,he]
  rw [← rot_comm U] at h
  have hd : star (U : CMatrix d) * exp (t • H) * U =
      diagR (fun i => Real.exp (t * hH.eigenvalues i)) := scaled_spectral hH t
  rw [hd] at h
  exact diag_transfer h (fun i j e => mul_left_cancel₀ ht (Real.exp_injective e))

theorem energy_zero_commute (U : Rotation d) (a v : Fin d → ℝ)
    (h : energy (U : CMatrix d) a v = 0) : Commute (diagR a) (synth U v) := by
  let q (i j) := (a i-a j)^2*Complex.normSq (component (U : CMatrix d) v i j)
  have hq (i j) : 0 ≤ q i j := mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  change (∑ i, ∑ j, q i j) = 0 at h
  have hz (i j) : q i j = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun k _ => hq i k)).mp
      ((sum_eq_zero_iff_of_nonneg (fun k _ => sum_nonneg (fun l _ => hq k l))).mp h i
        (mem_univ _)) j (mem_univ _)
  show diagR a * synth U v = synth U v * diagR a
  ext i j
  rw [diagR, diagonal_mul,mul_diagonal,synth_apply]
  by_cases hij : a i = a j
  · rw [hij,mul_comm]
  have hh := (mul_eq_zero.mp (hz i j)).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hij))
  rw [Complex.normSq_eq_zero.mp hh,mul_zero,zero_mul]

theorem frame_rigid {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (F : Frame H K (offset n m))
    (h : energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) = 0) :
    Commute H K := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < 1 + offset n m := by
    unfold offset
    rw [add_sub_cancel]
    exact div_pos hn' (by linarith)
  have hu := (energy_zero_commute _ _ _ h).symm
  have hv := synth_transfer (b := fun i => Real.exp (F.y i)) F.U hu (by
    intro i j he
    have hc := Real.exp_injective he
    have hy : F.y i = F.y j := mul_left_cancel₀ (by linarith : (m:ℝ) ≠ 0) (by linarith)
    rw [hy])
  have h1 := diag_transfer (b := fun i => Real.exp (1 * F.x i)) hv.symm (by
    intro i j he
    have hc := Real.exp_injective he
    have hx : F.x i = F.x j :=
      mul_left_cancel₀ (by linarith : -(1+offset n m) ≠ 0) (by linarith)
    rw [hx])
  have hc : Commute (exp ((1:ℝ) • H)) (exp ((1:ℝ) • K)) := by
    rw [← rot_comm F.V,F.basis,one_smul ℝ K,F.product]
    have hd : Commute (diagR (fun i => Real.exp (1 * F.x i)))
        (diagR (roots (offset n m) F.x)) := by
      unfold Commute SemiconjBy diagR
      rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _
    exact (hd.mul_right h1).mul_right hd
  exact (exp_transfer hK one_ne_zero (exp_transfer hH one_ne_zero hc).symm).symm

end
end RefinedBMVShift
end AssembledRigidity

-- GoldenCase.lean
section AssembledGoldenCase

/-! The remaining equality case, with one occurrence of each letter,
from a symmetric product at half scale. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace Finset
noncomputable section
variable {d : ℕ} {H K : CMatrix d}

open scoped ComplexOrder

private theorem cyclic_four (A B C D : CMatrix d) :
    (A * (B * (C * D))).trace = (B * (C * (D * A))).trace := by
  rw [trace_mul_comm A]
  simp only [Matrix.mul_assoc]

theorem pair_rigid {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : (A^2*B^2).trace.re ≤ ((A*B)^2).trace.re) : Commute A B := by
  let M := A*B-B*A
  have he : (Mᴴ*M).trace.re = 2*((A^2*B^2).trace.re - ((A*B)^2).trace.re) := by
    unfold M
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,ha.eq,hb.eq,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub]
    simp only [pow_two,Matrix.mul_assoc,Complex.sub_re,cyclic_four B A A B,
      cyclic_four B A B A,← cyclic_four A A B B]
    ring
  have hx := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self M).trace_nonneg
  have hz : (Mᴴ*M).trace = 0 := by
    apply Complex.ext
    · rw [Complex.zero_re,he]
      linarith [hx.1]
    · exact hx.2.symm
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp hz)

theorem one_rigid (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h : averageTrace 1 1 (exp H) (exp K) ≤ (exp (H+K)).trace.re) :
    Commute (exp ((1/2:ℝ) • H)) (exp ((1/2:ℝ) • K)) := by
  let A := (1/2:ℝ) • H
  let B := (1/2:ℝ) • K
  have ha : A.IsHermitian := hH.smul (by exact IsSelfAdjoint.all _)
  have hb : B.IsHermitian := hK.smul (by exact IsSelfAdjoint.all _)
  have half (X : CMatrix d) : (2:ℕ) • ((1/2:ℝ) • X) = X := by
    rw [two_smul,← add_smul]
    norm_num
  have mul (X : CMatrix d) : (exp ((1/2:ℝ) • X))^2 = exp X := by
    rw [pow_two,← Matrix.exp_add_of_commute _ _ (Commute.refl _),← two_smul ℕ,half]
  apply pair_rigid ha.exp hb.exp
  rw [single_pair] at h
  have hh := exponential_le_product ha hb 2 2 Nat.zero_lt_two
  rw [show (2:ℕ) • A = H from half _,show (2:ℕ) • B = K from half _] at hh
  have ht : testProduct A B 2 2 = ((exp A*exp B)^2).trace.re := by
    let E := exp ((1/2:ℝ) • A)
    have he : E*E = exp A := by rw [← pow_two]; exact mul A
    have hp : testProduct A B 2 2 = ((E * exp B * E)^2).trace.re := by
      norm_num [testProduct,E]
    have hc : ((E * exp B * E)^2).trace = (E*E*exp B*(E*E)*exp B).trace := by
      rw [pow_two,← Matrix.mul_assoc _ (E * exp B) E,trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    rw [hp,hc,he,pow_two,Matrix.mul_assoc (exp A * exp B)]
  exact (show ((exp A)^2*(exp B)^2).trace.re ≤ (exp (H+K)).trace.re by
    unfold A B; rw [mul,mul]; exact h).trans (hh.trans_eq ht)

end
end RefinedBMVShift
end AssembledGoldenCase

-- Equality.lean
section AssembledEquality

/-! Equality characterization for the refined BMV lower bound.
The product comparison is only asserted with the smaller count first. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace Finset
noncomputable section
variable {d : ℕ} {H K : CMatrix d}

variable {n m : ℕ}

theorem ordered_product_bound (hn : 0 < n) (h : n ≤ m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) :
    testProduct H K n m ≤ averageTrace n m (exp H) (exp K) := by
  by_cases hm : 2 ≤ m
  · obtain ⟨F⟩ := frame_exists H K hH hK (offset n m)
    refine le_trans (le_add_of_nonneg_right ?_) (quantitative_bound hn h hm F)
    apply mul_nonneg
    · unfold gap
      split <;> positivity
    · unfold energy entryForm
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  · have hn' : n = 1 := by omega
    have hm' : m = 1 := by omega
    subst n m
    rw [product_single,single_pair]

theorem ordered_product_eq_iff (hn : 0 < n) (h : n ≤ m) (hm : 2 ≤ m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) :
    averageTrace n m (exp H) (exp K) = testProduct H K n m ↔ Commute H K := by
  constructor
  · intro he
    obtain ⟨F⟩ := frame_exists H K hH hK (offset n m)
    apply frame_rigid hn hm hH hK F
    have hh := quantitative_bound hn h hm F
    rw [he,add_le_iff_nonpos_right] at hh
    have hp : 0 < gap n m := by
      have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      unfold gap
      split <;> positivity
    apply le_antisymm
    · exact nonpos_of_mul_nonpos_right hh hp
    · unfold energy entryForm
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  · intro hc
    exact le_antisymm ((commuting H K hc n m).le.trans
      (exponential_le_product hH hK n m (hn.trans_le h))) (ordered_product_bound hn h hH hK)

theorem ordered_lower_rigid (hn : 0 < n) (h : n ≤ m)
    (hH : H.IsHermitian) (hK : K.IsHermitian)
    (he : averageTrace n m (exp H) (exp K) = (exp (n • H + m • K)).trace.re) :
    Commute H K := by
  by_cases hm : 2 ≤ m
  · apply (ordered_product_eq_iff hn h hm hH hK).mp
    exact le_antisymm (he.le.trans (exponential_le_product hH hK n m (hn.trans_le h)))
      (ordered_product_bound hn h hH hK)
  have hn' : n = 1 := by omega
  have hm' : m = 1 := by omega
  subst n m
  rw [one_smul,one_smul] at he
  have ht : (1/2:ℝ) ≠ 0 := by norm_num
  exact (exp_transfer hK ht (exp_transfer hH ht (one_rigid hH hK he.le)).symm).symm

theorem lower_eq_iff (hn : 0 < n) (hm : 0 < m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) :
    averageTrace n m (exp H) (exp K) = (exp (n • H + m • K)).trace.re ↔ Commute H K := by
  refine ⟨fun he => ?_,fun hc => commuting H K hc n m⟩
  rcases le_total n m with h|h
  · exact ordered_lower_rigid hn h hH hK he
  · rw [exchange,add_comm (n • H)] at he
    exact (ordered_lower_rigid hm h hK hH he).symm

theorem strict_lower (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hc : ¬ Commute H K) :
    (exp (n • H + m • K)).trace.re < averageTrace n m (exp H) (exp K) :=
  lt_of_le_of_ne (OMA.Physics.refined_bmv_general_lower_bound.main d n m hd hn hm H K hH hK)
    (fun e => hc ((lower_eq_iff hn hm hH hK).mp e.symm))

end
end RefinedBMVShift
end AssembledEquality

-- RightRamp.lean
section AssembledRightRamp

/-! One-sided differences of the first hinge. At the threshold the
limit is zero, even if the measure charges the threshold. -/
namespace RefinedBMVShift
open MeasureTheory Filter Set Topology
noncomputable section

def ramp (h c x : ℝ) := (max x 0 - max (x-h*c) 0)/h

theorem rightRamp_bounds {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (x : ℝ) :
    ramp h c x ∈ Icc 0 c := by
  have hm := mul_nonneg hh.le hc
  constructor
  · exact div_nonneg (sub_nonneg.mpr (max_le_max (sub_le_self _ hm) le_rfl)) hh.le
  · apply (div_le_iff₀ hh).mpr
    rw [mul_comm c h]
    have hb := abs_max_sub_max_le_abs x (x-h*c) 0
    rw [sub_sub_cancel, abs_of_nonneg hm] at hb
    exact (le_abs_self _).trans hb

theorem ramp_zero {h c x : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (hx : x ≤ 0) :
    ramp h c x = 0 := by
  rw [ramp, max_eq_right hx, max_eq_right (sub_nonpos.mpr (hx.trans (mul_nonneg hh.le hc)))]
  simp

theorem ramp_limit {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    Tendsto (fun h => ramp h c x) (𝓝[>] 0) (𝓝 (if 0 < x then c else 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases hx : 0 < x
  · have ht : Tendsto (fun h : ℝ => h*c) (𝓝[>] 0) (𝓝 0) := by
      simpa using (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0) |>
        tendsto_id.mono_left).mul_const c
    filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hx)] with h hh hm
    have hh' : 0 < h := hh
    rw [if_pos hx, ramp, max_eq_left hx.le, max_eq_left (sub_nonneg.mpr (le_of_lt hm)),
      sub_sub_cancel, mul_div_cancel_left₀ _ hh'.ne']
  · filter_upwards [self_mem_nhdsWithin] with h hh
    rw [if_neg hx, ramp_zero hh hc (le_of_not_gt hx)]

def rampIntegral (g : ℝ → ℝ) (h e : ℝ) := ∫ w, g w * ramp h 1 (w-e)

theorem cut_integrable {g : ℝ → ℝ} (hg : Integrable g) {h : ℝ} (hh : 0 < h) (e : ℝ) :
    Integrable (fun w => g w * ramp h 1 (w-e)) := by
  refine hg.mul_bdd (c := 1) ?_ (Eventually.of_forall fun w => ?_)
  · exact (show Continuous (fun w => ramp h 1 (w-e)) by unfold ramp; fun_prop).aestronglyMeasurable
  · have hb := rightRamp_bounds hh zero_le_one (w-e)
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2

theorem cut_limit {g : ℝ → ℝ} (hg : Integrable g) (e : ℝ) :
    Tendsto (fun h => rampIntegral g h e) (𝓝[>] 0) (𝓝 (∫ w in Ioi e, g w)) := by
  rw [← integral_indicator measurableSet_Ioi]
  unfold rampIntegral
  apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖g w‖) _ _ hg.norm
  · refine Eventually.of_forall fun w => ?_
    have ht := (ramp_limit zero_le_one (w-e)).const_mul (g w)
    simpa [indicator, sub_pos] using ht
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (cut_integrable hg hh e).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    refine Eventually.of_forall fun w => ?_
    have hb := rightRamp_bounds (show 0 < h from hh) zero_le_one (w-e)
    rw [norm_mul, Real.norm_of_nonneg hb.1]
    exact mul_le_of_le_one_right (norm_nonneg _) hb.2

theorem cut_bounds {g : ℝ → ℝ} (hg : Integrable g) (hp : ∀ w, 0 ≤ g w)
    {h : ℝ} (hh : 0 < h) (e : ℝ) :
    ‖rampIntegral g h e‖ ≤ ∫ w in Ioi e, g w := by
  rw [← integral_indicator measurableSet_Ioi, Real.norm_of_nonneg
    (show 0 ≤ rampIntegral g h e from integral_nonneg fun w =>
      mul_nonneg (hp w) (rightRamp_bounds hh zero_le_one _).1)]
  apply integral_mono (cut_integrable hg hh e) (hg.indicator measurableSet_Ioi)
  intro w
  change g w * ramp h 1 (w-e) ≤ _
  by_cases hw : w ∈ Ioi e
  · rw [indicator_of_mem hw]
    exact mul_le_of_le_one_right (hp w) (rightRamp_bounds hh zero_le_one _).2
  · rw [indicator_of_notMem hw, ramp_zero hh zero_le_one
      (sub_nonpos.mpr (le_of_not_gt hw)), mul_zero]

end
end RefinedBMVShift
end AssembledRightRamp

-- SlopeDensity.lean
section AssembledSlopeDensity

/-! Move a one-sided difference of an arbitrary integrable test onto
a difference of two hinge sums by translation. The density uses the
lower hinges. Equal total traces give the same difference for upper hinges. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter
noncomputable section
variable {d : ℕ}

def lineDensity (x y : Fin d → ℝ) (w : ℝ) :=
  ∑ i, (max (w-x i) 0 - max (w-y i) 0)

def LineMarginal (ζ : Measure (ℝ × ℝ)) (s : ℝ) (x y : Fin d → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Integrable g →
    (∫ z, g (s*z.1+z.2) ∂ζ) = ∫ w, g w * lineDensity x y w

private theorem density_bound (x y : Fin d → ℝ) (w : ℝ) :
    ‖lineDensity x y w‖ ≤ ∑ i, |y i-x i| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs]
  simpa only [sub_sub_sub_cancel_left] using
    abs_max_sub_max_le_abs (w-x i) (w-y i) 0

private theorem cut_sum (x y : Fin d → ℝ) (w h : ℝ) (g : ℝ → ℝ) :
    (g w * lineDensity x y w - g w * lineDensity x y (w-h))/h =
      (∑ i, g w * ramp h 1 (w-x i)) - ∑ i, g w * ramp h 1 (w-y i) := by
  simp only [lineDensity, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ramp, mul_one, sub_right_comm w h]
  ring

theorem marginal_difference {ζ : Measure (ℝ × ℝ)} {s : ℝ} {x y : Fin d → ℝ}
    (hm : LineMarginal ζ s x y) {g : ℝ → ℝ} (hg : Integrable g)
    {h : ℝ} (hh : 0 < h) :
    (∫ z, (g (s*z.1+z.2)-g (s*z.1+z.2+h))/h ∂ζ) =
      (∑ i, rampIntegral g h (x i)) - ∑ i, rampIntegral g h (y i) := by
  have hc : Continuous (lineDensity x y) := by unfold lineDensity; fun_prop
  have hi : Integrable (fun w => g w * lineDensity x y w) :=
    hg.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall (density_bound x y))
  have hj : Integrable (fun w => g (w+h) * lineDensity x y w) :=
    (hg.comp_add_right h).mul_bdd hc.aestronglyMeasurable (Eventually.of_forall (density_bound x y))
  have hk : Integrable (fun w => g w * lineDensity x y (w-h)) :=
    hg.mul_bdd (hc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun w => density_bound x y (w-h))
  have he : (∫ w, g (w+h) * lineDensity x y w) = ∫ w, g w * lineDensity x y (w-h) := by
    simpa only [add_sub_cancel_right] using
      integral_add_right_eq_self (μ := volume) (fun w => g w * lineDensity x y (w-h)) h
  have hI (v : Fin d → ℝ) (i : Fin d) (_ : i ∈ Finset.univ) := cut_integrable hg hh (v i)
  have ha := integrable_finsetSum _ (hI x)
  have hb := integrable_finsetSum _ (hI y)
  have hs := hm (fun w => (g w - g (w+h))/h) ((hg.sub (hg.comp_add_right h)).div_const h)
  rw [hs]
  simp only [div_mul_eq_mul_div, sub_mul, integral_div, integral_sub hi hj, he]
  rw [← integral_sub hi hk, ← integral_div]
  simp_rw [cut_sum]
  rw [integral_sub ha hb, integral_finsetSum _ (hI x), integral_finsetSum _ (hI y)]
  rfl

end
end RefinedBMVShift
end AssembledSlopeDensity

-- PlaneLimit.lean
section AssembledPlaneLimit

/-! Integrate the one-sided difference of K over the plane first.
Joint integrability follows from the first hinge on each ray. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter Topology Real
noncomputable section
variable {ζ : Measure (ℝ × ℝ)} [IsFiniteMeasure ζ] {r u : ℝ}
  {ν : Measure ℝ} [IsFiniteMeasure ν]

def InBox (ζ : Measure (ℝ × ℝ)) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ᵐ z ∂ζ, z.1 ∈ Ioc (0:ℝ) R ∧ z.2 ∈ Ioc (0:ℝ) R

def planeCut (r u : ℝ) (z : ℝ × ℝ) :=
  if z.1^r*z.2 < u then z.1^r else 0

def planeRamp (r u h : ℝ) (z : ℝ × ℝ) :=
  ramp h (z.1^r) (u-z.1^r*z.2)

theorem plane_limit (hr : 0 < r) (hζ : InBox ζ) (u : ℝ) :
    Tendsto (fun h => ∫ z, planeRamp r u h z ∂ζ) (𝓝[>] 0) (𝓝 (∫ z, planeCut r u z ∂ζ)) := by
  obtain ⟨R,_,hb⟩ := hζ
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => R^r) _ _ (integrable_const _)
  · filter_upwards [hb] with z hz
    simpa only [planeCut, planeRamp, sub_pos] using
      ramp_limit (rpow_nonneg hz.1.1.le r) (u-z.1^r*z.2)
  · refine Eventually.of_forall (fun h => Measurable.aestronglyMeasurable ?_)
    unfold planeRamp ramp
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with h hh
    filter_upwards [hb] with z hz
    have hp := rightRamp_bounds (show 0 < h from hh) (rpow_nonneg hz.1.1.le r) (u-z.1^r*z.2)
    rw [planeRamp, Real.norm_of_nonneg hp.1]
    exact hp.2.trans (Real.rpow_le_rpow hz.1.1.le hz.1.2 hr.le)

private def shiftedK (ν : Measure ℝ) [IsFiniteMeasure ν] (r u h : ℝ) (z : ℝ × ℝ) (s : ℝ) :=
  betaKernel ν r u s (s*z.1+z.2+h)

private theorem shift_joint (hr : 0 < r) (hn : BinLaw r ν) (hu : 0 < u) (hζ : InBox ζ)
    {h : ℝ} (hh : 0 ≤ h) :
    Integrable (Function.uncurry (shiftedK ν r u h)) (ζ.prod (volume.restrict (Ioi (0:ℝ)))) := by
  obtain ⟨_,_,hb⟩ := hζ
  have hm : Measurable (Function.uncurry (shiftedK ν r u h)) :=
    (beta_meas ν r u).comp (show Measurable (fun x : (ℝ × ℝ) × ℝ =>
      (x.2,x.2*x.1.1+x.1.2+h)) by fun_prop)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hb] with z hz
    simp only [Function.uncurry, shiftedK, add_assoc]
    exact ray_integrable hr hn hz.1.1 (add_pos_of_pos_of_nonneg hz.2.1 hh) hu
  · have hm' := hm.stronglyMeasurable.norm.integral_prod_right'
      (ν := volume.restrict (Ioi (0:ℝ)))
    refine (integrable_const u).mono' hm'.aestronglyMeasurable ?_
    filter_upwards [hb] with z hz
    have hp := add_pos_of_pos_of_nonneg hz.2.1 hh
    simp only [Function.uncurry, shiftedK, add_assoc,
      Real.norm_of_nonneg (betaKernel_nonneg ν hr _ _ _), ray_hinge hr hn hz.1.1 hp hu]
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (mul_nonneg (rpow_nonneg hz.1.1.le _) hp.le)) hu.le

theorem plane_swap (hr : 0 < r) (hn : BinLaw r ν) (hu : 0 < u) (hζ : InBox ζ)
    {h : ℝ} (hh : 0 < h) :
    (∫ z, planeRamp r u h z ∂ζ) = ∫ s in Ioi (0:ℝ), ∫ z,
      (betaKernel ν r u s (s*z.1+z.2) - betaKernel ν r u s (s*z.1+z.2+h))/h ∂ζ := by
  have h₀ := shift_joint hr hn hu hζ (le_refl (0:ℝ))
  have h₁ := shift_joint hr hn hu hζ hh.le
  let f := fun (z : ℝ × ℝ) (s : ℝ) =>
    (shiftedK ν r u 0 z s - shiftedK ν r u h z s)/h
  have hi : Integrable (Function.uncurry f) (ζ.prod (volume.restrict (Ioi (0:ℝ)))) :=
    (h₀.sub h₁).div_const h
  have he := integral_integral_swap hi
  simp only [f, shiftedK, add_zero] at he
  rw [← he]
  obtain ⟨_,_,hb⟩ := hζ
  refine integral_congr_ae ?_
  filter_upwards [hb] with z hz
  have hp := add_pos hz.2.1 hh
  simp only [add_assoc]
  rw [integral_div, integral_sub (ray_integrable hr hn hz.1.1 hz.2.1 hu)
    (ray_integrable hr hn hz.1.1 hp hu), ray_hinge hr hn hz.1.1 hz.2.1 hu,
    ray_hinge hr hn hz.1.1 hp hu]
  rw [planeRamp, ramp, mul_add, ← sub_sub, mul_comm (z.1^r) h]

end
end RefinedBMVShift
end AssembledPlaneLimit

-- SlopeLimit.lean
section AssembledSlopeLimit

/-! Dominated convergence on the pencil side of a line marginal. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter Topology
noncomputable section
variable {d : ℕ} {r u : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]

structure Rays (e : ℝ → Fin d → ℝ) : Prop where
  meas : ∀ i, Measurable (fun s => e s i)
  floor : ∀ i, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s : ℝ, 0 < s → s*a+b ≤ e s i

def cutTrace (ν : Measure ℝ) [IsFiniteMeasure ν] (r u : ℝ)
    (e : ℝ → Fin d → ℝ) (h s : ℝ) :=
  ∑ i, rampIntegral (betaKernel ν r u s) h (e s i)

private def cutBound (ν : Measure ℝ) [IsFiniteMeasure ν] (r u : ℝ)
    (e : ℝ → Fin d → ℝ) (s : ℝ) :=
  ∑ i, ∫ w in Ioi (e s i), betaKernel ν r u s w

variable {e : ℝ → Fin d → ℝ}

private theorem trace_meas (he : Rays e) (ν : Measure ℝ) [IsFiniteMeasure ν] (r u h : ℝ) :
    StronglyMeasurable (cutTrace ν r u e h) := by
  apply Finset.stronglyMeasurable_fun_sum
  intro i _
  have hm : StronglyMeasurable (fun z : ℝ × ℝ =>
      betaKernel ν r u z.1 z.2 * ramp h 1 (z.2-e z.1 i)) := by
    apply Measurable.stronglyMeasurable
    apply (beta_meas ν r u).mul
    have hm : Measurable (fun z : ℝ × ℝ => e z.1 i) := (he.meas i).comp measurable_fst
    exact (show Continuous (ramp h 1) by unfold ramp; fun_prop).measurable.comp
      (measurable_snd.sub hm)
  exact hm.integral_prod_right'

private theorem cut_majorant (hr : 0 < r) (hn : BinLaw r ν) (e : ℝ → Fin d → ℝ)
    {h s : ℝ} (hh : 0 < h) (hs : 0 < s) :
    ‖cutTrace ν r u e h s‖ ≤ cutBound ν r u e s := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact cut_bounds (inner_integrable hr hn u hs) (betaKernel_nonneg ν hr u s) hh (e s i)

private theorem cut_bound_int (hr : 0 < r) (hn : BinLaw r ν) (hu : 0 ≤ u) (he : Rays e) :
    IntegrableOn (cutBound ν r u e) (Ioi 0) := by
  exact integrable_finsetSum _ fun i _ => outer_integrable hr hn hu (he.meas i) (he.floor i)

theorem cut_trace_int (hr : 0 < r) (hn : BinLaw r ν) (hu : 0 ≤ u) (he : Rays e)
    {h : ℝ} (hh : 0 < h) : IntegrableOn (cutTrace ν r u e h) (Ioi 0) :=
  (cut_bound_int hr hn hu he).mono' (trace_meas he ν r u h).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hs => cut_majorant hr hn e hh hs)

theorem cut_trace_tendsto (hr : 0 < r) (hn : BinLaw r ν) (hu : 0 ≤ u) (he : Rays e) :
    Tendsto (fun h => 2 * ∫ s in Ioi (0:ℝ), cutTrace ν r u e h s) (𝓝[>] 0)
      (𝓝 (lo (betaKernel ν r) e u)) := by
  have heq : lo (betaKernel ν r) e u = 2 * ∫ s in Ioi (0:ℝ), cutBound ν r u e s := by
    simp [lo, pencilSum, cutBound, ← Finset.mul_sum, integral_const_mul]
  rw [heq]
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ (cut_bound_int hr hn hu he)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_)
    exact tendsto_finsetSum _ (fun i _ => cut_limit (inner_integrable hr hn u hs) (e s i))
  · exact Eventually.of_forall fun h => (trace_meas he ν r u h).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun _ hs => cut_majorant hr hn e hh hs

end
end RefinedBMVShift
end AssembledSlopeLimit

-- UnitMoments.lean
section AssembledUnitMoments

/-! Positive real moments on the unit interval, closed under finite products
and pointwise limits. A single Euler quotient is a mixture of a point
mass at one and a power of a uniform random variable. -/

namespace RefinedBMVShift
open Set Real MeasureTheory Filter Topology
noncomputable section

abbrev Segment := ↥(Icc (0:ℝ) 1)
def UnitMoments (f : ℝ → ℝ) : Prop :=
  ∃ μ : ProbabilityMeasure Segment, ∀ q : ℝ, 0 < q →
    (∫ x, (x.val:ℝ)^q ∂(μ : Measure Segment)) = f q

private def topPoint : Segment := ⟨1, zero_le_one, le_rfl⟩

theorem UnitMoments.one : UnitMoments (fun _ => 1) := by
  refine ⟨⟨Measure.dirac topPoint, inferInstance⟩, fun q _ => ?_⟩
  change (∫ x : Segment, (x.val:ℝ)^q ∂Measure.dirac topPoint) = 1
  rw [integral_dirac]
  exact Real.one_rpow _

private def clip := projIcc (0:ℝ) 1 zero_le_one
private theorem clip_val {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : (clip x).val = x := by
  rw [clip, projIcc_of_mem zero_le_one h]

theorem UnitMoments.mul {f g : ℝ → ℝ} (hf : UnitMoments f) (hg : UnitMoments g) :
    UnitMoments (fun q => f q * g q) := by
  obtain ⟨μ,hμ⟩ := hf
  obtain ⟨ν,hν⟩ := hg
  let m := (μ : Measure Segment).prod (ν : Measure Segment)
  let P := fun z : Segment × Segment => clip (z.1.val * z.2.val)
  have hp : Measurable P := (continuous_projIcc.comp
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))).measurable
  have pm : IsProbabilityMeasure (m.map P) := by
    constructor
    rw [Measure.map_apply hp MeasurableSet.univ, preimage_univ]
    simp [m]
  refine ⟨⟨m.map P, pm⟩, fun q hq => ?_⟩
  change (∫ x : Segment, (x.val:ℝ)^q ∂m.map P) = f q * g q
  have hh : Continuous (fun x : Segment => x.val ^ q) :=
    (Real.continuous_rpow_const hq.le).comp continuous_subtype_val
  rw [integral_map hp.aemeasurable hh.aestronglyMeasurable, ← hμ q hq, ← hν q hq,
    ← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change (clip (z.1.val * z.2.val)).val ^ q = (z.1.val ^ q) * (z.2.val ^ q)
  rw [clip_val ⟨mul_nonneg z.1.property.1 z.2.property.1,
    mul_le_one₀ z.1.property.2 z.2.property.1 z.2.property.2⟩,
    Real.mul_rpow z.1.property.1 z.2.property.1]

theorem UnitMoments.limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, UnitMoments (f n))
    (hg : ∀ q : ℝ, 0 < q → Tendsto (fun n => f n q) atTop (𝓝 (g q))) :
    UnitMoments g := by
  unfold UnitMoments at hf
  choose μ hμ using hf
  obtain ⟨ν,hν⟩ := exists_clusterPt_of_compactSpace (map μ atTop)
  let l := 𝓝 ν ⊓ map μ atTop
  have : NeBot l := hν
  have ht : Tendsto id l (𝓝 ν) := tendsto_id.mono_left inf_le_left
  refine ⟨ν, fun q hq => ?_⟩
  let φ := BoundedContinuousFunction.mkOfCompact
    (⟨fun x : Segment => x.val ^ q, (Real.continuous_rpow_const hq.le).comp
      continuous_subtype_val⟩ : C(Segment, ℝ))
  have hv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht φ
  have hi : Tendsto (fun ρ : ProbabilityMeasure Segment =>
      ∫ x, φ x ∂(ρ : Measure Segment)) (map μ atTop) (𝓝 (g q)) := by
    rw [tendsto_map'_iff]
    exact (hg q hq).congr (fun n => (hμ n q hq).symm)
  exact tendsto_nhds_unique hv (hi.mono_left inf_le_right)

private theorem power_int (μ : Measure Segment) [IsFiniteMeasure μ] {q : ℝ} (hq : 0 < q) :
    Integrable (fun x : Segment => x.val ^ q) μ := by
  have hc : Continuous (fun x : Segment => x.val ^ q) :=
    (Real.continuous_rpow_const hq.le).comp continuous_subtype_val
  refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (rpow_nonneg x.property.1 q)]
  exact rpow_le_one x.property.1 x.property.2 hq.le

theorem UnitMoments.factor {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) :
    UnitMoments (fun q => (1+a*q)/(1+b*q)) := by
  let c := a/b
  have h₁ : 0 ≤ c := div_nonneg ha hb.le
  have h₂ : 0 ≤ 1-c := sub_nonneg.mpr ((div_le_one hb).mpr hab)
  let P := fun t : ℝ => clip (t^b)
  have hP : Measurable P :=
    (continuous_projIcc.comp (Real.continuous_rpow_const hb.le)).measurable
  let ν := (volume.restrict (Ioc (0:ℝ) 1)).map P
  have pn : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [Measure.map_apply hP MeasurableSet.univ, preimage_univ]
    simp
  let μ := ENNReal.ofReal c • Measure.dirac topPoint + ENNReal.ofReal (1-c) • ν
  have pm : IsProbabilityMeasure μ := by
    constructor
    simp [μ, ← ENNReal.ofReal_add h₁ h₂]
  refine ⟨⟨μ,pm⟩, fun q hq => ?_⟩
  have hh : Continuous (fun x : Segment => x.val ^ q) :=
    (Real.continuous_rpow_const hq.le).comp continuous_subtype_val
  have hv : (∫ x : Segment, x.val ^ q ∂ν) = 1/(1+b*q) := by
    unfold ν
    rw [integral_map hP.aemeasurable hh.aestronglyMeasurable]
    have hp : 0 < b*q := mul_pos hb hq
    calc
      _ = ∫ t in Ioc (0:ℝ) 1, t^(b*q) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        change (clip (t^b)).val ^ q = t ^ (b*q)
        rw [clip_val ⟨rpow_nonneg ht.1.le b, rpow_le_one ht.1.le ht.2 hb.le⟩,
          rpow_mul ht.1.le]
      _ = _ := by
        rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
          one_rpow, zero_rpow (by positivity), sub_zero, add_comm]
  change (∫ x : Segment, x.val ^ q ∂μ) = (1+a*q)/(1+b*q)
  unfold μ
  rw [integral_add_measure ((power_int (Measure.dirac topPoint) hq).smul_measure ENNReal.ofReal_ne_top)
      ((power_int ν hq).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, hv, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal h₁, ENNReal.toReal_ofReal h₂, show topPoint.val = 1 from rfl, one_rpow]
  unfold c
  field_simp
  ring

end
end RefinedBMVShift
end AssembledUnitMoments

-- EulerPair.lean
section AssembledEulerPair

/-! Pair the last Euler factors. The larger of i/r and j/s is always
at least (i+j)/(r+s), so one of the two last factors can be removed
by a probability mixture. No sorting or rationality assumption is needed. -/
namespace RefinedBMVShift
open Real MeasureTheory Set Filter Topology
noncomputable section

def eulerPart (x : ℝ) (n : ℕ) :=
  ∏ k ∈ Finset.range n, (1 + x/((k:ℝ)+1))

def eulerPair (r s : ℝ) (i j : ℕ) (q : ℝ) :=
  eulerPart (r*q) i * eulerPart (s*q) j / eulerPart ((r+s)*q) (i+j)

theorem eulerPart_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < eulerPart x n :=
  Finset.prod_pos (fun k _ => by positivity)

private theorem pair_flip (r s : ℝ) (i j : ℕ) : eulerPair r s i j = eulerPair s r j i := by
  ext q
  unfold eulerPair
  rw [mul_comm (eulerPart _ _), add_comm r, Nat.add_comm i]

private theorem pair_step {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (i j : ℕ)
    (h : r*j ≤ s*((i:ℝ)+1)) (ih : UnitMoments (eulerPair r s i j)) :
    UnitMoments (eulerPair r s (i+1) j) := by
  have he : r/((i:ℝ)+1) ≤ (r+s)/((i:ℝ)+j+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  have eq : eulerPair r s (i+1) j = fun q => eulerPair r s i j q *
      ((1 + r/((i:ℝ)+1)*q)/(1+(r+s)/((i:ℝ)+j+1)*q)) := by
    funext q
    unfold eulerPair eulerPart
    rw [show i+1+j = i+j+1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
      Nat.cast_add]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [eq]
  exact ih.mul (UnitMoments.factor (by positivity) (by positivity) he)

theorem euler_pair_law {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (i j : ℕ) :
    UnitMoments (eulerPair r s i j) := by
  suffices aux : ∀ n i j : ℕ, i+j=n → UnitMoments (eulerPair r s i j) from
    aux _ i j rfl
  intro n
  induction n with
  | zero =>
    intro i j h
    have : i = 0 := by omega
    have : j = 0 := by omega
    subst i j
    rw [show eulerPair r s 0 0 = fun _ => 1 by funext q; simp [eulerPair, eulerPart]]
    exact UnitMoments.one
  | succ n ih =>
    intro i j h
    by_cases hl : r*j ≤ s*i
    · cases i with
      | zero =>
        have hj : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
        simp only [Nat.cast_zero, mul_zero] at hl
        exact (not_lt.mpr hl (mul_pos hr hj)).elim
      | succ i =>
        exact pair_step hr hs i j (by simpa using hl) (ih _ _ (by omega))
    · cases j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero] at hl
        exact (hl (by positivity)).elim
      | succ j =>
        rw [pair_flip]
        apply pair_step hs hr j i
        · simpa using (le_of_not_ge hl)
        · rw [pair_flip]
          exact ih _ _ (by omega)

end
end RefinedBMVShift
end AssembledEulerPair

-- EulerLimit.lean
section AssembledEulerLimit

/-! Euler's limit for the gamma function with truncations i = floor(r n)
and j = n. The ratio of the truncation powers gives the exact support
radius. The construction works for every positive real r. -/
namespace RefinedBMVShift
open Real Filter Topology
noncomputable section

def binRadius (r : ℝ) := (1+r)^(1+r) / r^r
def binMellin (r q : ℝ) :=
  Gamma ((1+r)*q+1) / (Gamma (r*q+1) * Gamma (q+1))

private def truncG (x : ℝ) (n : ℕ) := (n:ℝ)^x / eulerPart x n

private theorem truncG_eq {x : ℝ} (hx : 0 < x) (n : ℕ) :
    truncG x n = x * GammaSeq x n := by
  have he : eulerPart x n =
      (∏ k ∈ Finset.range n, (x + ((k:ℝ)+1))) / (n.factorial:ℝ) := by
    unfold eulerPart
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro k _
    push_cast
    field_simp
    ring
  rw [truncG, he, GammaSeq, Finset.prod_range_succ', Nat.cast_zero, add_zero]
  simp only [Nat.cast_succ]
  field_simp

private theorem truncG_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (truncG x) atTop (𝓝 (Gamma (x+1))) := by
  rw [Gamma_add_one hx.ne']
  exact ((GammaSeq_tendsto_Gamma x).const_mul x).congr (fun n => (truncG_eq hx n).symm)

private theorem trunc_identity {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    eulerPair r 1 i j q =
      truncG ((1+r)*q) (i+j) / (truncG (r*q) i * truncG q j) *
      (((i:ℝ)/j)^(r*q) / (1+(i:ℝ)/j)^((1+r)*q)) := by
  have hi' : 0 < (i:ℝ) := by positivity
  have hj' : 0 < (j:ℝ) := by positivity
  have h₁ := eulerPart_pos (mul_pos hr hq) i
  have h₂ := eulerPart_pos hq j
  have h₃ := eulerPart_pos (mul_pos (show 0 < 1+r by positivity) hq) (i+j)
  have he : 1+(i:ℝ)/j = ((i:ℝ)+j)/j := by field_simp; ring
  rw [eulerPair, one_mul, add_comm r, truncG, truncG, truncG, Nat.cast_add, he,
    div_rpow hi'.le hj'.le, div_rpow (by positivity) hj'.le,
    show (j:ℝ)^((1+r)*q) = (j:ℝ)^q * (j:ℝ)^(r*q) by
      rw [add_mul, one_mul, rpow_add hj']]
  field_simp

theorem binRadius_pos {r : ℝ} (hr : 0 < r) : 0 < binRadius r := by
  unfold binRadius
  positivity

theorem normalized_moments {r : ℝ} (hr : 0 < r) :
    UnitMoments (fun q => binMellin r q / binRadius r ^ q) := by
  let i := fun n : ℕ => ⌊r * (n:ℝ)⌋₊
  have hi : Tendsto i atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  have hm : Tendsto (fun n => i n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n (i n)) tendsto_id
  have ht : Tendsto (fun n => (i n:ℝ)/n) atTop (𝓝 r) :=
    (tendsto_nat_floor_mul_div_atTop hr.le).comp tendsto_natCast_atTop_atTop
  apply UnitMoments.limit (f := fun n => eulerPair r 1 (i n) n)
    (fun n => euler_pair_law hr one_pos (i n) n)
  intro q hq
  have hh := ((truncG_limit (mul_pos (show 0 < 1+r by positivity) hq)).comp hm).div
    (((truncG_limit (mul_pos hr hq)).comp hi).mul (truncG_limit hq))
    (mul_ne_zero (Gamma_pos_of_pos (by positivity)).ne' (Gamma_pos_of_pos (by positivity)).ne')
  have hf := (ht.rpow_const (p := r*q) (Or.inl hr.ne')).div
    ((ht.const_add 1).rpow_const (p := (1+r)*q) (Or.inl (by positivity))) (by positivity)
  have he : binMellin r q / binRadius r ^ q =
      binMellin r q * (r^(r*q)/(1+r)^((1+r)*q)) := by
    rw [binRadius, div_rpow (by positivity) (by positivity),
      ← rpow_mul (by positivity), ← rpow_mul hr.le, div_div_eq_mul_div, mul_div_assoc]
  rw [he]
  apply (hh.mul hf).congr'
  filter_upwards [hi.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hn hn'
  exact (trunc_identity hr hq hn hn').symm

end
end RefinedBMVShift
end AssembledEulerLimit

-- BinomialLaw.lean
section AssembledBinomialLaw

/-! Sharp support and exclusion of a zero atom. The resulting measure
has the positive real Mellin moments and the required integer moments. -/

namespace RefinedBMVShift
open Real MeasureTheory Set Filter Topology
noncomputable section

theorem radius_bump {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (0:ℝ) 1) :
    binRadius r * bump r t ≤ 1 := by
  have ht' := ht.1
  have hu : 0 < 1-t := sub_pos.mpr ht.2
  have hp : 0 < 1+r := by positivity
  have hg := geom_mean_le_arith_mean2_weighted
    (show 0 ≤ r/(1+r) by positivity) (show 0 ≤ 1/(1+r) by positivity)
    (show 0 ≤ (1+r)*t/r by positivity) (show 0 ≤ (1+r)*(1-t) by positivity)
    (by field_simp; ring)
  have he : r/(1+r)*((1+r)*t/r)+1/(1+r)*((1+r)*(1-t)) = 1 := by field_simp; ring
  rw [he] at hg
  have hx := rpow_le_one (by positivity) hg hp.le
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
    ← rpow_mul (by positivity), div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne',
    rpow_one, div_rpow (by positivity) hr.le, mul_rpow hp.le ht'.le] at hx
  rw [binRadius, bump, rpow_add hp, rpow_one]
  convert hx using 1
  ring

private theorem mellin_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun q => binMellin r q / binRadius r ^ q) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h (a : ℝ) : Tendsto (fun q : ℝ => Gamma (a*q+1)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h₁ : ContinuousAt Gamma 1 :=
      (Real.differentiableAt_Gamma (fun m => by linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt
    have h₂ : Tendsto (fun q : ℝ => a*q+1) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      simpa [ContinuousWithinAt] using (continuousAt_id.const_mul a |>.add_const 1 :
        ContinuousAt (fun q : ℝ => a*q+1) 0).continuousWithinAt (s := Ioi 0)
    simpa [Function.comp_def] using h₁.tendsto.comp h₂
  have hp := (Real.continuousAt_const_rpow (b := 0) (binRadius_pos hr).ne').continuousWithinAt
    (s := Ioi (0:ℝ))
  have hx := ((h (1+r)).div ((h r).mul (h 1)) (by norm_num)).div hp (by simp)
  simp only [one_mul, rpow_zero, div_one] at hx
  exact hx

private theorem pos_ae {r : ℝ} (hr : 0 < r) (μ : Measure Segment) [IsProbabilityMeasure μ]
    (h : ∀ q : ℝ, 0 < q → (∫ x : Segment, x.val^q ∂μ) = binMellin r q / binRadius r ^ q) :
    ∀ᵐ x ∂μ, 0 < x.val := by
  let S := {x : Segment | 0 < x.val}
  have hs : MeasurableSet S := measurableSet_lt measurable_const measurable_subtype_coe
  have hm : 1 ≤ μ.real S := by
    apply le_of_tendsto (mellin_zero hr)
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq' : 0 < q := hq
    rw [← h q hq']
    have hi := (integrable_const (μ := μ) (1:ℝ)).indicator hs
    have hl : ∀ x : Segment, x.val^q ≤ S.indicator (fun _ => (1:ℝ)) x := by
      intro x
      by_cases hx : 0 < x.val
      · rw [indicator_of_mem (show x ∈ S from hx)]
        exact rpow_le_one x.property.1 x.property.2 hq'.le
      · rw [indicator_of_notMem (show x ∉ S from hx),
          le_antisymm (not_lt.mp hx) x.property.1, zero_rpow hq'.ne']
    have hc : Continuous (fun x : Segment => x.val ^ q) :=
      (Real.continuous_rpow_const hq'.le).comp continuous_subtype_val
    have hh := hi.mono_nonneg hc.aestronglyMeasurable
      (Eventually.of_forall fun x => rpow_nonneg x.property.1 q) (Eventually.of_forall hl)
    simpa [integral_indicator hs] using integral_mono hh hi hl
  change S ∈ ae μ
  rw [mem_ae_iff_prob_eq_one hs, ← ENNReal.toReal_eq_one_iff]
  change μ.real S = 1
  exact le_antisymm ((measureReal_mono (μ := μ) (subset_univ S)).trans_eq probReal_univ) hm

theorem bin_law_exists {r : ℝ} (hr : 0 < r) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ BinLaw r ν ∧
      ∀ q : ℝ, 0 < q → (∫ x, x^q ∂ν) = binMellin r q := by
  obtain ⟨μ,hμ⟩ := normalized_moments hr
  let D := binRadius r
  have hd : 0 < D := binRadius_pos hr
  let f := fun x : Segment => D*x.val
  have hf : Measurable f := measurable_const.mul measurable_subtype_coe
  let ν := (μ : Measure Segment).map f
  have pv : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]
  have hm (q : ℝ) (hq : 0 < q) : (∫ x, x^q ∂ν) = binMellin r q := by
    unfold ν
    rw [integral_map hf.aemeasurable (continuous_rpow_const hq.le).aestronglyMeasurable]
    calc
      _ = ∫ x : Segment, D^q * x.val^q ∂(μ : Measure Segment) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => mul_rpow hd.le x.property.1
      _ = _ := by
        rw [integral_const_mul, hμ q hq]
        exact mul_div_cancel₀ _ (rpow_pos_of_pos hd q).ne'
  refine ⟨ν, pv, ⟨?_,?_⟩, hm⟩
  · have hb : ∀ᵐ x ∂ν, x ∈ Ioc (0:ℝ) D := by
      apply (ae_map_iff hf.aemeasurable measurableSet_Ioc).mpr
      filter_upwards [pos_ae hr (μ : Measure Segment) hμ] with x hx
      exact ⟨mul_pos hd hx, mul_le_of_le_one_right hd.le x.property.2⟩
    filter_upwards [hb] with x hx
    refine ⟨hx.1, fun t ht => ?_⟩
    exact (mul_le_mul_of_nonneg_right hx.2
      (mul_nonneg (rpow_nonneg ht.1.le r) (sub_nonneg.mpr ht.2.le))).trans (radius_bump hr ht)
  · intro j
    cases j with
    | zero => simp [binMoment]
    | succ j =>
      simpa only [rpow_natCast, binMoment, binMellin] using hm (↑(j+1:ℕ)) (by positivity)

end
end RefinedBMVShift
end AssembledBinomialLaw

-- BetaReduction.lean
section AssembledBetaReduction

/-! Isolate the remaining bridge: a planar rule and its compatibility with
the integral of scalar slope tests. No quadratic evaluations, eigenvalue
ordering, or integrability of the matrix pencil are requested as data. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Real MeasureTheory Set
noncomputable section
variable {d : ℕ} {H K : CMatrix d} {p : ℝ}

def slopeTest (ν : Measure ℝ) (p u : ℝ) : Tests := fun z =>
  ∫ s in Ioi (0:ℝ), 2 * ∫ w in Ioi (s*z.1+z.2), betaKernel ν (1+p) u s w

structure SlopeTransfer (F : Frame H K p) (ν : Measure ℝ) where
  R : ℝ
  radius : 0 ≤ R
  bound : ∀ i, exp (F.y i) ≤ R
  W : (Fin d → ℝ) → Functional
  σ : (Fin d → ℝ) → Measure (ℝ × ℝ)
  finite : ∀ V, IsFiniteMeasure (σ V)
  support : ∀ᵐ z ∂(σ (fun i => exp (F.y i))), threshold p z ∈ Icc 0 R
  positive : ∀ᵐ z ∂(σ (fun i => exp (F.y i))), 0 < z.1
  monomial : ∀ (j k : ℕ), 2 ≤ k →
    W (fun i => exp (F.y i)) (mon j k) = (k:ℝ)*((k:ℝ)-1)/2 *
      ∫ z, z.1^j * z.2^(k-2) / factor p z.1 ∂(σ (fun i => exp (F.y i)))
  ordinary : ∀ V, (∀ i, 0 < V i) → V ≤ (fun i => exp (F.y i)) →
    PositiveProjection (W V) F.x (secondMatrix F.U p F.x V)
  localizes : ∀ (V : Fin d → ℝ), (∀ i, 0 < V i) → V ≤ (fun i => exp (F.y i)) →
    ∀ f g : Tests, (∀ a b : ℝ, 0 < a → 0 < b → f (a,b) = g (a,b)) → W V f = W V g
  evaluations : ∀ (u : ℝ) (V : Fin d → ℝ), 0 ≤ u → u ≤ R → (∀ i, 0 < V i) →
    V ≤ (fun i => exp (F.y i)) →
    W V (upperTest p u) = (σ V).real (threshold p ⁻¹' Ici u) ∧
    W V (slopeTest ν p u) =
      lo (betaKernel ν (1+p)) (orderedPencil F.U p F.x V) u

def SlopeTransfer.toProjection {F : Frame H K p} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (D : SlopeTransfer F ν) (hp : -1 < p) (h : BinLaw (1+p) ν) : ProjectionInputs F where
  R := D.R
  radius := D.radius
  bound := D.bound
  kernel := betaLower F.U F.x hp h
  W := D.W
  σ := D.σ
  finite := D.finite
  support := D.support
  positive := D.positive
  monomial := D.monomial
  ordinary := D.ordinary
  tests u V hu hR hv hV := by
    obtain ⟨up,low⟩ := D.evaluations u V hu hR hv hV
    refine ⟨up,Eq.trans ?_ low⟩
    apply D.localizes V hv hV
    intro a b ha hb
    rcases hu.eq_or_lt with he|he
    · subst u
      have hh : 0 ≤ threshold p (a,b) := mul_nonneg (exp_pos _).le hb.le
      simp [slopeTest, betaKernel, lowerTest, max_eq_right (neg_nonpos.mpr hh)]
    · exact (betaLower_scalar F.U F.x hp h ha hb he).symm

def BinomialLaws : Prop := ∀ r : ℝ, 0 < r → r ≤ 2 →
  ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ BinLaw r ν

def SlopeTransfers (d : ℕ) : Prop :=
  ∀ (H K : CMatrix d), H.IsHermitian → K.IsHermitian →
    ∀ (p : ℝ), -1 < p → p ≤ 1 → ∀ F : Frame H K p,
    ∀ ν : Measure ℝ, IsFiniteMeasure ν → BinLaw (1+p) ν → Nonempty (SlopeTransfer F ν)

theorem projection_of_transfer (laws : BinomialLaws) (transfer : SlopeTransfers d) :
    ProjectionExistence d := by
  intro H K hH hK p hp hp' F
  obtain ⟨ν,hν,h⟩ := laws (1+p) (by linarith) (by linarith)
  obtain ⟨D⟩ := transfer H K hH hK p hp hp' F ν hν h
  exact ⟨D.toProjection hp h⟩

theorem general_of_transfer (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (laws : BinomialLaws) (transfer : SlopeTransfers d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_projection d n m hd hn hm H K hH hK (projection_of_transfer laws transfer)

end
end RefinedBMVShift
end AssembledBetaReduction

-- TransferBound.lean
section AssembledTransferBound

/-! The beta integral now has no unproved scalar hypothesis. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound

theorem binomial_laws : BinomialLaws := by
  intro r hr _
  obtain ⟨ν,hν,h,_⟩ := bin_law_exists hr
  exact ⟨ν, inferInstance, h⟩

theorem general_of_slope (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (transfer : SlopeTransfers d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_transfer d n m hd hn hm H K hH hK binomial_laws transfer

end RefinedBMVShift
end AssembledTransferBound

-- LowerMarginal.lean
section AssembledLowerMarginal

/-! Transfer from a line marginal of a positive planar measure. No
smooth approximation, density of the planar measure or cutoff-null
assumption is needed. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter Topology Real
noncomputable section
variable {d : ℕ} {r u : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
  {ζ : Measure (ℝ × ℝ)} [IsFiniteMeasure ζ]

theorem lower_marginal (hr : 0 < r) (hn : BinLaw r ν) (hu : 0 < u) (hζ : InBox ζ)
    {x y : ℝ → Fin d → ℝ} (hx : Rays x) (hy : Rays y)
    (hm : ∀ s : ℝ, 0 < s → LineMarginal ζ s (x s) (y s)) :
    2 * (∫ z, planeCut r u z ∂ζ) =
      lo (betaKernel ν r) x u - lo (betaKernel ν r) y u := by
  have ht := (plane_limit hr hζ u).const_mul 2
  have hv := (cut_trace_tendsto hr hn hu.le hx).sub (cut_trace_tendsto hr hn hu.le hy)
  refine tendsto_nhds_unique (ht.congr' ?_) hv
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  rw [plane_swap hr hn hu hζ hh', ← mul_sub,
    ← integral_sub (cut_trace_int hr hn hu.le hx hh') (cut_trace_int hr hn hu.le hy hh')]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  exact marginal_difference (hm s hs) (inner_integrable hr hn u hs) hh'

def atomPencil (a b : Fin d → ℝ) (s : ℝ) (i : Fin d) := s*a i + b i

theorem atom_rays {a b : Fin d → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    Rays (atomPencil a b) where
  meas i := by unfold atomPencil; fun_prop
  floor i := ⟨a i,b i,ha i,hb i,fun _ _ => le_rfl⟩

theorem atom_lower (hr : 0 < r) (hn : BinLaw r ν) (hu : 0 < u)
    {a b : Fin d → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    lo (betaKernel ν r) (atomPencil a b) u =
      ∑ i, (max (u - (a i)^r*b i) 0)^2/(a i)^r := by
  unfold lo pencilSum atomPencil
  rw [integral_finsetSum _ (fun i _ => ((square_data hr hn (ha i) (hb i) hu).1.const_mul 2))]
  exact Finset.sum_congr rfl fun i _ => square_hinge hr hn (ha i) (hb i) hu

theorem pinching_lower {p : ℝ} (hp : -1 < p) (hn : BinLaw (1+p) ν) (hu : 0 ≤ u)
    (hζ : InBox ζ) {a b : Fin d → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {x : ℝ → Fin d → ℝ} (hx : Rays x)
    (hm : ∀ s : ℝ, 0 < s → LineMarginal ζ s (x s) (atomPencil a b s)) :
    (∑ i, lowerTest p u (a i,b i)) + 2 * (∫ z, planeCut (1+p) u z ∂ζ) =
      lo (betaKernel ν (1+p)) x u := by
  have hr : 0 < 1+p := by linarith
  have he (i) : lowerTest p u (a i,b i) =
      (max (u-(a i)^(1+p)*b i) 0)^2/(a i)^(1+p) := by
    simp only [lowerTest, threshold, factor, Real.rpow_def_of_pos (ha i), mul_comm (1+p)]
  simp_rw [he]
  rcases hu.eq_or_lt with hz|hu
  · subst u
    have h₁ : (∫ z, planeCut (1+p) 0 z ∂ζ) = 0 := by
      obtain ⟨_,_,hs⟩ := hζ
      refine (integral_congr_ae ?_).trans (integral_zero (ℝ × ℝ) ℝ (μ := ζ))
      filter_upwards [hs] with z hz
      rw [planeCut, if_neg (not_lt.mpr (mul_nonneg (rpow_nonneg hz.1.1.le _) hz.2.1.le))]
    have h₂ (i) : max (0-(a i)^(1+p)*b i) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr (mul_nonneg (rpow_nonneg (ha i).le _) (hb i).le))
    simp_rw [h₂]
    simp [h₁,lo,pencilSum,betaKernel]
  rw [lower_marginal hr hn hu hζ hx (atom_rays ha hb) hm, atom_lower hr hn hu ha hb]
  ring

end
end RefinedBMVShift
end AssembledLowerMarginal

-- PlaneUpper.lean
section AssembledPlaneUpper

/-! Transfer the positive part of the planar second derivative directly
to a measure on thresholds. This part carries equality at the cutoff. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter Real
noncomputable section

variable {ζ : Measure (ℝ × ℝ)} [IsFiniteMeasure ζ] {p : ℝ}

theorem factor_power (p : ℝ) {a : ℝ} (ha : 0 < a) : factor p a = a^(1+p) := by
  rw [factor, Real.rpow_def_of_pos ha, mul_comm]

def weightedSheet (p : ℝ) (ζ : Measure (ℝ × ℝ)) :=
  ζ.withDensity (fun z => ENNReal.ofReal (factor p z.1))

def sheet (p : ℝ) (ζ : Measure (ℝ × ℝ)) :=
  (weightedSheet p ζ).map (threshold p)

private theorem weight_meas (p : ℝ) : Measurable (fun z : ℝ × ℝ => factor p z.1) := by
  unfold factor
  fun_prop

theorem weight_int (hp : -1 < p) (hz : InBox ζ) :
    Integrable (fun z => factor p z.1) ζ := by
  obtain ⟨R,_,hb⟩ := hz
  refine (integrable_const (R^(1+p))).mono' (weight_meas p).aestronglyMeasurable ?_
  filter_upwards [hb] with z h
  rw [Real.norm_of_nonneg (show 0 ≤ factor p z.1 from (exp_pos _).le), factor_power _ h.1.1]
  exact rpow_le_rpow h.1.1.le h.1.2 (by linarith)

theorem sheet_finite (hp : -1 < p) (hz : InBox ζ) : IsFiniteMeasure (sheet p ζ) := by
  have hi : IsFiniteMeasure (weightedSheet p ζ) := by
    constructor
    rw [weightedSheet, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt (weight_int hp hz).2
  unfold sheet
  infer_instance

omit [IsFiniteMeasure ζ] in
theorem sheet_box (hp : -1 < p) {R : ℝ}
    (hb : ∀ᵐ z ∂ζ, z.1 ∈ Ioc (0:ℝ) R ∧ z.2 ∈ Ioc (0:ℝ) R)
    {M : ℝ} (hm : R^(1+p)*R ≤ M) : ∀ᵐ t ∂sheet p ζ, t ∈ Icc (0:ℝ) M := by
  apply (ae_map_iff (threshold_measurable p).aemeasurable measurableSet_Icc).mpr
  apply Eventually.filter_mono (withDensity_absolutelyContinuous ζ _).ae_le
  filter_upwards [hb] with z h
  unfold threshold
  rw [factor_power p h.1.1]
  exact ⟨mul_nonneg (rpow_nonneg h.1.1.le _) h.2.1.le,
    (mul_le_mul (rpow_le_rpow h.1.1.le h.1.2 (by linarith : 0 ≤ 1+p))
      h.2.2 h.2.1.le (rpow_nonneg (h.1.1.le.trans h.1.2) _)).trans hm⟩

theorem sheet_apply (p : ℝ) (ζ : Measure (ℝ × ℝ)) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ t, f t ∂sheet p ζ) = ∫ z, factor p z.1 * f (threshold p z) ∂ζ := by
  rw [sheet, integral_map (threshold_measurable p).aemeasurable hf.aestronglyMeasurable,
    weightedSheet, integral_withDensity_eq_integral_toReal_smul
      (weight_meas p).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (show 0 ≤ factor p z.1 from (exp_pos _).le), smul_eq_mul]

theorem sheet_split (hp : -1 < p) (hz : InBox ζ) (u : ℝ) :
    tail (sheet p ζ) u + (∫ z, planeCut (1+p) u z ∂ζ) = ∫ z, factor p z.1 ∂ζ := by
  have hw := weight_int hp hz
  let F := fun z : ℝ × ℝ => factor p z.1 * (Ici u).indicator (1 : ℝ → ℝ) (threshold p z)
  have he : tail (sheet p ζ) u = ∫ z, F z ∂ζ := by
    rw [tail, ← integral_indicator_one measurableSet_Ici]
    exact sheet_apply p ζ _ (measurable_one.indicator measurableSet_Ici)
  have hi : Integrable F ζ := by
    apply hw.mul_bdd (c := 1)
    · exact ((measurable_one.indicator measurableSet_Ici).comp
        (threshold_measurable p)).aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      simp [indicator]
      split <;> norm_num
  have hG : (∫ z, planeCut (1+p) u z ∂ζ) = ∫ z, factor p z.1 - F z ∂ζ := by
    obtain ⟨_,_,hb⟩ := hz
    apply integral_congr_ae
    filter_upwards [hb] with z hz
    simp only [planeCut, F, indicator, threshold, factor_power p hz.1.1, mem_Ici, Pi.one_apply]
    split_ifs <;> grind
  rw [he, hG, integral_sub hw hi]
  ring

end
end RefinedBMVShift
end AssembledPlaneUpper

-- UpperLayer.lean
section AssembledUpperLayer

/-! Integrate the atoms and the planar measure separately. This avoids
a global extension of the pinching functional to hinges. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter Real
noncomputable section
variable {d : ℕ} {p : ℝ} {ζ : Measure (ℝ × ℝ)} [IsFiniteMeasure ζ]

theorem layer_add (m : ℕ) {M : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 M) (hg : IntervalIntegrable g volume 0 M) :
    layer m M (fun u => f u + g u) = layer m M f + layer m M g := by
  unfold layer
  split
  · rfl
  have hc : ContinuousOn (fun u : ℝ => u^(m-3)) (uIcc 0 M) :=
    (continuous_id.pow _).continuousOn
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add (hf.continuousOn_mul hc) (hg.continuousOn_mul hc), mul_add]

private theorem upper_pair (x : ℝ) (hx : 0 < x) (m : ℕ) (hm : 2 ≤ m) (M : ℝ) (hb : x ≤ M) :
    layer m M (fun u => (max (x-u) 0)^2) = x^m := by
  have he : (fun u => (max (x-u) 0)^2) = clippedPair x x := by
    ext u
    unfold clippedPair
    rcases le_total x u with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  have ht := pair_integral m hm M (log x) (log x) (by rwa [exp_log hx]) (by rwa [exp_log hx])
  rw [he]
  rw [exp_log hx, max_self, min_self, pairMoment,
    show ((m:ℝ)-1)*log x + log x = (m:ℝ)*log x by ring, exp_nat_mul, exp_log hx] at ht
  rw [ht]
  ring

theorem atom_layer (n m : ℕ) (hm : 2 ≤ m) {a b M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : threshold (offset n m) (a,b) ≤ M) :
    layer m M (fun u => upperTest (offset n m) u (a,b)) = a^n*b^m := by
  let p := offset n m
  let t := threshold p (a,b)
  have hf : 0 < factor p a := exp_pos _
  have hx : 0 < t := mul_pos hf hb
  change layer m M (fun u => (max (t-u) 0)^2/factor p a) = _
  simp_rw [div_eq_inv_mul]
  rw [layer_const, upper_pair t hx m hm M ht]
  have hc : t ^ (m-2) = a^n*b^(m-2)/factor p a := change_weight n m hm (a,b) ha
  rw [show t^m = t^(m-2)*t^2 by rw [← pow_add, Nat.sub_add_cancel hm], hc,
    show t = factor p a*b from rfl, show b^m = b^(m-2)*b^2 by rw [← pow_add, Nat.sub_add_cancel hm]]
  field_simp

def upperTailSum (p : ℝ) (ζ : Measure (ℝ × ℝ)) (a b : Fin d → ℝ) (u : ℝ) :=
  (∑ i, upperTest p u (a i,b i)) + 2 * tail (sheet p ζ) u

theorem upper_cont (p a b : ℝ) : Continuous (fun u => upperTest p u (a,b)) := by
  unfold upperTest
  fun_prop

theorem upper_int (hp : -1 < p) (hz : InBox ζ) (a b : Fin d → ℝ) (M : ℝ) :
    IntervalIntegrable (upperTailSum p ζ a b) volume 0 M := by
  have := sheet_finite hp hz
  have hc : Continuous (fun u => ∑ i, upperTest p u (a i,b i)) :=
    continuous_finsetSum _ (fun i _ => upper_cont p (a i) (b i))
  exact (hc.intervalIntegrable _ _).add ((tail_int (sheet p ζ) M).const_mul 2)

theorem upper_layer (n m : ℕ) (hm : 2 ≤ m) (hp : -1 < offset n m)
    (hz : InBox ζ) {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ᵐ t ∂sheet (offset n m) ζ, t ∈ Icc 0 M)
    {a b : Fin d → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ht : ∀ i, threshold (offset n m) (a i,b i) ≤ M) :
    layer m M (upperTailSum (offset n m) ζ a b) =
      (∑ i, (a i)^n*(b i)^m) + (m:ℝ)*(m-1:ℝ)*(∫ z, z.1^n*z.2^(m-2) ∂ζ) := by
  let p := offset n m
  have := sheet_finite hp hz
  have hc : Continuous (fun u => ∑ i, upperTest p u (a i,b i)) :=
    continuous_finsetSum _ (fun i _ => upper_cont p (a i) (b i))
  have he : (∫ t, t^(m-2) ∂sheet p ζ) = ∫ z, z.1^n*z.2^(m-2) ∂ζ := by
    rw [sheet_apply p ζ _ (continuous_pow _).measurable]
    obtain ⟨_,_,h⟩ := hz
    apply integral_congr_ae
    filter_upwards [h] with z h
    dsimp only [p]
    rw [change_weight n m hm z h.1.1, mul_div_cancel₀ _ (show factor (offset n m) z.1 ≠ 0 from (exp_pos _).ne')]
  change layer m M (upperTailSum p ζ a b) = _
  unfold upperTailSum
  rw [layer_add m (hc.intervalIntegrable 0 M) ((tail_int (sheet p ζ) M).const_mul 2),
    layer_const, layer_tail _ M hM hs m hm, weightedMoment, he,
    layer_sum m M (fun i u => upperTest p u (a i,b i)) (fun i => upper_cont _ _ _)]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => atom_layer n m hm (ha i) (hb i) (ht i)
  · ring

end
end RefinedBMVShift
end AssembledUpperLayer

-- PinchingLaw.lean
section AssembledPinchingLaw

/-! The remaining external input in terms of power projections and
line marginals. No fractional exponent, hinge transform, order bound,
word inequality or unknown kernel enters the structure. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Set Real
noncomputable section
variable {d : ℕ}

structure PinchingLaw (x : Fin d → ℝ) (B : CMatrix d) (e : ℝ → Fin d → ℝ) where
  a : Fin d → ℝ
  b : Fin d → ℝ
  l : ℝ
  R : ℝ
  left : 0 < l
  right : 0 < R
  spec : ∀ i, exp (x i) ∈ Icc l R
  atoms : ∀ i, a i ∈ Icc l R ∧ b i ∈ Icc l R
  ζ : Measure (ℝ × ℝ)
  finite : IsFiniteMeasure ζ
  support : ∀ᵐ z ∂ζ, z.1 ∈ Icc l R ∧ z.2 ∈ Icc l R
  W : Functional
  lines : powerLines W (firstMatrix x) B
  degree : ∀ (k : ℕ) (f : ℝ → ℝ), ContinuousOn f (Icc l R) →
    atDegree W k f = (∑ i, f (a i) * b i^k) +
      (k:ℝ)*(k-1:ℝ)*(∫ z, f z.1*z.2^(k-2) ∂ζ)
  marginal : ∀ s : ℝ, 0 < s → LineMarginal ζ s (e s) (atomPencil a b s)

namespace PinchingLaw
variable {x : Fin d → ℝ} {B : CMatrix d} {e : ℝ → Fin d → ℝ}

theorem a_pos (D : PinchingLaw x B e) (i) : 0 < D.a i :=
  D.left.trans_le (D.atoms i).1.1

theorem b_pos (D : PinchingLaw x B e) (i) : 0 < D.b i :=
  D.left.trans_le (D.atoms i).2.1

theorem box (D : PinchingLaw x B e) :
    ∀ᵐ z ∂D.ζ, z.1 ∈ Ioc (0:ℝ) D.R ∧ z.2 ∈ Ioc (0:ℝ) D.R :=
  D.support.mono fun _ h => ⟨⟨D.left.trans_le h.1.1,h.1.2⟩,D.left.trans_le h.2.1,h.2.2⟩

theorem inside (D : PinchingLaw x B e) : InBox D.ζ := ⟨D.R,D.right,D.box⟩

theorem positive (D : PinchingLaw x B e) : PositiveProjection D.W x B := by
  refine ⟨D.lines,D.l,D.R,D.left,D.spec,?_,?_⟩
  · intro f hf hn
    rw [D.degree 0 f hf]
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one]
    exact Finset.sum_nonneg fun i _ => hn _ (D.atoms i).1
  · intro f hf hn
    rw [D.degree 2 f hf]
    apply add_nonneg
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (hn _ (D.atoms i).1) (sq_nonneg _)
    · apply mul_nonneg (by norm_num)
      exact integral_nonneg_of_ae (D.support.mono fun z h =>
        mul_nonneg (hn _ h.1) (pow_nonneg (D.left.trans_le h.2.1).le _))

def up (D : PinchingLaw x B e) (p : ℝ) := upperTailSum p D.ζ D.a D.b

theorem up_nonneg (D : PinchingLaw x B e) (p u : ℝ) : 0 ≤ D.up p u := by
  apply add_nonneg
  · exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (exp_pos _).le
  · exact mul_nonneg (by norm_num) measureReal_nonneg

theorem square (D : PinchingLaw x B e) (p u : ℝ) :
    D.W (squareTest p u) = (∑ i, squareTest p u (D.a i,D.b i)) +
      2 * ∫ z, factor p z.1 ∂D.ζ := by
  have h₁ : ContinuousOn (factor p) (Icc D.l D.R) := by
    unfold factor
    have hlog : ContinuousOn Real.log (Icc D.l D.R) :=
      continuousOn_id.log (fun t ht => (D.left.trans_le ht.1).ne')
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hlog)
  have h₂ : ContinuousOn (fun a => 1/factor p a) (Icc D.l D.R) :=
    continuousOn_const.div h₁ (fun a _ => (exp_pos _).ne')
  have hh : squareTest p u = (fun z => factor p z.1 * z.2^2) -
      (2*u) • (fun z : ℝ × ℝ => 1*z.2^1) +
      (u^2) • (fun z : ℝ × ℝ => (1/factor p z.1)*z.2^0) := by
    funext z
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, squareTest,
      threshold, pow_zero, pow_one]
    have hf : 0 < factor p z.1 := exp_pos _
    field_simp
    ring
  rw [hh, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change atDegree D.W 2 (factor p) - 2*u*atDegree D.W 1 (fun _ => 1) +
    u^2*atDegree D.W 0 (fun a => 1/factor p a) = _
  rw [D.degree _ _ h₁, D.degree 1 _ continuousOn_const, D.degree _ _ h₂]
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.sub_self, pow_zero,
    mul_one, sub_self, mul_zero, zero_mul, add_zero, Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem split (D : PinchingLaw x B e) {p u : ℝ} (hp : -1 < p) (hu : 0 ≤ u)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hn : BinLaw (1+p) ν) (he : Rays e) :
    D.up p u + lo (betaKernel ν (1+p)) e u = D.W (squareTest p u) := by
  have := D.finite
  rw [← pinching_lower hp hn hu D.inside D.a_pos D.b_pos he D.marginal, D.square]
  have h₁ : (∑ i, upperTest p u (D.a i,D.b i)) + (∑ i, lowerTest p u (D.a i,D.b i)) =
      ∑ i, squareTest p u (D.a i,D.b i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => congrFun (test_split p u) (D.a i,D.b i)
  unfold up upperTailSum
  rw [← h₁, ← sheet_split hp D.inside u]
  ring

theorem word_layer (D : PinchingLaw x B e) {n m : ℕ} (hm : 2 ≤ m) (hp : -1 < offset n m)
    {M : ℝ} (hM : 0 ≤ M) (hb : D.R^(1+offset n m)*D.R ≤ M) :
    layer m M (D.up (offset n m)) = D.W (mon n m) := by
  have := D.finite
  have hat (i) : threshold (offset n m) (D.a i,D.b i) ≤ M := by
    unfold threshold
    rw [factor_power _ (D.a_pos i)]
    exact (mul_le_mul (rpow_le_rpow (D.a_pos i).le (D.atoms i).1.2
      (by linarith : 0 ≤ 1+offset n m)) (D.atoms i).2.2 (D.b_pos i).le
      (rpow_nonneg D.right.le _)).trans hb
  exact (upper_layer n m hm hp D.inside hM (sheet_box hp D.box hb) D.a_pos D.b_pos hat).trans
    (D.degree m (fun x => x^n) (continuous_pow _).continuousOn).symm

end PinchingLaw
end
end RefinedBMVShift
end AssembledPinchingLaw

-- PinchingReduction.lean
section AssembledPinchingReduction

/-! Reduction to a positive planar pinching representation. The use of
the representation at the clipped input is separate from its use at
the original input. No ordering of their two measures is required. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Real
noncomputable section

variable {d : ℕ} {U : Rotation d} {p : ℝ} {x V : Fin d → ℝ}
  {ν : Measure ℝ} [IsFiniteMeasure ν]

abbrev Pinched (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ) :=
  PinchingLaw x (secondMatrix U p x V) (orderedPencil U p x V)

/-- The outstanding pinching theorem, specialized only in its matrix arguments. -/
def PinchingExistence (d : ℕ) : Prop :=
  ∀ (U : Rotation d) (p : ℝ) (x V : Fin d → ℝ), (∀ i, 0 < V i) → Nonempty (Pinched U p x V)

theorem pinched_split (D : Pinched U p x V) (hp : -1 < p) (hn : BinLaw (1+p) ν)
    (hv : ∀ i, 0 < V i) {u : ℝ} (hu : 0 ≤ u) :
    D.up p u + lo (betaKernel ν (1+p)) (orderedPencil U p x V) u =
      entryForm (U : CMatrix d) (L p x) (fun i => V i-u) := by
  have he : Rays (orderedPencil U p x V) :=
    ⟨fun i => (slope_order U p x V i).measurable, pencil_floor U p x V hv⟩
  exact (D.split hp hu hn he).trans (quadratic_test U p hp x V D.W (projected_quadratic D.positive) u)

theorem pinched_clip (h : PinchingExistence d) (U : Rotation d) (x y : Fin d → ℝ)
    (hp : -1 < p) (hn : BinLaw (1+p) ν) {u : ℝ} (hu : 0 ≤ u) :
    lo (betaKernel ν (1+p)) (orderedPencil U p x (fun i => exp (y i))) u ≤
      entryForm (U : CMatrix d) (L p x) (negativePart y u) := by
  rcases hu.eq_or_lt with hz|hu
  · subst u
    have hn : negativePart y 0 = fun _ => 0 := by
      funext i
      simp [negativePart, max_eq_right (neg_nonpos.mpr (exp_pos (y i)).le)]
    simp [hn, lo, pencilSum, betaKernel, entryForm, component]
  let W := fun i => min (exp (y i)) u
  have hw : ∀ i, 0 < W i := fun _ => lt_min (exp_pos _) hu
  obtain ⟨D⟩ := h U p x W hw
  have hi := pinched_split D hp hn hw hu.le
  have he : (fun i => W i-u) = fun i => -negativePart y u i := by
    ext i
    unfold W negativePart
    rcases le_total (exp (y i)) u with hl|hl
    · rw [min_eq_left hl, max_eq_left (sub_nonneg.mpr hl), neg_sub]
    · rw [min_eq_right hl, max_eq_right (sub_nonpos.mpr hl), neg_zero, sub_self]
  rw [he, entry_neg (U : CMatrix d) (L p x) (negativePart y u)] at hi
  exact ((betaLower U x hp hn).mono u hu.le W (fun i => exp (y i)) hw
    (fun _ => min_le_left _ _)).trans ((le_add_of_nonneg_left (D.up_nonneg p u)).trans_eq hi)

theorem integrated_of_pinching (h : PinchingExistence d) : IntegratedBound d := by
  intro n m hn _ hm H K _ _ F
  let p := offset n m
  have hp : -1 < p := by
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hd : 0 < (m:ℝ)-1 := by linarith
    have hh : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold p offset
    linarith [div_pos hh hd]
  obtain ⟨ν,hν,hb,_⟩ := bin_law_exists (show 0 < 1+p by linarith)
  let V := fun i => exp (F.y i)
  have hv : ∀ i, 0 < V i := fun _ => exp_pos _
  obtain ⟨D⟩ := h F.U p F.x V hv
  have := D.finite
  let M := D.R^(1+p)*D.R + ∑ i, V i
  have hM : D.R^(1+p)*D.R ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hv i).le)
  have hR := mul_nonneg (rpow_nonneg D.right.le (1+p)) D.right.le
  have hm₀ := hR.trans hM
  have hm₁ (i) : V i ≤ M :=
    (Finset.single_le_sum (f := V) (fun i _ => (hv i).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left hR)
  let G := lo (betaKernel ν (1+p)) (orderedPencil F.U p F.x V)
  let Q := fun u => entryForm (F.U : CMatrix d) (L p F.x) (negativePart F.y u)
  let data : TailData (F.U : CMatrix d) (L p F.x) F.y M :=
    { upper := D.up p, lower := G, up₀ := fun u => Q u-G u, lo₀ := G
      intUpper := upper_int hp D.inside D.a D.b M
      total := fun u hu _ => pinched_split D hp hb hv hu
      clipped := fun _ _ _ => sub_add_cancel _ _
      pos := fun u hu _ => sub_nonneg.mpr (pinched_clip h F.U F.x F.y hp hb hu)
      mono := fun _ _ _ => le_rfl }
  exact (integrate_clip data m hm hm₀ hm₁).trans_eq
    ((D.word_layer hm hp hm₀ hM).trans (word_formula _ _ _ (frame_projection F D.positive) n m))

theorem general_of_pinching (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h : PinchingExistence d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_integrated d n m hd hn hm H K hH hK (integrated_of_pinching h)

end
end RefinedBMVShift
end AssembledPinchingReduction

-- JetExtension.lean
section AssembledJetExtension

/-! Algebraic extensions of differentiation and integration. Only their
values on twice differentiable functions and integrable tests are used. -/
namespace RefinedBMVShift
open MeasureTheory
noncomputable section

private def diffAtSpace (b : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | DifferentiableAt ℝ f b}
  zero_mem' := differentiableAt_const _
  add_mem' := fun {_ _} hf hg => DifferentiableAt.add hf hg
  smul_mem' := fun c _ hf => DifferentiableAt.const_smul hf c

private def derivOn (b : ℝ) : diffAtSpace b →ₗ[ℝ] ℝ where
  toFun f := deriv f.val b
  map_add' f g := deriv_add f.property g.property
  map_smul' c f := by
    change deriv (fun x => c * f.val x) b = c * deriv f.val b
    exact deriv_const_mul c f.property

private def derivExt (b : ℝ) := (derivOn b).exists_extend.choose

private theorem derivExt_apply {f : ℝ → ℝ} {b v : ℝ} (h : HasDerivAt f v b) :
    derivExt b f = v := by
  let g : diffAtSpace b := ⟨f,h.differentiableAt⟩
  have hh := LinearMap.congr_fun (derivOn b).exists_extend.choose_spec g
  exact hh.trans h.deriv

private def partialB : Tests →ₗ[ℝ] Tests where
  toFun f z := derivExt z.2 (fun b => f (z.1,b))
  map_add' f g := by
    ext z
    exact map_add (derivExt z.2) (fun b => f (z.1,b)) (fun b => g (z.1,b))
  map_smul' c f := by
    ext z
    exact map_smul (derivExt z.2) c (fun b => f (z.1,b))

def secondB := partialB.comp partialB

theorem secondB_deriv {f : Tests} {g : Tests}
    (h : ∀ a b, HasDerivAt (fun t => f (a,t)) (g (a,b)) b)
    {z : ℝ × ℝ} {v : ℝ} (h' : HasDerivAt (fun t => g (z.1,t)) v z.2) :
    secondB f z = v := by
  have he : partialB f = g := by
    ext z
    exact derivExt_apply (h z.1 z.2)
  rw [secondB, LinearMap.comp_apply, he]
  exact derivExt_apply h'

private def integrableSpace (ζ : Measure (ℝ × ℝ)) : Submodule ℝ Tests where
  carrier := {g | Integrable g ζ}
  zero_mem' := integrable_zero _ _ _
  add_mem' := fun {_ _} hf hg => Integrable.add hf hg
  smul_mem' := fun c _ hf => Integrable.smul c hf

private def integralOn (ζ : Measure (ℝ × ℝ)) : integrableSpace ζ →ₗ[ℝ] ℝ where
  toFun g := ∫ z, g.val z ∂ζ
  map_add' f g := integral_add f.property g.property
  map_smul' c _ := integral_const_mul c _

private def integralExt (ζ : Measure (ℝ × ℝ)) := (integralOn ζ).exists_extend.choose

variable {d : ℕ}

def planarW (a b : Fin d → ℝ) (ζ : Measure (ℝ × ℝ)) : Functional :=
  (∑ i, LinearMap.proj (R := ℝ) (φ := fun _ : ℝ × ℝ => ℝ) (a i,b i)) +
    (integralExt ζ).comp secondB

theorem planarW_apply (a b : Fin d → ℝ) (ζ : Measure (ℝ × ℝ)) (f g : Tests)
    (he : ∀ z, secondB f z = g z) (hi : Integrable g ζ) :
    planarW a b ζ f = (∑ i, f (a i,b i)) + ∫ z, g z ∂ζ := by
  rw [planarW, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, funext he]
  exact congrArg ((∑ i, f (a i,b i)) + ·)
    (LinearMap.congr_fun (integralOn ζ).exists_extend.choose_spec (⟨g,hi⟩ : integrableSpace ζ))

end
end RefinedBMVShift
end AssembledJetExtension

-- ProjectionPowers.lean
section AssembledProjectionPowers

/-! Use only ordinary powers of the pencil. Construct the functional
and its extensions to continuous coefficients from its planar formula. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Real Set MeasureTheory
noncomputable section
variable {d : ℕ} {x : Fin d → ℝ} {B : CMatrix d}

structure PowerSheet (x : Fin d → ℝ) (B : CMatrix d) where
  a : Fin d → ℝ
  b : Fin d → ℝ
  l : ℝ
  R : ℝ
  left : 0 < l
  right : 0 < R
  spec : ∀ i, exp (x i) ∈ Icc l R
  atoms : ∀ i, a i ∈ Icc l R ∧ b i ∈ Icc l R
  ζ : Measure (ℝ × ℝ)
  finite : IsFiniteMeasure ζ
  support : ∀ᵐ z ∂ζ, z.1 ∈ Icc l R ∧ z.2 ∈ Icc l R
  powers : ∀ (s t : ℝ) (n : ℕ), ((s • firstMatrix x + t • B)^n).trace.re =
    (∑ i, (s*a i+t*b i)^n) + (t^2*(n:ℝ)*(n-1:ℝ)) *
      (∫ z, (s*z.1+t*z.2)^(n-2) ∂ζ)

private theorem affine_jet (f : ℝ → ℝ) (s t : ℝ) (n : ℕ) (z : ℝ × ℝ) :
    secondB (fun v => f v.1 * (s*v.1+t*v.2)^n) z =
      t^2*(n:ℝ)*(n-1:ℝ) * (f z.1 * (s*z.1+t*z.2)^(n-2)) := by
  have hd (a b : ℝ) : HasDerivAt (fun w => s*a+t*w) t b := by
    simpa using ((hasDerivAt_id' b).const_mul t).const_add (s*a)
  apply secondB_deriv (g := fun v => (f v.1*n*t) * (s*v.1+t*v.2)^(n-1))
  · intro a b
    apply (((hd a b).fun_pow n).const_mul (f a)).congr_deriv
    ring
  · apply (((hd z.1 z.2).fun_pow (n-1)).const_mul (f z.1*n*t)).congr_deriv
    rw [show n-1-1=n-2 by omega]
    cases n <;> push_cast <;> ring

namespace PowerSheet
variable (D : PowerSheet x B)

theorem compact_int {g : Tests} (hg : ContinuousOn g (Icc D.l D.R ×ˢ Icc D.l D.R)) :
    Integrable g D.ζ := by
  have := D.finite
  have hi := hg.integrableOn_compact (μ := D.ζ) (isCompact_Icc.prod isCompact_Icc)
  have hs : ∀ᵐ z ∂D.ζ, z ∈ Icc D.l D.R ×ˢ Icc D.l D.R := D.support
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hi

theorem jets (f : ℝ → ℝ) (hf : ContinuousOn f (Icc D.l D.R)) (s t : ℝ) (n : ℕ) :
    planarW D.a D.b D.ζ (fun z => f z.1 * (s*z.1+t*z.2)^n) =
      (∑ i, f (D.a i) * (s*D.a i+t*D.b i)^n) + (t^2*(n:ℝ)*(n-1:ℝ)) *
        (∫ z, f z.1 * (s*z.1+t*z.2)^(n-2) ∂D.ζ) := by
  have h : ContinuousOn (fun z : ℝ × ℝ => f z.1) (Icc D.l D.R ×ˢ Icc D.l D.R) :=
    hf.comp continuous_fst.continuousOn fun _ hz => hz.1
  rw [planarW_apply _ _ _ _ _ (affine_jet f s t n) (D.compact_int
    (continuousOn_const.mul (h.mul (by fun_prop)))), integral_const_mul]

theorem lines : powerLines (planarW D.a D.b D.ζ) (firstMatrix x) B := by
  intro s t n
  rw [D.powers s t n]
  simpa only [one_mul] using D.jets (fun _ => 1) continuousOn_const s t n

theorem degree (k : ℕ) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc D.l D.R)) :
    atDegree (planarW D.a D.b D.ζ) k f = (∑ i, f (D.a i)*D.b i^k) +
      (k:ℝ)*(k-1:ℝ)*(∫ z, f z.1*z.2^(k-2) ∂D.ζ) := by
  simpa only [zero_mul, one_mul, zero_add, one_pow, atDegree] using D.jets f hf 0 1 k

def toPinching {e : ℝ → Fin d → ℝ}
    (hm : ∀ s : ℝ, 0 < s → LineMarginal D.ζ s (e s) (atomPencil D.a D.b s)) :
    PinchingLaw x B e where
  a := D.a
  b := D.b
  l := D.l
  R := D.R
  left := D.left
  right := D.right
  spec := D.spec
  atoms := D.atoms
  ζ := D.ζ
  finite := D.finite
  support := D.support
  W := planarW D.a D.b D.ζ
  lines := D.lines
  degree := D.degree
  marginal := hm

end PowerSheet
end
end RefinedBMVShift
end AssembledProjectionPowers

-- TriangleMeasure.lean
section AssembledTriangleMeasure

/-! The reference measure for a list v has density ∑ (vᵢ-w)₊
on [0,M]. Its moments are trace powers divided by two consecutive
integers. Comparing positive measures avoids signed moment problems. -/
namespace RefinedBMVShift
open Real MeasureTheory Set Filter
noncomputable section

variable {d : ℕ}

def tents (v : Fin d → ℝ) (w : ℝ) := ∑ i, max (v i-w) 0
def triangles (M : ℝ) (v : Fin d → ℝ) :=
  (volume.restrict (Icc (0:ℝ) M)).withDensity (fun w => ENNReal.ofReal (tents v w))

theorem tents_pos (v : Fin d → ℝ) (w : ℝ) : 0 ≤ tents v w :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)

theorem tents_cont (v : Fin d → ℝ) : Continuous (tents v) := by
  unfold tents
  fun_prop

instance triangles_finite (M : ℝ) (v : Fin d → ℝ) : IsFiniteMeasure (triangles M v) := by
  constructor
  rw [triangles, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt
    ((tents_cont v).continuousOn.integrableOn_Icc (a := 0) (b := M)).2

theorem triangles_box (M : ℝ) (v : Fin d → ℝ) : ∀ᵐ w ∂triangles M v, w ∈ Icc (0:ℝ) M :=
  (ae_restrict_mem measurableSet_Icc).filter_mono
    (withDensity_absolutelyContinuous (volume.restrict (Icc (0:ℝ) M)) _).ae_le

theorem triangles_apply (M : ℝ) (v : Fin d → ℝ) (g : ℝ → ℝ) :
    (∫ w, g w ∂triangles M v) = ∫ w in Icc (0:ℝ) M, g w * tents v w := by
  rw [triangles, integral_withDensity_eq_integral_toReal_smul
    (tents_cont v).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  dsimp only
  rw [ENNReal.toReal_ofReal (tents_pos _ _), smul_eq_mul, mul_comm]

theorem tents_integrable (M : ℝ) (v : Fin d → ℝ) {g : ℝ → ℝ} (hg : Integrable g) :
    IntegrableOn (fun w => g w * tents v w) (Icc (0:ℝ) M) := by
  refine hg.integrableOn.mul_bdd (tents_cont v).aestronglyMeasurable
    (c := tents v 0) (ae_restrict_of_forall_mem measurableSet_Icc fun w hw => ?_)
  rw [Real.norm_of_nonneg (tents_pos _ _)]
  exact Finset.sum_le_sum fun i _ => max_le_max (sub_le_sub_left hw.1 _) le_rfl

theorem triangles_integrable (M : ℝ) (v : Fin d → ℝ) {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable g (triangles M v) := by
  rw [triangles, integrable_withDensity_iff_integrable_smul'
    (tents_cont v).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (tents_integrable M v hg).congr (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (tents_pos _ _), smul_eq_mul, mul_comm]

private theorem one_triangle {M v : ℝ} (hv : v ∈ Icc (0:ℝ) M) (k : ℕ) :
    ((k:ℝ)+2)*(k+1:ℝ)*(∫ w in Icc (0:ℝ) M, w^k * max (v-w) 0) = v^(k+2) := by
  have he : (fun w : ℝ => w^k * max (v-w) 0) =
      (Iic v).indicator (fun w => v*w^k-w^(k+1)) := by
    ext w
    by_cases h : w ≤ v
    · rw [indicator_of_mem (mem_Iic.mpr h), max_eq_left (sub_nonneg.mpr h), pow_succ]
      ring
    · rw [indicator_of_notMem (show w ∉ Iic v from h), max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), mul_zero]
  rw [integral_Icc_eq_integral_Ioc, he, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioc_of_le hv.2,
    ← intervalIntegral.integral_of_le hv.1,
    intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => v*x^k) by fun_prop).intervalIntegrable _ _)
      ((continuous_pow _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, zero_pow (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _)]
  push_cast
  rw [show v^(k+2) = v^(k+1)*v from pow_succ _ _]
  field_simp
  ring

theorem triangle_moment {M : ℝ} {v : Fin d → ℝ} (hv : ∀ i, v i ∈ Icc (0:ℝ) M) (k : ℕ) :
    ((k:ℝ)+2)*(k+1:ℝ)*(∫ w, w^k ∂triangles M v) = ∑ i, v i^(k+2) := by
  rw [triangles_apply]
  simp only [tents, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ =>
    (show Continuous (fun w : ℝ => w^k * max (v i-w) 0) by fun_prop).continuousOn.integrableOn_Icc),
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => one_triangle (hv i) k)

end
end RefinedBMVShift
end AssembledTriangleMeasure

-- MarginalMoments.lean
section AssembledMarginalMoments

/-! The line-marginal identity follows from ordinary moments. Add the
pinched triangles to the projected measure and recover the unpinched
triangles by compact moment uniqueness. -/
namespace RefinedBMVShift
open MeasureTheory Set Filter
noncomputable section
variable {d : ℕ} {x y : Fin d → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {M : ℝ}

private theorem int_on_box (hμ : ∀ᵐ w ∂μ, w ∈ Icc 0 M)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 M)) : Integrable f μ := by
  have hh := hf.integrableOn_Icc (μ := μ)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hh

private theorem positive_on_box (hμ : ∀ᵐ w ∂μ, w ∈ Icc 0 M) :
    IntervalPositive (Icc 0 M) (fun f => ∫ w, f w ∂μ) :=
  ⟨fun _ _ f g => integral_add (int_on_box hμ f) (int_on_box hμ g),
    fun c f _ => integral_const_mul c f,
    fun _ _ f g h => integral_mono_ae (int_on_box hμ f) (int_on_box hμ g) (hμ.mono h)⟩

theorem triangle_balance (hx : ∀ i, x i ∈ Icc (0:ℝ) M) (hy : ∀ i, y i ∈ Icc (0:ℝ) M)
    (hμ : ∀ᵐ w ∂μ, w ∈ Icc 0 M)
    (hm : ∀ k : ℕ, (∑ i, x i^(k+2)) =
      (∑ i, y i^(k+2)) + ((k:ℝ)+2)*(k+1:ℝ)*(∫ w, w^k ∂μ)) :
    μ + triangles M y = triangles M x := by
  have hs : ∀ᵐ w ∂μ + triangles M y, w ∈ Icc 0 M :=
    ae_add_measure_iff.mpr ⟨hμ,triangles_box _ _⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  refine moment_unique (positive_on_box hs) (positive_on_box (triangles_box M x))
    ?_ f f.continuous.continuousOn
  intro k
  rw [integral_add_measure (int_on_box hμ (continuous_pow _).continuousOn)
    (int_on_box (triangles_box _ _) (continuous_pow _).continuousOn)]
  apply mul_left_cancel₀ (show ((k:ℝ)+2)*(k+1:ℝ) ≠ 0 by positivity)
  rw [mul_add, triangle_moment hy, triangle_moment hx, hm, add_comm]

private theorem density_as_tents (he : ∑ i, x i = ∑ i, y i) (w : ℝ) :
    lineDensity x y w = tents x w - tents y w := by
  have hh (a : ℝ) : max (w-a) 0 = max (a-w) 0 + (w-a) := by
    rcases le_total a w with h|h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), zero_add]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
  unfold lineDensity tents
  rw [Finset.sum_sub_distrib]
  have hx' (v : Fin d → ℝ) : (∑ i, max (w-v i) 0) = (∑ i, max (v i-w) 0) + ((∑ _i : Fin d, w) - ∑ i, v i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hh (v i)
  rw [hx' x, hx' y, he]
  ring

private theorem density_restrict (hx : ∀ i, x i ∈ Icc (0:ℝ) M)
    (hy : ∀ i, y i ∈ Icc (0:ℝ) M) (he : ∑ i, x i = ∑ i, y i) (g : ℝ → ℝ) :
    (∫ w, g w * lineDensity x y w) =
      ∫ w in Icc (0:ℝ) M, g w * (tents x w - tents y w) := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  dsimp only
  by_cases hw : w ∈ Icc (0:ℝ) M
  · rw [indicator_of_mem hw, density_as_tents he]
  rw [indicator_of_notMem hw]
  by_cases h : w < 0
  · have hx' (i) := max_eq_right (sub_nonpos.mpr (h.le.trans (hx i).1))
    have hy' (i) := max_eq_right (sub_nonpos.mpr (h.le.trans (hy i).1))
    simp [lineDensity,hx',hy']
  · have ht : M ≤ w := le_of_not_ge (fun ha => hw ⟨le_of_not_gt h,ha⟩)
    have hx' (i) := max_eq_right (sub_nonpos.mpr ((hx i).2.trans ht))
    have hy' (i) := max_eq_right (sub_nonpos.mpr ((hy i).2.trans ht))
    simp [density_as_tents he,tents,hx',hy']

theorem marginal_of_balance {ζ : Measure (ℝ × ℝ)} {s : ℝ}
    (hx : ∀ i, x i ∈ Icc (0:ℝ) M) (hy : ∀ i, y i ∈ Icc (0:ℝ) M)
    (he : ∑ i, x i = ∑ i, y i)
    (hb : ζ.map (fun z => s*z.1+z.2) + triangles M y = triangles M x) :
    LineMarginal ζ s x y := by
  intro g hg
  have hi := triangles_integrable M x hg
  rw [← hb] at hi
  have hj := hi.mono_measure (Measure.le_add_right le_rfl)
  have hv := congrArg (fun η : Measure ℝ => ∫ w, g w ∂η) hb
  rw [integral_add_measure hj (triangles_integrable M y hg),
    triangles_apply, triangles_apply, integral_map
      (show Measurable (fun z : ℝ × ℝ => s*z.1+z.2) by fun_prop).aemeasurable
      hj.aestronglyMeasurable] at hv
  rw [density_restrict hx hy he]
  simp_rw [mul_sub]
  rw [integral_sub (tents_integrable M x hg) (tents_integrable M y hg)]
  exact eq_sub_of_add_eq hv

end
end RefinedBMVShift
end AssembledMarginalMoments

-- PowerReduction.lean
section AssembledPowerReduction

/-! All-count reduction to the ordinary-power case of positive pinching.
No additional measure property or projection on nonsmooth tests is needed. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Real Set Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section

variable {d : ℕ}

theorem spectral_power {T : CMatrix d} (h : T.IsHermitian) (k : ℕ) :
    (T^k).trace.re = ∑ i, (h.eigenvalues i)^k := by
  let U := h.eigenvectorUnitary
  have he : T = Unitary.conjStarAlgAut ℂ (CMatrix d) U (diagR h.eigenvalues) :=
    h.spectral_theorem
  conv_lhs => rw [he, ← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    show star (U : CMatrix d) * (U : CMatrix d) = 1 from U.property.1, one_mul]
  simp [diagR, diagonal_pow, trace_diagonal, Complex.re_sum, ← Complex.ofReal_pow]

variable {U : Rotation d} {p : ℝ} {x V : Fin d → ℝ}

theorem power_marginal (D : PowerSheet x (secondMatrix U p x V)) (hv : ∀ i, 0 < V i)
    (s : ℝ) (hs : 0 < s) :
    LineMarginal D.ζ s (orderedPencil U p x V s) (atomPencil D.a D.b s) := by
  have := D.finite
  let X := orderedPencil U p x V s
  let Y := atomPencil D.a D.b s
  let P := fun z : ℝ × ℝ => s*z.1+z.2
  let μ := D.ζ.map P
  have hp : Measurable P := by unfold P; fun_prop
  have hx (i) : 0 < X i := by
    obtain ⟨a,b,ha,hb,h⟩ := pencil_floor U p x V hv i
    exact (show 0 < s*a+b by positivity).trans_le (h s hs)
  have hd (k : ℕ) : (∑ i, X i^k) =
      (∑ i, Y i^k) + (k:ℝ)*(k-1:ℝ)*(∫ w, w^(k-2) ∂μ) := by
    have ht := D.powers s 1 k
    simp only [one_smul, one_mul, one_pow] at ht
    rw [show (∑ i, X i^k) = ((localPencil U p x V s)^k).trace.re from
      (spectral_power (local_hermitian U p x V s) k).symm]
    unfold μ
    rw [integral_map hp.aemeasurable (continuous_pow _).aestronglyMeasurable]
    exact ht
  have he : ∑ i, X i = ∑ i, Y i := by simpa using hd 1
  let M := s*D.R+D.R + ∑ i, X i
  have hm : s*D.R+D.R ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hx i).le)
  have hx' (i) : X i ∈ Icc 0 M :=
    ⟨(hx i).le, (Finset.single_le_sum (f := X) (fun i _ => (hx i).le)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left
      (add_nonneg (mul_nonneg hs.le D.right.le) D.right.le))⟩
  have hb (a b : ℝ) (ha : a ∈ Icc D.l D.R) (hb : b ∈ Icc D.l D.R) :
      s*a+b ∈ Icc 0 M :=
    ⟨add_nonneg (mul_nonneg hs.le (D.left.le.trans ha.1)) (D.left.le.trans hb.1),
      (add_le_add (mul_le_mul_of_nonneg_left ha.2 hs.le) hb.2).trans hm⟩
  have hy (i) : Y i ∈ Icc 0 M := hb _ _ (D.atoms i).1 (D.atoms i).2
  have hμ : ∀ᵐ w ∂μ, w ∈ Icc 0 M :=
    (ae_map_iff hp.aemeasurable measurableSet_Icc).mpr (D.support.mono fun _ h => hb _ _ h.1 h.2)
  refine marginal_of_balance hx' hy he (triangle_balance hx' hy hμ ?_)
  intro k
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat,
    show (k:ℝ)+2-1=k+1 by ring] using hd (k+2)

/-- The only outstanding input is a compactly supported positive
measure with the power identities for a positive diagonal first
matrix and an arbitrary positive definite second matrix. -/
def PowerPinching (d : ℕ) : Prop :=
  ∀ (x : Fin d → ℝ) (B : CMatrix d), B.PosDef → Nonempty (PowerSheet x B)

theorem pinching_of_powers (h : PowerPinching d) : PinchingExistence d := by
  intro U p x V hv
  obtain ⟨D⟩ := h x _ (second_positive U p x V hv)
  exact ⟨D.toPinching (power_marginal D hv)⟩

theorem quantitative_of_powers (h : PowerPinching d)
    {n m : ℕ} (hn : 0 < n) (hl : n ≤ m) (hm : 2 ≤ m)
    {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (F : Frame H K (offset n m)) :
    testProduct H K n m + gap n m *
      energy (F.U : CMatrix d) (roots (offset n m) F.x) (halfPowers m F.y) ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  quantitative_of_integrated (integrated_of_pinching (pinching_of_powers h)) hn hl hm hH hK F

theorem general_of_powers (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h : PowerPinching d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_pinching d n m hd hn hm H K hH hK (pinching_of_powers h)

end
end RefinedBMVShift
end AssembledPowerReduction

-- PositiveMoments.lean
section AssembledPositiveMoments

/-! A compact moment problem with arbitrary real linear relations.
Positivity on finite sums gives well-definedness on the span, and
the constant test allows a positive extension by the Riesz theorem. -/
namespace RefinedBMVShift
open MeasureTheory
noncomputable section

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {ι : Type}

theorem positive_moments (φ : ι → C(X, ℝ)) (b : ι → ℝ)
    (one : ∃ c : ι →₀ ℝ, Finsupp.linearCombination ℝ φ c = 1)
    (positive : ∀ c : ι →₀ ℝ, 0 ≤ Finsupp.linearCombination ℝ φ c →
      0 ≤ Finsupp.linearCombination ℝ b c) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ i, (∫ x, φ i x ∂μ) = b i := by
  let A := Finsupp.linearCombination ℝ φ
  let B := Finsupp.linearCombination ℝ b
  have hmono (c d : ι →₀ ℝ) (h : A c ≤ A d) : B c ≤ B d := by
    apply sub_nonneg.mp
    rw [← map_sub]
    apply positive
    change 0 ≤ A (d-c)
    rw [map_sub]
    exact fun x => sub_nonneg.mpr (h x)
  have hs : Function.Surjective A.rangeRestrict := by
    rintro ⟨y,c,rfl⟩
    exact ⟨c,rfl⟩
  obtain ⟨S,hS⟩ := A.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  have hsec (v : A.range) : A (S v) = v.val :=
    congrArg Subtype.val (LinearMap.congr_fun hS v)
  let L : C(X,ℝ) →ₗ.[ℝ] ℝ := ⟨A.range,B.comp S⟩
  let cone : PointedCone ℝ C(X,ℝ) :=
    { carrier := {f | ∀ x : X, 0 ≤ f x}
      zero_mem' := fun _ => le_rfl
      smul_mem' := fun c _ hf x => mul_nonneg c.property (hf x)
      add_mem' := fun hf hg x => add_nonneg (hf x) (hg x) }
  have hp (v : L.domain) (hv : v.val ∈ cone) : 0 ≤ L v := by
    apply positive (S v)
    change 0 ≤ A (S v)
    rw [hsec]
    exact hv
  have hd (y : C(X,ℝ)) : ∃ v : L.domain, v.val+y ∈ cone := by
    obtain ⟨c,hc⟩ := one
    have h₁ : (1 : C(X,ℝ)) ∈ A.range := ⟨c,hc⟩
    refine ⟨⟨‖y‖ • (1 : C(X,ℝ)), A.range.smul_mem _ h₁⟩,
      ?_⟩
    intro x
    change (0:ℝ) ≤ ‖y‖ * 1 + y x
    have hx := y.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at hx
    linarith [neg_le_abs (y x)]
  obtain ⟨G,hG,hpos⟩ := riesz_extension cone L hp hd
  have hval (c : ι →₀ ℝ) : G (A c) = B c := by
    have h : A (S (A.rangeRestrict c)) = A c := hsec _
    exact (hG (A.rangeRestrict c)).trans
      (le_antisymm (hmono _ _ h.le) (hmono _ _ h.ge))
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun f => G f.toContinuousMap
      map_add' := fun f g => map_add G f.toContinuousMap g.toContinuousMap
      map_smul' := fun c f => map_smul G c f.toContinuousMap
      monotone' := by
        intro f g h
        change G f.toContinuousMap ≤ G g.toContinuousMap
        rw [← sub_nonneg, ← map_sub]
        exact hpos _ (fun x => sub_nonneg.mpr (h x)) }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun i => ?_⟩
  let f : CompactlySupportedContinuousMap X ℝ :=
    { toFun := φ i
      hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
  have he : G (φ i) = b i := by
    simpa only [A,B,Finsupp.linearCombination_single, one_smul] using hval (Finsupp.single i 1)
  exact (RealRMK.integral_rieszMeasure Λ f).trans he

end
end RefinedBMVShift
end AssembledPositiveMoments

-- FinitePinching.lean
section AssembledFinitePinching

/-! An equivalent formulation of the missing external result using only
finite sums and signs. A test is a finite linear combination of powers
of real linear forms. Its curvature is the second derivative in b. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open MeasureTheory Real Set
open scoped ComplexOrder
noncomputable section
variable {d : ℕ}

abbrev PowerIndex := ℝ × ℝ × ℕ
def curvature (z : ℝ × ℝ) (i : PowerIndex) : ℝ :=
  i.2.1^2 * (i.2.2:ℝ) * ((i.2.2:ℝ)-1) * (i.1*z.1+i.2.1*z.2)^(i.2.2-2)

def defect (x : Fin d → ℝ) (B : CMatrix d) (a b : Fin d → ℝ) (i : PowerIndex) :=
  ((i.1 • firstMatrix x + i.2.1 • B)^i.2.2).trace.re -
    ∑ j, (i.1*a j+i.2.1*b j)^i.2.2

def box (l R : ℝ) := Icc l R ×ˢ Icc l R

/-- Only finite real sums occur in this remaining sign test. -/
def FinitePinching (d : ℕ) : Prop :=
  ∀ (x : Fin d → ℝ) (B : CMatrix d), B.PosDef →
    ∃ (a b : Fin d → ℝ) (l R : ℝ), 0 < l ∧ 0 < R ∧
      (∀ i, exp (x i) ∈ Icc l R) ∧ (∀ i, (a i,b i) ∈ box l R) ∧
      ∀ c : PowerIndex →₀ ℝ,
        (∀ z ∈ box l R, 0 ≤ Finsupp.linearCombination ℝ (curvature z) c) →
          0 ≤ Finsupp.linearCombination ℝ (defect x B a b) c

private theorem curvature_cont (i : PowerIndex) :
    Continuous (fun z => curvature z i) := by unfold curvature; fun_prop

theorem powers_of_finite (h : FinitePinching d) : PowerPinching d := by
  intro x B hB
  obtain ⟨a,b,l,R,hl,hR,hs,ha,hpos⟩ := h x B hB
  let X := ↥(box l R)
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let φ : PowerIndex → C(X,ℝ) := fun i =>
    ⟨fun z => curvature z.val i, (curvature_cont i).comp continuous_subtype_val⟩
  have hone : ∃ c : PowerIndex →₀ ℝ, Finsupp.linearCombination ℝ φ c = 1 := by
    refine ⟨Finsupp.single (0,1,2) (1/2),?_⟩
    rw [Finsupp.linearCombination_single]
    ext z
    change (1/2:ℝ)*curvature z.val (0,1,2) = 1
    norm_num [curvature]
  have hp (c : PowerIndex →₀ ℝ) (hc : 0 ≤ Finsupp.linearCombination ℝ φ c) :
      0 ≤ Finsupp.linearCombination ℝ (defect x B a b) c := by
    apply hpos c
    intro z hz
    have hv : 0 ≤ (Finsupp.linearCombination ℝ φ c) (⟨z,hz⟩ : X) := hc _
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ContinuousMap.sum_apply] at hv
    exact hv
  obtain ⟨μ,hμ,hm⟩ := positive_moments φ (defect x B a b) hone hp
  let ζ := μ.map (fun z : X => z.val)
  have hz : ∀ᵐ z ∂ζ, z ∈ box l R :=
    (ae_map_iff measurable_subtype_coe.aemeasurable
      (show MeasurableSet (box l R) from measurableSet_Icc.prod measurableSet_Icc)).mpr
        (Filter.Eventually.of_forall fun z => z.property)
  refine ⟨⟨a,b,l,R,hl,hR,hs,ha,ζ,inferInstance,hz,?_⟩⟩
  intro s t n
  have he : (∫ z, curvature z (s,t,n) ∂ζ) = defect x B a b (s,t,n) := by
    unfold ζ
    rw [integral_map measurable_subtype_coe.aemeasurable (curvature_cont _).aestronglyMeasurable]
    exact hm _
  simp only [curvature, defect, integral_const_mul] at he
  exact (sub_eq_iff_eq_add'.mp he.symm)

theorem finite_of_powers (h : PowerPinching d) : FinitePinching d := by
  intro x B hB
  obtain ⟨D⟩ := h x B hB
  refine ⟨D.a,D.b,D.l,D.R,D.left,D.right,D.spec,D.atoms,?_⟩
  intro c hc
  have he (i : PowerIndex) : defect x B D.a D.b i = ∫ z, curvature z i ∂D.ζ := by
    rcases i with ⟨s,t,n⟩
    simp only [curvature, defect, D.powers, integral_const_mul]
    ring
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, he] at hc ⊢
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ =>
    (D.compact_int (curvature_cont i).continuousOn).const_mul (c i))]
  exact integral_nonneg_of_ae (D.support.mono fun z hz => hc z hz)

theorem finite_iff_powers (d : ℕ) : FinitePinching d ↔ PowerPinching d :=
  ⟨powers_of_finite,finite_of_powers⟩

theorem general_of_finite (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h : FinitePinching d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_powers d n m hd hn hm H K hH hK (powers_of_finite h)

end
end RefinedBMVShift
end AssembledFinitePinching

-- TwoLetters.lean
section AssembledTwoLetters

/-! Decomposing arbitrary individual words. The site count refers to
positions, even if both matrices happen to agree. -/

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix
noncomputable section
variable {d N : ℕ}

private def num (s : Finset (Fin N)) (l : List (Fin N)) :=
  (l.map (fun i => if i ∈ s then (1:ℕ) else 0)).sum

private def letters (A B : CMatrix d) (s : Finset (Fin N)) (l : List (Fin N)) :=
  (l.map (fun i => if i ∈ s then A else B)).prod

private theorem no_letters (A B : CMatrix d) (s : Finset (Fin N))
    (l : List (Fin N)) (h : num s l = 0) : letters A B s l = B^l.length := by
  induction l with
  | nil => simp [letters]
  | cons i l ih =>
    by_cases hi : i ∈ s
    · simp [num, hi] at h
    · have hl : num s l = 0 := by simpa [num, hi] using h
      simpa [letters, hi, pow_succ'] using congrArg (fun M => B*M) (ih hl)

private theorem first_letter (A B : CMatrix d) (s : Finset (Fin N))
    (l : List (Fin N)) (k : ℕ) (h : num s l = k+1) :
    ∃ (i : ℕ) (r : List (Fin N)), i + r.length + 1 = l.length ∧ num s r = k ∧
      letters A B s l = B^i * A * letters A B s r := by
  induction l with
  | nil => simp [num] at h
  | cons j l ih =>
    by_cases hj : j ∈ s
    · have he : 1 + num s l = k+1 := by simpa [num, hj] using h
      exact ⟨0, l, by simp, by omega, by simp [letters, hj]⟩
    · have hl : num s l = k+1 := by simpa [num, hj] using h
      obtain ⟨i,r,hr,hn,he⟩ := ih hl
      refine ⟨i+1,r,by simp only [List.length_cons]; omega,hn,?_⟩
      rw [show letters A B s (j :: l) = B * letters A B s l by simp [letters, hj],
          he, pow_succ']
      simp only [Matrix.mul_assoc]

private theorem sites (N : ℕ) (s : Finset (Fin N)) :
    num s (List.ofFn id) = s.card := by
  unfold num
  rw [List.map_ofFn, Fin.sum_ofFn]
  simp only [Function.comp_def, id_eq]
  rw [Finset.sum_ite_mem_eq s (fun _ => (1:ℕ))]
  simp

theorem one_letter (A B : CMatrix d) (m : ℕ) (s : Finset (Fin (1+m))) (hs : s.card = 1) :
    (word A B s).trace = (A * B^m).trace := by
  obtain ⟨i,r,hr,hn,he⟩ := first_letter A B s (List.ofFn id) 0 ((sites _ _).trans hs)
  rw [no_letters A B s r hn, letters, List.map_ofFn] at he
  simp only [List.length_ofFn] at hr
  change word A B s = _ at he
  rw [he, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, ← pow_add, show r.length+i=m by omega]

theorem two_letters (A B : CMatrix d) (m : ℕ) (s : Finset (Fin (2+m))) (hs : s.card = 2) :
    ∃ k l : ℕ, k+l=m ∧ (word A B s).trace = (A * B^k * A * B^l).trace := by
  obtain ⟨i,r,hr,hn,he⟩ := first_letter A B s (List.ofFn id) 1 ((sites _ _).trans hs)
  obtain ⟨j,t,ht,hn',he'⟩ := first_letter A B s r 0 hn
  rw [he', no_letters A B s t hn', letters, List.map_ofFn] at he
  simp only [List.length_ofFn] at hr
  change word A B s = _ at he
  refine ⟨j,t.length+i,by omega,?_⟩
  rw [he, Matrix.mul_assoc, trace_mul_comm, pow_add]
  simp only [Matrix.mul_assoc]

end
end RefinedBMVShift
end AssembledTwoLetters

-- SmallCounts.lean
section AssembledSmallCounts

/-! Unconditional lower bound whenever either count is at most two.
Each individual word already satisfies the real trace estimate. -/

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace
open scoped ComplexOrder
noncomputable section
variable {d : ℕ}

private theorem real_trace_square (P : CMatrix d) :
    (P * P).trace.re ≤ (Pᴴ * P).trace.re := by
  have h := (posSemidef_conjTranspose_mul_self (P-Pᴴ)).trace_nonneg
  rw [conjTranspose_sub, conjTranspose_conjTranspose, sub_mul, mul_sub, mul_sub,
    trace_sub, trace_sub, trace_sub, trace_mul_comm P Pᴴ,
    show Pᴴ * Pᴴ = (P*P)ᴴ by rw [conjTranspose_mul], trace_conjTranspose] at h
  have hr := (Complex.nonneg_iff.mp h).1
  simp only [Complex.sub_re, Complex.star_def, Complex.conj_re] at hr
  linarith

private theorem pair_trace {A X Y D : CMatrix d}
    (ha : A.IsHermitian) (hx : X.IsHermitian) (hy : Y.IsHermitian) (hd : Y*X = D) :
    (D*A*D*A).trace.re ≤ (A*(X*X)*A*(Y*Y)).trace.re := by
  have h := real_trace_square (X*A*Y)
  rw [conjTranspose_mul, conjTranspose_mul, ha.eq, hx.eq, hy.eq] at h
  have hl : (X*A*Y*(X*A*Y)).trace = (D*A*D*A).trace := by
    rw [← Matrix.mul_assoc _ (X*A) Y, trace_mul_cycle, ← hd]
    simp only [Matrix.mul_assoc]
  have hr : (Y*(A*X)*(X*A*Y)).trace = (A*(X*X)*A*(Y*Y)).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm Y]
    simp only [Matrix.mul_assoc]
  rw [hl, hr] at h
  exact h

private def flow (K : CMatrix d) (t : ℝ) := exp (t • K)

private theorem flow_mul (K : CMatrix d) (s t : ℝ) :
    flow K s * flow K t = flow K (s+t) := by
  have hc : Commute (s • K) (t • K) := by
    change s • K * (t • K) = t • K * (s • K)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_comm]
  unfold flow
  rw [add_smul, Matrix.exp_add_of_commute _ _ hc]

private theorem flow_square (K : CMatrix d) (j : ℕ) :
    flow K ((j:ℝ)/2) * flow K ((j:ℝ)/2) = (exp K)^j := by
  rw [flow_mul, show (j:ℝ)/2+j/2 = j by ring]
  unfold flow
  rw [Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul]

private theorem single_bound {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (m : ℕ) : (exp ((1:ℕ) • H + m • K)).trace.re ≤ (exp H * (exp K)^m).trace.re := by
  have h := exponential_le_product hK hH m 1 Nat.one_pos
  let E := flow K ((m:ℝ)/2)
  have he : testProduct K H m 1 = (E * exp H * E).trace.re := by
    simp [testProduct, E, flow]
  rw [he, trace_mul_cycle, flow_square, trace_mul_comm, add_comm] at h
  exact h

private theorem double_bound {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (k l m : ℕ) (h : k+l=m) :
    (exp ((2:ℕ) • H + m • K)).trace.re ≤ (exp H * (exp K)^k * exp H * (exp K)^l).trace.re := by
  have he := exponential_le_product hK hH m 2 (by decide)
  let E := flow K ((m:ℝ)/4)
  have hp : testProduct K H m 2 = ((E * exp H * E)^2).trace.re := by
    norm_num [testProduct, E, flow]
  have ht : ((E * exp H * E)^2).trace = (E*E*exp H*(E*E)*exp H).trace := by
    rw [pow_two, ← Matrix.mul_assoc _ (E*exp H) E, trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  have hd : E*E = flow K ((m:ℝ)/2) := by
    unfold E
    rw [flow_mul, show (m:ℝ)/4+m/4=m/2 by ring]
  rw [hp, ht, hd, add_comm] at he
  have hh (t : ℝ) : (flow K t).IsHermitian := (hK.smul (show IsSelfAdjoint t from rfl)).exp
  have hy : flow K ((l:ℝ)/2) * flow K ((k:ℝ)/2) = flow K ((m:ℝ)/2) := by
    rw [flow_mul, ← h, Nat.cast_add, show (l:ℝ)/2+k/2=(↑k+↑l:ℝ)/2 by ring]
  have hb := pair_trace hH.exp (hh _) (hh _) hy
  rw [flow_square, flow_square] at hb
  exact he.trans hb

theorem individual {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian)
    {n : ℕ} (hn : 0 < n) (hs : n ≤ 2) (m : ℕ) (s : Finset (Fin (n+m))) (hc : s.card = n) :
    (exp (n • H + m • K)).trace.re ≤ (word (exp H) (exp K) s).trace.re := by
  rcases (show n = 1 ∨ n = 2 by omega) with h|h
  · subst n
    rw [one_letter _ _ _ _ hc]
    exact single_bound hH hK m
  · subst n
    obtain ⟨k,l,he,hv⟩ := two_letters (exp H) (exp K) m s hc
    rw [hv]
    exact double_bound hH hK k l m he

theorem few_first {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian)
    {n : ℕ} (hn : 0 < n) (hs : n ≤ 2) (m : ℕ) :
    (exp (n • H + m • K)).trace.re ≤ averageTrace n m (exp H) (exp K) := by
  unfold averageTrace
  have hp : (0:ℝ) < (n+m).choose n := by exact_mod_cast Nat.choose_pos (Nat.le_add_right n m)
  rw [le_div_iff₀ hp, mul_comm]
  have h : ∀ s ∈ (Finset.univ : Finset (Fin (n+m))).powersetCard n,
      (exp (n • H + m • K)).trace.re ≤ (word (exp H) (exp K) s).trace.re :=
    fun s h => individual hH hK hn hs m s (Finset.mem_powersetCard.mp h).2
  have hb := Finset.sum_le_sum h
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hb
  exact hb

theorem small_count (d n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian) (h : min n m ≤ 2) :
    (exp (n • H + m • K)).trace.re ≤ averageTrace n m (exp H) (exp K) := by
  rcases min_le_iff.mp h with hs|hs
  · exact few_first hH hK hn hs m
  · rw [exchange, add_comm (n • H)]
    exact few_first hK hH hm hs n

end
end RefinedBMVShift
end AssembledSmallCounts

-- ExactGap.lean
section AssembledExactGap

/-! Sharpness at two copies of both letters, without a planar assumption. -/

namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
open Matrix NormedSpace
noncomputable section
variable {d : ℕ}

private theorem rot (X Y Z W : CMatrix d) :
    (X * (Y * (Z * W))).trace = (Y * (Z * (W * X))).trace := by
  rw [trace_mul_comm X]
  simp only [Matrix.mul_assoc]

private theorem two_pairs (A B : CMatrix d) :
    averageTrace 2 2 A B =
      (4 * (A * (A * (B * B))).trace.re + 2 * (A * (B * (A * B))).trace.re) / 6 := by
  have h : (Finset.univ : Finset (Fin (2+2))).powersetCard 2 =
      {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} := by decide
  unfold averageTrace
  rw [h]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  simp (disch := decide) only [word, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, if_pos, if_neg, mul_one, rot B A B A, rot B B A A,
    rot B A A B, ← rot A A B B]
  norm_num [Nat.choose]
  ring

/-- The Gram trace here is exactly the squared Hilbert–Schmidt norm. -/
theorem exact_gap {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    averageTrace 2 2 A B = ((A*B)^2).trace.re +
      ((A*B-B*A)ᴴ * (A*B-B*A)).trace.re / 3 := by
  rw [two_pairs, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, ha.eq, hb.eq,
    sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub]
  simp only [pow_two, Matrix.mul_assoc, Complex.sub_re, rot B A B A,
    rot B A A B, ← rot A A B B]
  ring

theorem exact_gap_exp {H K : CMatrix d} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    averageTrace 2 2 (exp H) (exp K) = testProduct H K 2 2 +
      ((exp H*exp K-exp K*exp H)ᴴ * (exp H*exp K-exp K*exp H)).trace.re / 3 := by
  rw [exact_gap hH.exp hK.exp]
  congr 1
  let E := exp ((1/2:ℝ) • H)
  have he : E*E = exp H := by
    unfold E
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  have hp : testProduct H K 2 2 = ((E * exp K * E)^2).trace.re := by
    norm_num [testProduct, E]
  have ht : ((E * exp K * E)^2).trace = (E*E*exp K*(E*E)*exp K).trace := by
    rw [pow_two, ← Matrix.mul_assoc _ (E * exp K) E, trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [hp, ht, he, pow_two, Matrix.mul_assoc (exp H * exp K)]

end
end RefinedBMVShift
end AssembledExactGap

#check OMA.Physics.refined_bmv_general_lower_bound.main
#print axioms OMA.Physics.refined_bmv_general_lower_bound.main
#print axioms RefinedBMVShift.lower_eq_iff
#print axioms RefinedBMVShift.strict_lower
#print axioms RefinedBMVShift.all_word_signs
#print axioms RefinedBMVShift.general_of_powers
