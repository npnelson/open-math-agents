import AlgebraicMinimum
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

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

#print axioms eliminate_sums
end
end RefinedBMVShift
