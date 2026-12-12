import BranchTails
import Mathlib.RingTheory.PowerSeries.Trunc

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

#print axioms scaled_residual
end
end RefinedBMVShift
