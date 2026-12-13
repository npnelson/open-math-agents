import KernelFinal
import Mathlib.Analysis.MeanInequalities

/-! A shifted Schatten interpolation inequality for the three trace powers. -/
namespace SharpBMV.Four
open Matrix RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ}

open Complex.HadamardThreeLines

private def weights (s : Fin d → ℝ) (z : ℂ) (i : Fin d) :=
  lineExp (7/2*s i) (-3/2*s i) z

private theorem center (s : Fin d → ℝ) :
    pairing (weights s ((1/3:ℝ) : ℂ)) (scales s) = (RefinedBMVShift.mass 2 s : ℂ) := by
  unfold pairing RefinedBMVShift.mass scales diagR
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diagonal_apply_eq]
  unfold weights lineExp
  rw [← Complex.ofReal_mul (1/3:ℝ), ← Complex.ofReal_add, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

private theorem bound (G : ℂ → CMatrix d) (hg : GoodMatrix G) (s l r : Fin d → ℝ)
    (hc : G ((1/3:ℝ) : ℂ) = scales s)
    (hl : ∀ z : ℂ, z.re = 0 → ∃ A B : Rotation d, G z = (A : CMatrix d)*scales l*(B : CMatrix d))
    (hr : ∀ z : ℂ, z.re = 1 → ∃ A B : Rotation d, G z = (A : CMatrix d)*scales r*(B : CMatrix d)) :
    3 * RefinedBMVShift.mass 2 s ≤ RefinedBMVShift.mass 4 l + 2 * RefinedBMVShift.mass 1 r := by
  let f := fun z : ℂ => pairing (weights s z) (G z)
  have hf : Good f :=
    good_sum (fun i z => weights s z i * G z i i)
      (fun i => (good_exp _ _).mul (hg i i))
  let a := (1-1/(2*4:ℝ))*RefinedBMVShift.mass 2 s + (1/(2*4:ℝ))*RefinedBMVShift.mass 4 l
  let b := (1-1/(2*1:ℝ))*RefinedBMVShift.mass 2 s + (1/(2*1:ℝ))*RefinedBMVShift.mass 1 r
  have h₀ (z : ℂ) (hz : z.re = 0) : ‖f z‖ ≤ a := by
    obtain ⟨A,B,h⟩ := hl z hz
    unfold f
    rw [h]
    apply right_edge 4 2 (by norm_num)
    intro i
    rw [weights,line_norm,hz]
    congr 1
    ring
  have h₁ (z : ℂ) (hz : z.re = 1) : ‖f z‖ ≤ b := by
    obtain ⟨A,B,h⟩ := hr z hz
    unfold f
    rw [h]
    apply right_edge 1 2 (by norm_num)
    intro i
    rw [weights,line_norm,hz]
    congr 1
    ring
  have pos (u : ℝ) (v : Fin d → ℝ) : 0 ≤ RefinedBMVShift.mass u v :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have ha : 0 ≤ a := by unfold a; linarith [pos 2 s,pos 4 l]
  have hb : 0 ≤ b := by unfold b; linarith [pos 2 s,pos 1 r]
  have hh : RefinedBMVShift.mass 2 s ≤ ‖f ((1/3:ℝ) : ℂ)‖ := by
    unfold f
    rw [hc, center, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pos 2 s)]
  obtain ⟨hd,C,hC⟩ := hf
  have hB : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hC _ hw
  have ht := norm_le_interp_of_mem_verticalClosedStrip₀₁' f
    (show ((1/3:ℝ):ℂ) ∈ verticalClosedStrip 0 1 from ⟨by norm_num,by norm_num⟩)
    hd.diffContOnCl hB h₀ h₁
  rw [Complex.ofReal_re] at ht
  have hw := Real.geom_mean_le_arith_mean2_weighted
    (show (0:ℝ) ≤ 1-1/3 by norm_num) (show (0:ℝ) ≤ 1/3 by norm_num) ha hb (by norm_num)
  have h := hh.trans (ht.trans hw)
  unfold a b at h
  linarith only [h]

private def point (z : ℂ) := (1+3*z)/4

private theorem good_shift (U : Rotation d) (x : Fin d → ℝ) :
    GoodMatrix (fun z => curve U x (point z)) := by
  intro i j
  obtain ⟨hd,C,hC⟩ := good_curve U x i j
  refine ⟨hd.comp (show Differentiable ℂ point by unfold point; fun_prop), C, ?_⟩
  intro z hz
  apply hC
  change z.re ∈ Set.Icc (0:ℝ) 1 at hz
  change (point z).re ∈ Set.Icc (0:ℝ) 1
  simp [point]
  constructor <;> linarith [hz.1,hz.2]

theorem interpolation (U V : Rotation d) (x y : Fin d → ℝ) :
    let F := lineProduct U V x y
    3 * ((star (F ((1/2:ℝ):ℂ)) * F ((1/2:ℝ):ℂ))^2).trace.re ≤
      ((star (F ((1/4:ℝ):ℂ)) * F ((1/4:ℝ):ℂ))^4).trace.re +
      2 * ((star (F ((1:ℝ):ℂ)) * F ((1:ℝ):ℂ))^1).trace.re := by
  let F := lineProduct U V x y
  let b := fun i => y i / 2
  have hu (t : ℝ) : IsUnit (F t) := (curve_unit V b t).mul (curve_unit U x t)
  obtain ⟨A,B,s,hs⟩ := svd (hu (1/2))
  obtain ⟨C,D,l,hl⟩ := svd (hu (1/4))
  obtain ⟨E,J,r,hr⟩ := svd (hu 1)
  let G := fun z => star (A : CMatrix d) * F (point z) * star (B : CMatrix d)
  have hedge (t : ℝ) (P Q : Rotation d) (v : Fin d → ℝ)
      (h : F t = (P : CMatrix d)*scales v*(Q : CMatrix d)) (z : ℂ)
      (hz : (point z).re = t) :
      ∃ L R : Rotation d, G z = (L : CMatrix d)*scales v*(R : CMatrix d) := by
    let w := point z - (t:ℂ)
    have hw : w.re = 0 := by simp [w,hz]
    let L : Rotation d := ⟨curve V b w,curve_imag _ _ _ hw⟩
    let R : Rotation d := ⟨curve U x w,curve_imag _ _ _ hw⟩
    have he : F (point z) = (L : CMatrix d) * F t * (R : CMatrix d) := by
      change curve V b (point z) * curve U x (point z) =
        curve V b w * (curve V b t * curve U x t) * curve U x w
      rw [← Matrix.mul_assoc,← curve_add,Matrix.mul_assoc,← curve_add]
      simp [w,add_sub_cancel]
    refine ⟨star A * L * P, Q * R * star B, ?_⟩
    unfold G
    rw [he,h]
    simp only [Submonoid.coe_mul,Unitary.coe_star,Matrix.mul_assoc]
  dsimp only
  change 3 * ((star (F ((1/2:ℝ):ℂ)) * F ((1/2:ℝ):ℂ))^2).trace.re ≤
    ((star (F ((1/4:ℝ):ℂ)) * F ((1/4:ℝ):ℂ))^4).trace.re +
    2 * ((star (F ((1:ℝ):ℂ)) * F ((1:ℝ):ℂ))^1).trace.re
  rw [hs,hl,hr,mass_trace,mass_trace,mass_trace]
  push_cast
  refine bound G ?_ s l r ?_ ?_ ?_
  · exact ((good_matrix_const _).mul ((good_shift V b).mul (good_shift U x))).mul
      (good_matrix_const _)
  · unfold G
    rw [show point ((1/3:ℝ):ℂ) = ((1/2:ℝ):ℂ) by unfold point; push_cast; ring,hs,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc,show star (A : CMatrix d)*A = 1 from A.property.1,
      Matrix.one_mul, Matrix.mul_assoc,show (B : CMatrix d)*star (B : CMatrix d) = 1 from B.property.2,
      Matrix.mul_one]
  · intro z hz
    apply hedge (1/4) C D l hl
    simp [point,hz]
  · intro z hz
    apply hedge 1 E J r hr
    simp [point,hz]
    ring

end
end SharpBMV.Four
