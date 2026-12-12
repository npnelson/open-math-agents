import KernelTrace
import TriangleSurplus

/-! The sharp coefficient when the higher count is three, without any
spectral restriction. -/
namespace SharpBMV.Kernel
open Matrix NormedSpace RefinedBMVShift Finset Triangle
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {I : Type} [Fintype I] {d : ℕ}

private theorem credit {B : CMatrix d} (hb : B.IsHermitian)
    {R : I → CMatrix d} (hp : ∀ i, (R i).PosSemidef) (x : I → ℝ) :
    0 ≤ ∑ f : Fin 3 → I, surplus 3 (x ∘ f) *
        cycle (fun i => R i * exp B) f := by
  let a := fun i => Real.exp (x i / 2)
  let S := exp ((1/2:ℝ) • B)
  let P := fun i => S * R i * S
  have hs : Sᴴ = S := (hb.smul (show IsSelfAdjoint (1/2:ℝ) from rfl)).exp
  have he : S*S = exp B := by
    unfold S
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,
      show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  have hq (i) : (P i).PosSemidef := by
    simpa only [hs] using (hp i).conjTranspose_mul_mul_same S
  have hc (f : Fin 3 → I) :
      cycle (fun i => R i * exp B) f = tri (P (f 0)) (P (f 1)) (P (f 2)) := by
    change (R (f 0)*exp B*(R (f 1)*exp B*(R (f 2)*exp B*1))).trace.re = _
    unfold P tri
    rw [← he]
    simp only [Matrix.mul_assoc,Matrix.mul_one]
    rw [trace_mul_comm S]
    simp only [Matrix.mul_assoc]
  have ht := unrestricted_sum hq (show ∀ i, 0 < a i from fun _ => Real.exp_pos _)
  apply le_trans (div_nonneg ht (show (0:ℝ) ≤ 10 by norm_num))
  rw [Finset.sum_div]
  apply le_of_eq
  apply sum_congr rfl
  intro f _
  rw [hc,surplus_three]
  simp only [a,Function.comp_apply]
  ring

private theorem scale (U : Rotation d) (a : Fin d → ℝ) (c : ℝ) :
    c • synth U a = synth U (fun i => c * a i) := by
  rw [← Matrix.one_mul (synth U a),← Matrix.smul_mul,← synth_const U,synth_mul]


private theorem collect (U : Rotation d) (v : Fin d → Fin d → ℝ) (s : Finset (Fin d)) :
    ∑ i ∈ s, synth U (v i) = synth U (fun j => ∑ i ∈ s, v i j) := by
  induction s using Finset.induction_on with
  | empty => simp [synth_const]
  | @insert i s hi ih => simp only [sum_insert hi,ih,← synth_add]

theorem equal_three {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    testProduct A B 3 3 + 3/5 * commutatorGap A B 3 3 ≤
      averageTrace 3 3 (exp A) (exp B) := by
  let x := ha.eigenvalues
  let U := ha.eigenvectorUnitary
  let a := fun (b : Fin d) (i : Fin d) => if i = b then (1:ℝ) else 0
  let R := fun b => synth U (a b)
  have hp (b) : (R b).PosSemidef := by
    have h := synth_psd U (a b) (fun _ => 0) (by intro i; unfold a; split <;> simp)
    simpa only [synth_const,zero_smul,sub_zero] using h
  have hr : Resolves A (exp B) x (fun i => R i * exp B) := by
    intro t
    have hs : exp (t • A) = synth U (fun i => Real.exp (t * ha.eigenvalues i)) := by
      have hu : (U : CMatrix d) * star (U : CMatrix d) = 1 := U.property.2
      unfold synth
      rw [← scaled_spectral ha t]
      change exp (t • A) = (U : CMatrix d) * (star (U : CMatrix d) * _ * U) * star (U : CMatrix d)
      rw [← Matrix.mul_assoc _ (star (U : CMatrix d) * _),← Matrix.mul_assoc (U : CMatrix d),hu,
        Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
    rw [hs]
    simp_rw [← Matrix.smul_mul]
    rw [← Matrix.sum_mul]
    unfold R
    simp_rw [scale]
    rw [collect]
    congr 2
    funext i
    simp [a,x]
  have ht := credit hb hp x
  rw [← surplus_identity hr (by decide : 0 < 3)] at ht
  have ho := omitted_bound (m:=3) (by decide) ha hb 3
  norm_num [factor,probZero] at ht ho
  linarith only [ht,ho]

theorem sharp_all_three {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {n : ℕ} (hn : 0 < n) (hl : n ≤ 3) :
    testProduct A B n 3 + sharpCoeff n 3 * commutatorGap A B n 3 ≤
      averageTrace n 3 (exp A) (exp B) := by
  rcases hl.eq_or_lt with h|h
  · subst n
    rw [show sharpCoeff 3 3 = 3/5 by norm_num [sharpCoeff]]
    exact equal_three ha hb
  exact Triple.sharp_three ha hb hn h

theorem optimal_all_three {n : ℕ} (hn : 0 < n) (hl : n ≤ 3) :
    IsGreatest {c : ℝ | Triple.Universal n 3 c} (sharpCoeff n 3) := by
  refine ⟨fun _ _ hH hK => sharp_all_three hH hK hn hl, ?_⟩
  intro c hc
  exact upper hn (by decide : 2 ≤ 3) (fun H K => hc H K)

#check equal_three
#check sharp_all_three
#check optimal_all_three
#print axioms equal_three
#print axioms sharp_all_three
#print axioms optimal_all_three
end
end SharpBMV.Kernel
