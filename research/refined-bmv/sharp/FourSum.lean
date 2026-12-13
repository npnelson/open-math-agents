import FourSplit

/-! The reversed word mean dominates the omitted trace at exponent two. -/
namespace SharpBMV.Four
open Matrix RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ}
open NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Finset Triangle Kernel
variable {I : Type} [Fintype I]

theorem unrestricted_sum {P : I → CMatrix d} (hp : ∀ i, (P i).PosSemidef)
    {a : I → ℝ} (ha : ∀ i, 0 < a i) :
    0 ≤ ∑ f : Fin 3 → I,
      poly (a (f 0)) (a (f 1)) (a (f 2)) * tri (P (f 0)) (P (f 1)) (P (f 2)) := by
  let w := fun i j k => tri (P i) (P j) (P k) * part (a i) (a j) (a k)
  have h : 0 ≤ ∑ i, ∑ j, ∑ k, w i j k :=
    sum_nonneg fun i _ => part_good (ha i) a ha _ (trace_gram (hp i) hp)
  have h₁ : 0 ≤ ∑ i, ∑ j, ∑ k, w j k i := by rw [rotate w]; exact h
  have h₂ : 0 ≤ ∑ i, ∑ j, ∑ k, w k i j := by
    rw [rotate (fun i j k => w j k i)]
    exact h₁
  have he (i j k : I) : poly (a i) (a j) (a k) * tri (P i) (P j) (P k) =
      w i j k + w j k i + w k i j := by
    unfold w
    rw [split_three (ha i) (ha j) (ha k),rot (P k) (P i) (P j),rot (P j) (P k) (P i)]
    ring
  rw [triple_sum (fun i j k => poly (a i) (a j) (a k) * tri (P i) (P j) (P k))]
  simp only [he,sum_add_distrib]
  exact add_nonneg (add_nonneg h h₁) h₂


set_option maxHeartbeats 4000000 in
private theorem gaps_four : gaps 3 4 =
    {![0,0,4],![0,1,3],![0,2,2],![0,3,1],![0,4,0],![1,0,3],![1,1,2],![1,2,1],![1,3,0],![2,0,2],![2,1,1],![2,2,0],![3,0,1],![3,1,0],![4,0,0]} := by
  ext k
  simp [Fin.sum_univ_three,funext_iff,Fin.forall_fin_succ]
  constructor
  · intro h
    have h0 : k 0 ≤ 4 := by omega
    have h1 : k 1 ≤ 4 := by omega
    interval_cases k 0 <;> interval_cases k 1 <;> simp_all <;> omega
  · intro h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega

set_option maxHeartbeats 1800000 in
private theorem gap_sum (x : Fin 3 → ℝ) :
    H 4 x = Real.exp (dot ![0,0,4] x) +
      Real.exp (dot ![0,1,3] x) +
      Real.exp (dot ![0,2,2] x) +
      Real.exp (dot ![0,3,1] x) +
      Real.exp (dot ![0,4,0] x) +
      Real.exp (dot ![1,0,3] x) +
      Real.exp (dot ![1,1,2] x) +
      Real.exp (dot ![1,2,1] x) +
      Real.exp (dot ![1,3,0] x) +
      Real.exp (dot ![2,0,2] x) +
      Real.exp (dot ![2,1,1] x) +
      Real.exp (dot ![2,2,0] x) +
      Real.exp (dot ![3,0,1] x) +
      Real.exp (dot ![3,1,0] x) +
      Real.exp (dot ![4,0,0] x) := by
  unfold H
  rw [gaps_four]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

set_option maxHeartbeats 2200000 in
theorem expand_four (x : Fin 3 → ℝ) : H 4 x / mass 3 4 - Y 2 x / 3 =
    poly (Real.exp (x 0)) (Real.exp (x 1)) (Real.exp (x 2))/15 := by
  have hm : mass 3 4 = 15 := by rw [mass,gaps_four]; norm_cast
  have ho : Y 2 x = (Real.exp (x 0))^2*(Real.exp (x 1))^2 +
      (Real.exp (x 0))^2*(Real.exp (x 2))^2 + (Real.exp (x 1))^2*(Real.exp (x 2))^2 := by
    unfold Y omitExp
    simp only [Fin.sum_univ_three,← Real.exp_nat_mul,← Real.exp_add]
    push_cast
    ring_nf
  rw [hm,gap_sum,ho]
  simp only [dot,K,Fin.sum_univ_three,show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    cons_val_succ,cons_val_one,cons_val_zero,Real.exp_add,Real.exp_nat_mul]
  norm_num [poly]
  ring

private theorem credit {B : CMatrix d} (hb : B.IsHermitian)
    {R : I → CMatrix d} (hp : ∀ i, (R i).PosSemidef) (x : I → ℝ) :
    0 ≤ ∑ f : Fin 3 → I, (H 4 (x ∘ f) / mass 3 4 - Y 2 (x ∘ f) / 3) *
        cycle (fun i => R i * exp B) f := by
  let a := fun i => Real.exp (x i)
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
  apply le_trans (div_nonneg ht (show (0:ℝ) ≤ 15 by norm_num))
  rw [Finset.sum_div]
  apply le_of_eq
  apply sum_congr rfl
  intro f _
  rw [hc,expand_four]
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

theorem reversed {A B : CMatrix d} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    omitted A (exp B) 2 2 ≤ averageTrace 4 3 (exp A) (exp B) := by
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
  have ht' : 0 ≤ averageTrace 4 (2+1) (exp A) (exp B) - omitted A (exp B) 2 2 := by
    rw [expanded_mean hr,expanded_omit hr,← sum_sub_distrib]
    norm_num
    simpa only [sub_mul,sum_sub_distrib,sub_nonneg] using ht
  exact sub_nonneg.mp ht'

#print axioms reversed
end
end SharpBMV.Four
