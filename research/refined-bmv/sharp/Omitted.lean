import CycleExpand

/-! Convert the omitted trace to the same basis-free commutator used by
the unrestricted proof. No parity requirement on m. -/
namespace SharpBMV
open Finset Matrix NormedSpace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d m n : ℕ} {A B : CMatrix d}

private theorem hs_diff (D Y : CMatrix d) (hd : D.IsHermitian) (hy : Y.IsHermitian) :
    hsSquare (D*Y-Y*D) =
    2*((D*(Y*Y)*D).trace.re - ((D*Y)^2).trace.re) := by
  rw [hs_sub,hsSquare,hsSquare,conjTranspose_mul,conjTranspose_mul,hd.eq,hy.eq]
  have ha : (Y*D*(D*Y)).trace = (D*(Y*Y)*D).trace := by
    rw [Matrix.trace_mul_cycle Y]
    simp only [Matrix.mul_assoc]
  have hb : (Y*D*(Y*D)).trace = ((D*Y)^2).trace := by rw [← pow_two,trace_swap_pow]
  rw [ha,hb,show D*Y*(Y*D)=D*(Y*Y)*D by simp only [Matrix.mul_assoc]]
  ring

private theorem half_sq (U : Rotation d) (y : Fin d → ℝ) (m : ℕ) :
    synth U (halfPowers m y) * synth U (halfPowers m y) =
      (synth U (fun i => Real.exp (y i)))^m := by
  have hh (k : ℕ) : (synth U (fun i => Real.exp (y i)))^k =
      synth U (fun i => Real.exp (k*y i)) := by
    induction k with
    | zero => simp [synth_const]
    | succ k ih =>
      rw [pow_succ, ih, synth_mul]
      simp [add_mul, Real.exp_add]
  rw [synth_mul, hh]
  simp [halfPowers, ← Real.exp_add]

private theorem chain (D R C : CMatrix d) (h : D*R*D = 1) (m : ℕ) :
    ((R*(D*C*D))^m * (D*C*D)).trace =
    (D*C^(m+1)*D).trace := by
  rw [trace_mul_comm]
  congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (R*_ ), ← Matrix.mul_assoc, ih, pow_succ C (m+1)]
    calc
      _ = D * C^(m+1) * (D*R*D) * C * D := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h,Matrix.mul_one,Matrix.mul_assoc D]

theorem omitted_bound (hm : 2 ≤ m) (hA : A.IsHermitian) (hB : B.IsHermitian) (n : ℕ) :
    testProduct A B n m + commutatorGap A B n m / 2 ≤
      omitted A (exp B) ((n:ℝ)/(m-1:ℝ)) (m-1) := by
  obtain ⟨F⟩ := frame_exists A B hA hB (offset n m)
  let p := offset n m
  let r := (n:ℝ)/(m-1:ℝ)
  let a := roots p F.x
  let v := halfPowers m F.y
  let D := diagR a
  let R := diagR (fun i => Real.exp (r*F.x i))
  let C := synth F.U (fun i => Real.exp (F.y i))
  let Y := synth F.U v
  have hd : D.IsHermitian := by simp [Matrix.IsHermitian,D,diagR]
  have hy : Y.IsHermitian := synth_herm _ _
  have hi : D*R*D = 1 := by
    unfold D R a diagR
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    have hr : 1+p = r := by unfold p offset r; ring
    simp only [roots,rootT,hr,← Complex.ofReal_mul,← Real.exp_add]
    ring_nf
    simp
  have he : omitted A (exp B) r (m-1) = (D*(Y*Y)*D).trace.re := by
    let g := (Unitary.conjStarAlgAut ℂ (CMatrix d) F.V).symm
    have hg (X : CMatrix d) : g X = star (F.V : CMatrix d)*X*F.V := rfl
    have ht (X : CMatrix d) : (g X).trace = X.trace := by
      rw [hg,Matrix.trace_mul_cycle,show (F.V : CMatrix d)*star (F.V : CMatrix d)=1
        from F.V.property.2, Matrix.one_mul]
    have h1 : g (exp (r • A)) = R := F.basis _
    have h2 : g (exp B) = D*C*D := F.product
    rw [omitted,← ht,map_mul,map_pow,map_mul,h1,h2,chain _ _ _ hi,
      Nat.sub_add_cancel (by omega : 1 ≤ m),show Y*Y = C^m from half_sq _ _ _]
  have hp := product_le_middle (alt_proved d) n m hm F
  rw [middle_trace] at hp
  rw [energy_in_original_basis n m F,← diagonal_hs,he]
  rw [show hsSquare (D*Y-Y*D) = _ from hs_diff D Y hd hy]
  change testProduct A B n m ≤ ((D*Y)^2).trace.re at hp
  linarith

end
end SharpBMV
