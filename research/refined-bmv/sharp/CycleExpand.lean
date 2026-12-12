import GapBlocks

/-! Expand all three traces with the same ordered spectral cycles.
P i can be a row projection times B, or a projection onto an entire
eigenspace times B, expressed in any common basis. -/
namespace SharpBMV
open Finset Matrix NormedSpace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d m : ℕ} {ι : Type} [Fintype ι]

def cycle (P : ι → CMatrix d) (f : Fin m → ι) :=
  (List.ofFn fun l => P (f l)).prod.trace.re

def Resolves (A B : CMatrix d) (x : ι → ℝ) (P : ι → CMatrix d) : Prop :=
  ∀ t : ℝ, exp (t • A)*B = ∑ i, Real.exp (t*x i) • P i

variable {A B : CMatrix d} {x : ι → ℝ} {P : ι → CMatrix d}

theorem cycle_expand (h : Resolves A B x P) (t : Fin m → ℝ) :
    (List.ofFn (fun i => exp (t i • A) * B)).prod.trace.re =
    ∑ f : Fin m → ι, Real.exp (∑ l, t l * x (f l)) * cycle P f := by
  let L := MultilinearMap.mkPiAlgebraFin ℝ m (CMatrix d)
  change (L fun i => exp (t i • A)*B).trace.re = _
  unfold Resolves at h
  simp_rw [h]
  rw [L.map_sum (fun i j => Real.exp (t i * x j) • P j),Matrix.trace_sum,Complex.re_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [L.map_smul_univ (fun i => Real.exp (t i * x (f i))) (fun i => P (f i)),
    Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,Real.exp_sum]
  rfl

theorem expanded_mean (h : Resolves A B x P) (n m : ℕ) :
    averageTrace n (m+1) (exp A) B =
      ∑ f : Fin (m+1) → ι, (H n (x ∘ f) / mass (m+1) n) * cycle P f := by
  apply mul_left_cancel₀ (mass_pos (Nat.succ_pos m) n).ne'
  rw [← trace_blocks,blocks,Matrix.trace_sum,Complex.re_sum]
  have he (k : Box (m+1)) : (block (exp A) B k).trace.re =
      ∑ f : Fin (m+1) → ι, Real.exp (dot k (x ∘ f)) * cycle P f := by
    have hk := cycle_expand h (K k)
    have he (j : ℕ) : exp (j • A) = (exp A)^j := by
      induction j with
      | zero => simp
      | succ j ih => rw [succ_nsmul, Matrix.exp_add_of_commute _ _
          ((Commute.refl A).smul_left j), ih, pow_succ]
    simp only [K,Nat.cast_smul_eq_nsmul,he] at hk
    exact hk
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_mul,← mul_assoc,mul_div_cancel₀ _ (mass_pos (Nat.succ_pos m) n).ne']
  rfl

theorem expanded_product {B : CMatrix d} (h : Resolves A (exp B) x P) (n m : ℕ) :
    testProduct A B n m = ∑ f : Fin m → ι, geometric n (x ∘ f) * cycle P f := by
  let E := exp (((n:ℝ)/(2*m:ℝ)) • A)
  have he : E*E = exp (((n:ℝ)/m) • A) := by
    unfold E
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul,
      show (n:ℝ)/(2*m:ℝ)+(n:ℝ)/(2*m:ℝ)=(n:ℝ)/m by ring]
  have ht := cycle_expand h (fun _ : Fin m => (n:ℝ)/m)
  rw [List.ofFn_const,List.prod_replicate] at ht
  change ((E*exp B*E)^m).trace.re = _
  rw [trace_swap_pow (E*exp B) E,← Matrix.mul_assoc,he,ht]
  simp only [geometric,Function.comp_apply,mul_sum]

theorem one_mark (X B : CMatrix d) (m : ℕ) (j : Fin (m+1)) :
    (List.ofFn (fun i => if i = j then B else X)).prod = X^j.val * B * X^(m-j.val) := by
  induction m with
  | zero => simp [Fin.eq_zero j,List.ofFn_succ]
  | succ m ih =>
    cases j using Fin.cases with
    | zero => simp [List.ofFn_succ,List.ofFn_const,pow_succ']
    | succ j =>
      rw [List.ofFn_succ]
      simp only [Ne.symm (Fin.succ_ne_zero j),if_false,Fin.succ_inj,List.prod_cons,Fin.val_succ,
        Nat.add_sub_add_right]
      rw [ih,pow_succ']
      simp only [Matrix.mul_assoc]

def omitted (A B : CMatrix d) (r : ℝ) (k : ℕ) :=
  (((exp (r • A)*B)^k)*B).trace.re

theorem expanded_omit (h : Resolves A B x P) (r : ℝ) (m : ℕ) :
    omitted A B r m =
      ∑ f : Fin (m+1) → ι, (Y r (x ∘ f) / ((m:ℝ)+1)) * cycle P f := by
  have one (j : Fin (m+1)) : omitted A B r m =
      ∑ f : Fin (m+1) → ι, omitExp r (x ∘ f) j * cycle P f := by
    let X := exp (r • A) * B
    let t := fun i => if i = j then (0:ℝ) else r
    have ht := cycle_expand h t
    have hl : (fun i => exp (t i • A) * B) = (fun i => if i = j then B else X) := by
      funext i
      by_cases hi : i = j <;> simp [hi,t,X]
    rw [hl,one_mark,Matrix.trace_mul_cycle,← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)] at ht
    refine ht.trans (sum_congr rfl fun f _ => ?_)
    have he (i) : t i * x (f i) = r*x (f i) - (if i = j then r*x (f i) else 0) := by
      by_cases hi : i = j <;> simp [t,hi]
    simp only [he,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,omitExp,Function.comp_apply,
      mul_sub,mul_sum]
  have hs := Finset.sum_congr (rfl : (univ : Finset (Fin (m+1))) = univ) (fun j _ => one j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,sum_comm] at hs
  apply mul_left_cancel₀ (by positivity : (m:ℝ)+1 ≠ 0)
  rw [hs,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_mul,← mul_assoc,mul_div_cancel₀ _ (by positivity : (m:ℝ)+1 ≠ 0)]
  rfl
end
end SharpBMV
