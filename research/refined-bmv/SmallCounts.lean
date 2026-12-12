import TwoLetters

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

#print axioms individual
#print axioms small_count
end
end RefinedBMVShift
