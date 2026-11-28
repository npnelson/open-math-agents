import PhaseExtraction
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3

/-! Localizing the relative extremal-number problem at scales where both extremal
densities change arbitrarily little. All lengths use the project's interval convention. -/

namespace Erdos142.FlatScales

open Finset Real Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R3

noncomputable def loss (k N : ℕ) : ℝ := Real.log ((N:ℝ) / r k N)
noncomputable def gap (θ : ℝ) (N : ℕ) : ℝ := θ * loss 3 N - loss 4 N
def Flat (q : ℕ) (ε : ℝ) (M : ℕ) : Prop :=
  loss 3 (q*M) ≤ loss 3 M + ε ∧ loss 4 (q*M) ≤ loss 4 M + ε

private lemma rpos {k N : ℕ} (hk : 1 < k) (hn : 0 < N) : 0 < r k N := by
  have sub : ({1} : Finset ℕ) ⊆ Icc 1 N := by simpa using (show 1 ≤ N by omega)
  have free : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨x,d,hd,step⟩
    have e0 := step 0 (by omega)
    have e1 := step 1 hk
    simp at e0 e1
    omega
  exact le_trans (by simp) (card_le_r sub free)

private lemma loss_log {k N : ℕ} (hk : 1 < k) (hn : 0 < N) :
    loss k N = Real.log N - Real.log (r k N) := by
  rw [loss,Real.log_div (by positivity) (by exact_mod_cast (rpos hk hn).ne')]

private lemma mult_lower {k q M : ℕ} (hk : 1 < k) (hq : 0 < q) (hm : 0 < M) :
    loss k M ≤ loss k (q*M) := by
  have rk : (0:ℝ) < r k M := by exact_mod_cast rpos hk hm
  have rn : (0:ℝ) < r k (q*M) := by exact_mod_cast rpos hk (Nat.mul_pos hq hm)
  have cmp : (r k (q*M):ℝ) ≤ q * r k M := by exact_mod_cast r_mul_le hk M q
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ rk rn,Nat.cast_mul]
  nlinarith only [mul_le_mul_of_nonneg_left cmp (show (0:ℝ) ≤ M by positivity)]

private lemma mult_upper {k q M : ℕ} (hk : 1 < k) (hq : 0 < q) (hm : 0 < M) :
    loss k (q*M) ≤ loss k M + Real.log q := by
  have mono := r_mono hk (show M ≤ q*M from Nat.le_mul_of_pos_left M hq)
  have cmp := Real.log_le_log (show (0:ℝ) < r k M by exact_mod_cast rpos hk hm)
    (show (r k M:ℝ) ≤ r k (q*M) by exact_mod_cast mono)
  rw [loss_log hk (Nat.mul_pos hq hm),loss_log hk hm,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]
  linarith

lemma behrend_loss {N : ℕ} (hn : 0 < N) : loss 3 N ≤ 4*Real.sqrt (Real.log N) := by
  have b := PhaseExtraction.palette_lower N
  have pos : (0:ℝ) < r 3 N := by exact_mod_cast rpos (by decide) hn
  rw [loss,Real.log_le_iff_le_exp (by positivity),div_le_iff₀ pos]
  rw [show -4*Real.sqrt (Real.log N) = -(4*Real.sqrt (Real.log N)) by ring,Real.exp_neg] at b
  rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at b
  linarith

/-- The price for passing through many scales is sublinear in their number,
uniformly in the starting length M. -/
theorem palette_transfer {k q M : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (hm : 0 < M) (b : ℕ) :
    loss k (q^(b+1)*M) ≤ loss k M + Real.log q + 4*Real.sqrt (b*Real.log q) := by
  have qp : 0 < q := by omega
  have k2 : 1 < k := by omega
  have B := PhaseExtraction.mixed_palette_product (k := q^b) (t := M) (m := q^(b+1)*M)
    hk (pow_pos qp b) (by
    rw [pow_succ]
    simpa only [Nat.mul_comm (q^b) q] using Nat.mul_le_mul_right M (Nat.mul_le_mul_right (q^b) hq))
  have logB := Real.log_le_log (show (0:ℝ) < (r 3 (q^b):ℝ)*r k M by
    have := rpos k2 hm
    have := rpos (by decide : 1 < 3) (pow_pos qp b)
    positivity) (show (r 3 (q^b):ℝ)*r k M ≤ r k (q^(b+1)*M) by exact_mod_cast B)
  rw [Real.log_mul (by exact_mod_cast (rpos (by decide : 1 < 3) (pow_pos qp b)).ne')
    (by exact_mod_cast (rpos k2 hm).ne')] at logB
  have lower := behrend_loss (pow_pos qp b)
  rw [loss_log (by decide) (pow_pos qp b),Nat.cast_pow,Real.log_pow] at lower
  rw [loss_log k2 (Nat.mul_pos (pow_pos qp _) hm),loss_log k2 hm,
    Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  linarith

lemma long_enough {θ ε Q : ℝ} (ht : 0 ≤ θ) (he : 0 < ε) (hQ : 0 ≤ Q) :
    ∃ b : ℕ, (1+θ)*(Q+4*Real.sqrt ((b:ℝ)*Q)) < (b+1)*ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((1+θ)*(Q+4*Real.sqrt Q+1)/ε+1)
  have np : (1:ℝ) ≤ n := by
    have : 0 ≤ (1+θ)*(Q+4*Real.sqrt Q+1)/ε := by positivity
    linarith
  have large : (1+θ)*(Q+4*Real.sqrt Q+1) < (n:ℝ)*ε := by
    apply (div_lt_iff₀ he).mp; linarith
  refine ⟨n^2,?_⟩
  rw [Nat.cast_pow,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_right large (show (0:ℝ)<n by linarith),
    mul_nonneg (show 0 ≤ (1+θ)*Q by positivity) (sub_nonneg.mpr np),
    mul_nonneg (show 0 ≤ 1+θ by linarith) (show (0:ℝ) ≤ n by positivity),he]

private lemma accumulation {s u : ℕ → ℝ} (sm : Monotone s) (um : Monotone u) (a b : ℕ)
    {ε : ℝ} (bad : ∀ j, a ≤ j → j < a+b →
      ¬ (s (j+1) ≤ s j + ε ∧ u (j+1) ≤ u j + ε)) :
    s a + u a + b*ε ≤ s (a+b) + u (a+b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have prev := ih (fun j lo hi => bad j lo (by omega))
    have last := bad (a+b) (by omega) (by omega)
    have l₁ := sm (Nat.le_succ (a+b))
    have l₂ := um (Nat.le_succ (a+b))
    push Not at last
    push_cast
    rw [← Nat.add_assoc]
    by_cases e : s (a+b+1) ≤ s (a+b)+ε
    · have := last e
      linarith
    · push Not at e
      linarith

private lemma near_loss {k q M N : ℕ} (hk : 1 < k) (hq : 0 < q) (hm : 0 < M)
    (lo : M ≤ N) (hi : N ≤ q*M) :
    loss k N ≤ loss k M + Real.log q ∧ loss k M ≤ loss k N + Real.log q := by
  have hn := hm.trans_le lo
  have logM := Real.log_le_log (show (0:ℝ)<M by positivity) (by exact_mod_cast lo : (M:ℝ) ≤ N)
  have logN := Real.log_le_log (show (0:ℝ)<N by positivity) (by exact_mod_cast hi : (N:ℝ) ≤ q*M)
  have rlow := Real.log_le_log (show (0:ℝ)<r k M by exact_mod_cast rpos hk hm)
    (by exact_mod_cast r_mono hk lo : (r k M:ℝ) ≤ r k N)
  have rhigh := Real.log_le_log (show (0:ℝ)<r k N by exact_mod_cast rpos hk hn)
    (by exact_mod_cast (r_mono hk hi).trans (r_mul_le hk M q) : (r k N:ℝ) ≤ q*r k M)
  rw [Real.log_mul (by positivity) (by positivity)] at logN
  rw [Real.log_mul (by positivity) (by exact_mod_cast (rpos hk hm).ne')] at rhigh
  rw [loss_log hk hm,loss_log hk hn]
  constructor <;> linarith

private lemma geom_monotone {q k N : ℕ} (hq : 0 < q) (hk : 1 < k) (hn : 0<N) :
    Monotone (fun j : ℕ => loss k (q^j*N)) := by
  apply monotone_nat_of_le_succ
  intro j
  simpa only [pow_succ',Nat.mul_assoc] using mult_lower hk hq (Nat.mul_pos (pow_pos hq j) hn)

/-- In every geometric window of this length there is a step at which both
densities lose at most a factor exp ε. The initial N is arbitrary. -/
theorem flat_window_at {q N b : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hn : 0 < N)
    (budget : 2*(Real.log q+4*Real.sqrt ((b:ℝ)*Real.log q)) < ((b:ℝ)+1)*ε) :
    ∃ j ≤ b, Flat q ε (q^j*N) := by
  have qp : 0 < q := by omega
  by_contra! bad
  have total := accumulation (geom_monotone qp (by decide : 1<3) hn)
    (geom_monotone qp (by decide : 1<4) hn) 0 (b+1) (ε := ε)
    (fun j _ hj => by
      simpa only [Flat,pow_succ',Nat.mul_assoc] using bad j (by omega))
  simp only [Nat.zero_add,pow_zero,one_mul,Nat.cast_add,Nat.cast_one] at total
  linarith only [total,budget,palette_transfer (by decide : 3≤3) hq hn b,
    palette_transfer (by decide : 3≤4) hq hn b]

/-- The loss in the comparison gap is independent of θ. The same selected
length transports every nonnegative exponent. -/
theorem transport_at {q N b : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hn : 0 < N)
    (budget : 2*(Real.log q+4*Real.sqrt ((b:ℝ)*Real.log q)) < ((b:ℝ)+1)*ε) :
    ∃ j ≤ b, Flat q ε (q^j*N) ∧ ∀ θ : ℝ, 0 ≤ θ →
      gap θ N ≤ gap θ (q^j*N) + (Real.log q+4*Real.sqrt ((b:ℝ)*Real.log q)) := by
  obtain ⟨j,hj,flat⟩ := flat_window_at hq hn budget
  refine ⟨j,hj,flat,fun θ ht => ?_⟩
  have qp : 0 < q := by omega
  have up := geom_monotone qp (by decide : 1<4) hn (show j ≤ b+1 by omega)
  have down := mult_lower (by decide : 1<3) (pow_pos qp j) hn
  have bound := palette_transfer (by decide : 3≤4) hq hn b
  unfold gap
  linarith only [mul_le_mul_of_nonneg_left down ht,up,bound]

/-- Boundedness at all positive lengths is equivalent to boundedness at the
bottom of jointly flat windows, even if the test lengths must be powers of q. -/
theorem localization {θ ε : ℝ} {q : ℕ} (ht : 0 ≤ θ) (he : 0 < ε) (hq : 2 ≤ q) :
    (∃ C : ℝ, ∀ N : ℕ, 0 < N → gap θ N ≤ C) ↔
    (∃ C : ℝ, ∀ j : ℕ, Flat q ε (q^j) → gap θ (q^j) ≤ C) := by
  have qp : 0 < q := by omega
  constructor
  · rintro ⟨C,all⟩
    exact ⟨C,fun j _ => all _ (pow_pos qp j)⟩
  rintro ⟨C,test⟩
  have logq : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  obtain ⟨b,cost⟩ := long_enough (θ := 1) (by norm_num) he logq
  norm_num only [one_add_one_eq_two] at cost
  refine ⟨C + (Real.log q + 4*Real.sqrt ((b:ℝ)*Real.log q)) + (θ+1)*Real.log q,?_⟩
  intro N hn
  let i := Nat.log q N
  have lo : q^i ≤ N := Nat.pow_log_le_self q hn.ne'
  have hi : N ≤ q*q^i := by simpa [i,pow_succ'] using (Nat.lt_pow_succ_log_self hq N).le
  obtain ⟨j,_,flat,adv⟩ := transport_at hq (pow_pos qp i) cost
  rw [← pow_add] at flat adv
  have test' := test _ flat
  have s := (near_loss (by decide : 1<3) qp (pow_pos qp i) lo hi).1
  have u := (near_loss (by decide : 1<4) qp (pow_pos qp i) lo hi).2
  have gap_i := (adv θ ht).trans (add_le_add test' le_rfl)
  unfold gap at gap_i ⊢
  nlinarith only [mul_le_mul_of_nonneg_left s ht,u,gap_i]

private lemma gap_le_log_iff {N : ℕ} (hn : 0 < N) (θ C : ℝ) (hc : 0 < C) :
    gap θ N ≤ Real.log C ↔
      (r 4 N : ℝ) ≤ C * N * ((r 3 N : ℝ)/N)^θ := by
  have np : (0:ℝ)<N := by exact_mod_cast hn
  have s : (0:ℝ)<r 3 N := by exact_mod_cast rpos (by decide) hn
  have u : (0:ℝ)<r 4 N := by exact_mod_cast rpos (by decide) hn
  have pos : 0 < C*N*((r 3 N:ℝ)/N)^θ := by positivity
  rw [← Real.log_le_log_iff u pos,Real.log_mul (by positivity) (by positivity),
    Real.log_mul hc.ne' np.ne',Real.log_rpow (by positivity),Real.log_div s.ne' np.ne',
    gap,loss_log (by decide) hn,loss_log (by decide) hn]
  constructor <;> intro h <;> linarith

/-- The eventual power comparison in the project, with exactly its original
exponent, is equivalent to testing the same inequality at jointly flat powers. -/
theorem relative_iff_flat {θ ε : ℝ} {q : ℕ} (ht : 0 ≤ θ) (he : 0 < ε) (hq : 2 ≤ q) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (r 4 N : ℝ) ≤ C*N*((r 3 N : ℝ)/N)^θ) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, Flat q ε (q^j) →
      (r 4 (q^j) : ℝ) ≤ C*(q^j:ℕ)*((r 3 (q^j) : ℝ)/(q^j:ℕ))^θ) := by
  have qp : 0<q := by omega
  constructor
  · rintro ⟨C,hc,ev⟩
    obtain ⟨n0,large⟩ := eventually_atTop.1 ev
    obtain ⟨i,_,hi⟩ := (range (n0+1)).exists_max_image (gap θ) ⟨0,mem_range.mpr (by omega)⟩
    let K := max (Real.log C) (gap θ i)
    have all (N : ℕ) (hn : 0 < N) : gap θ N ≤ K := by
      by_cases le : n0 ≤ N
      · exact ((gap_le_log_iff hn θ C hc).mpr (large N le)).trans (le_max_left _ _)
      · exact (hi _ (mem_range.mpr (by omega))).trans (le_max_right _ _)
    refine ⟨Real.exp K,Real.exp_pos _,fun j _ => (gap_le_log_iff (pow_pos qp _) _ _ (Real.exp_pos _)).mp ?_⟩
    rw [Real.log_exp]
    exact all _ (pow_pos qp j)
  · rintro ⟨C,hc,test⟩
    have bounded := (localization ht he hq).mpr ⟨Real.log C,fun j flat =>
      (gap_le_log_iff (pow_pos qp j) _ _ hc).mpr (test j flat)⟩
    obtain ⟨K,all⟩ := bounded
    refine ⟨Real.exp K,Real.exp_pos _,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    apply (gap_le_log_iff hn _ _ (Real.exp_pos _)).mp
    simpa only [Real.log_exp] using all N hn

/-- Convert logarithmic flatness into the additive deficit used for interval
and residue-class partitions. -/
theorem flat_mass {k q m : ℕ} {ε : ℝ} (hk : 1 < k) (hq : 0 < q) (hm : 0 < m)
    (flat : loss k (q*m) ≤ loss k m + ε) : (1-ε)*q*r k m ≤ (r k (q*m) : ℝ) := by
  have exp_loss (n : ℕ) (hn : 0 < n) : Real.exp (-(loss k n)) = (r k n:ℝ)/n := by
    rw [loss,Real.exp_neg,Real.exp_log (by
      have h := rpos hk hn; positivity)]
    simp
  have cmp := Real.exp_le_exp.mpr (show -ε + -loss k m ≤ -loss k (q*m) by linarith)
  rw [Real.exp_add,exp_loss m hm,exp_loss (q*m) (Nat.mul_pos hq hm),Nat.cast_mul] at cmp
  have expbd := Real.add_one_le_exp (-ε)
  have low : (1-ε)*((r k m:ℝ)/m) ≤ (r k (q*m):ℝ)/(q*m) :=
    (mul_le_mul_of_nonneg_right (by linarith only [expbd] : 1-ε ≤ Real.exp (-ε)) (by positivity)).trans cmp
  field_simp at low
  nlinarith only [low]

end Erdos142.FlatScales
