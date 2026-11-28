import PuncturedStability

/-! Coordinatewise rounding of enlarged words controls both ends of the
host interval with an exponentially small loss. -/

namespace Erdos142.TernaryRigidity
open Finset
open scoped Classical
variable {n : ℕ}

private def halfDigit : Fin 4 → Fin 5 → Fin 3 :=
  ![![0,0,1,1,2], ![0,1,1,2,2], ![2,2,1,1,0], ![2,1,1,0,0]]

private def parityDigit : Fin 5 → Fin 2 := ![0,1,0,1,0]

private lemma recover : ∀ (j : Fin 4) (a b : Fin 5), halfDigit j a=halfDigit j b →
    parityDigit a=parityDigit b → a=b := by decide

private def part (j : Fin 4) (w : Fin n → Fin 5) : Fin n → Fin 3 := fun i => halfDigit j (w i)

private lemma split_halves (h : Fin n → ℤ) (w : Fin n → Fin 5) :
    value h (digits w)=value h (ternary (part 0 w))+value h (ternary (part 1 w)) ∧
    value h (ternary (part 2 w))= -value h (ternary (part 0 w)) ∧
    value h (ternary (part 3 w))= -value h (ternary (part 1 w)) := by
  rw [←map_add,←map_neg,←map_neg]
  have id0 : ∀ a : Fin 5, (a.val:ℤ)-2=((halfDigit 0 a).val-1:ℤ)+((halfDigit 1 a).val-1:ℤ) := by decide
  have id2 : ∀ a : Fin 5, ((halfDigit 2 a).val-1:ℤ)= -((halfDigit 0 a).val-1:ℤ) := by decide
  have id3 : ∀ a : Fin 5, ((halfDigit 3 a).val-1:ℤ)= -((halfDigit 1 a).val-1:ℤ) := by decide
  exact ⟨congrArg (value h) (funext (fun i => id0 (w i))),
    congrArg (value h) (funext (fun i => id2 (w i))),
    congrArg (value h) (funext (fun i => id3 (w i)))⟩

private lemma part_cost (A : Set ℤ) (h : Fin n → ℤ) (b : ℤ) (j : Fin 4) :
    (univ.filter (fun w => b+value h (ternary (part j w))∉A)).card ≤
      holes A h b*2^n := by
  classical
  let bad := univ.filter (fun w : Fin n → Fin 3 => b+value h (ternary w)∉A)
  let f (w : Fin n → Fin 5) := (part j w,fun i => parityDigit (w i))
  have inj : Function.Injective f := by
    intro w v eq
    funext i
    exact recover j _ _ (congrFun (congrArg Prod.fst eq) i) (congrFun (congrArg Prod.snd eq) i)
  have bound := card_le_card_of_injOn (s:=univ.filter (fun w => b+value h (ternary (part j w))∉A))
    (t:=bad ×ˢ (univ : Finset (Fin n → Fin 2))) f (fun w hw =>
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩,mem_univ _⟩) inj.injOn
  simpa [bad,holes] using bound

/-- Sharp host interval, with at most 4H·2^d enlarged words per centre lost
at the boundary. The axes may have either sign. -/
theorem rounded_interval {A : Set ℤ} {h : Fin n → ℤ} {N : ℕ} (hf : FourFree A)
    (nz : ∀ i, h i≠0) (inside : ∀ a∈A,1≤a ∧ a≤N) (B : Finset ℤ) (H k : ℕ)
    (deficit : ∀ b∈B,holes A h b≤H) (budget : 4*H<2^(k-1)) :
    B.card*((protectedWords n k).card-4*H*2^n)≤2*N-1 := by
  classical
  rcases B.eq_empty_or_nonempty with rfl|nonempty
  · simp
  let l := B.min' nonempty
  let r := B.max' nonempty
  have lb (b) (hb : b∈B) : l≤b := min'_le _ _ hb
  have rb (b) (hb : b∈B) : b≤r := le_max' _ _ hb
  have lm : l∈B := min'_mem _ _
  have rm : r∈B := max'_mem _ _
  have lr := lb r rm
  let s := min (l-1) ((N:ℤ)-r)
  let anchor := if l-1≤(N:ℤ)-r then l else r
  have belongs : anchor∈B := by dsimp [anchor]; split <;> assumption
  let bad (j : Fin 4) := univ.filter (fun w => anchor+value h (ternary (part j w))∉A)
  let D := univ.biUnion bad
  have cost : D.card≤4*H*2^n := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _j : Fin 4,H*2^n := sum_le_sum fun j _ =>
        (part_cost A h anchor j).trans (Nat.mul_le_mul_right _ (deficit anchor belongs))
      _ = 4*H*2^n := by simp [Nat.mul_assoc]
  let W := protectedWords n k \ D
  have occupied (w) (hw : w∈W) (j : Fin 4) : anchor+value h (ternary (part j w))∈A := by
    by_contra no
    exact (mem_sdiff.mp hw).2 (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,no⟩⟩)
  have span (w) (hw : w∈W) : -2*s≤value h (digits w) ∧ value h (digits w)≤2*s := by
    have a := inside _ (occupied w hw 0)
    have b := inside _ (occupied w hw 1)
    have c := inside _ (occupied w hw 2)
    have e := inside _ (occupied w hw 3)
    obtain ⟨total,neg0,neg1⟩ := split_halves h w
    by_cases side : l-1≤(N:ℤ)-r
    · simp [anchor,s,side] at a b c e ⊢; omega
    · simp [anchor,s,side,min_eq_right (le_of_not_ge side)] at a b c e ⊢; omega
  let f (p : ℤ × (Fin n → Fin 5)) := p.1+value h (digits p.2)
  have counted : B.card*W.card≤(Icc (l-2*s) (r+2*s)).card := by
    rw [←card_product]
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hb,hw⟩ := mem_product.mp hp
      have := lb p.1 hb; have := rb p.1 hb; have := span p.2 hw
      apply mem_Icc.mpr; dsimp [f]; omega
    · intro p pp q qq eq
      have low : k≤zeroCount p.2 := (mem_filter.mp (mem_sdiff.mp (mem_product.mp pp).2).1).2
      have zeros : (univ.filter (fun i => digits p.2 i=0)).card=zeroCount p.2 := by
        apply congrArg Finset.card; apply Finset.ext; intro i
        simp only [mem_filter,mem_univ,true_and]; rw [Fin.ext_iff]
        change ((p.2 i).val:ℤ)-2=0 ↔ (p.2 i).val=2; omega
      have ok : 4*H<2^((univ.filter (fun i => digits p.2 i=0)).card-1) := by
        rw [zeros]; exact budget.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have e := protected_injective hf nz H (deficit _ (mem_product.mp pp).1)
        (deficit _ (mem_product.mp qq).1) (digits_box p.2) (digits_box q.2) ok eq
      exact Prod.ext e.1 (digits_inj e.2)
  have union := card_le_card (s:=protectedWords n k) (t:=W ∪ D) (by
    intro w hw; by_cases hd : w∈D
    · exact mem_union_right _ hd
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hw,hd⟩))
  have sizeW := union.trans (card_union_le _ _)
  apply (Nat.mul_le_mul_left B.card (show (protectedWords n k).card-4*H*2^n≤W.card by omega)).trans
  apply counted.trans
  rw [Int.card_Icc]
  have sl : s≤l-1 := min_le_left _ _
  have sr : s≤(N:ℤ)-r := min_le_right _ _
  omega

/-- A bound on the full number of candidate centres in terms of the
dimension and per-centre hole count, with no auxiliary parameters. -/
theorem punctured_stability {A : Set ℤ} {h : Fin n → ℤ} {N : ℕ} (hf : FourFree A)
    (nz : ∀ i, h i≠0) (inside : ∀ a∈A,1≤a ∧ a≤N) (B : Finset ℤ) (H : ℕ)
    (deficit : ∀ b∈B,holes A h b≤H) :
    B.card*(10^n-16*(H+1)*9^n-4*H*4^n)≤(2*N-1)*2^n := by
  let k := (H+1).log2+4
  have lo := Nat.log2_self_le (n:=H+1) (by omega)
  have hi := Nat.lt_log2_self (n:=H+1)
  rw [pow_succ] at hi
  have cutoff : 4*H<2^(k-1) := by
    change 4*H<2^((H+1).log2+3); rw [pow_add]; omega
  have kz : 2^k≤16*(H+1) := by dsimp [k]; rw [pow_add]; omega
  let P := (protectedWords n k).card
  have count := protected_count n k
  change (5^n-P)*2^(n-k)≤9^n at count
  have powBound : (2:ℕ)^n≤2^(n-k)*2^k := by
    rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have bad : (5^n-P)*2^n≤16*(H+1)*9^n := by
    calc
      _ ≤ (5^n-P)*(2^(n-k)*2^k) := Nat.mul_le_mul_left _ powBound
      _ = ((5^n-P)*2^(n-k))*2^k := by ring
      _ ≤ 9^n*(16*(H+1)) := Nat.mul_le_mul count kz
      _ = _ := by ring
  have total : (10:ℕ)^n=5^n*2^n := by rw [←mul_pow]; norm_num
  have counts : 10^n-16*(H+1)*9^n≤P*2^n := by
    rw [Nat.sub_mul] at bad; omega
  have boundary : (4*H*2^n)*2^n=4*H*4^n := by rw [Nat.mul_assoc,←mul_pow]; norm_num
  have usable : 10^n-16*(H+1)*9^n-4*H*4^n≤(P-4*H*2^n)*2^n := by
    rw [Nat.sub_mul,boundary]; omega
  have pack := rounded_interval hf nz inside B H k deficit cutoff
  calc
    _ ≤ B.card*((P-4*H*2^n)*2^n) := Nat.mul_le_mul_left _ usable
    _ = (B.card*(P-4*H*2^n))*2^n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ pack

open Filter
open scoped Topology

/-- Uniform asymptotic stability. The threshold dimension depends only on q
and η, including when the directions, centres and host interval vary with n. -/
theorem uniform_punctured_stability (q η : ℝ) (hq : 1≤q)
    (small : q<10/9) (eta : 0<η) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ℤ) (h : Fin n → ℤ) (B : Finset ℤ) (H N : ℕ),
      FourFree A → (∀ i,h i≠0) → (∀ a∈A,1≤a ∧ a≤N) →
      (∀ b∈B,holes A h b≤H) → (H:ℝ)≤q^n → (B.card:ℝ)*5^n≤(2+η)*N := by
  let a := q*(9/10)
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤a by dsimp [a]; linarith)
    (show a<1 by dsimp [a]; linarith)
  have threshold : 0<η/(36*(2+η)) := by positivity
  filter_upwards [decay.eventually_lt_const threshold] with n hn
  intro A h B H N hf nz inside deficit hole
  have pack := punctured_stability hf nz inside B H deficit
  let E := 16*(H+1)*9^n+4*H*4^n
  have all : B.card*10^n≤2*N*2^n+B.card*E := by
    have parts : 10^n≤(10^n-16*(H+1)*9^n-4*H*4^n)+E := by dsimp [E]; omega
    have add := Nat.mul_le_mul_left B.card parts
    rw [Nat.mul_add] at add
    exact add.trans (Nat.add_le_add_right (pack.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) _)
  have realAll : (B.card:ℝ)*10^n≤2*N*2^n+B.card*(16*((H:ℝ)+1)*9^n+4*H*4^n) := by
    dsimp [E] at all; exact_mod_cast all
  have qp : 1≤q^n := one_le_pow₀ hq
  have cost : 16*((H:ℝ)+1)*9^n+4*H*4^n ≤ 36*(q*9)^n := by
    rw [mul_pow]
    have first := mul_le_mul_of_nonneg_right (show (H:ℝ)+1≤2*q^n by linarith) (by positivity : (0:ℝ)≤9^n)
    have second := mul_le_mul hole (show (4:ℝ)^n≤9^n by gcongr; norm_num)
      (by positivity) (by positivity : (0:ℝ)≤q^n)
    nlinarith only [first,second]
  have scaled := realAll.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg B.card)))
  have id1 : (5:ℝ)^n*2^n=10^n := by rw [←mul_pow]; norm_num
  have id2 : (10:ℝ)^n*a^n=(q*9)^n := by rw [←mul_pow]; congr 1; dsimp [a]; ring
  have raw : ((B.card:ℝ)*5^n)*(1-36*a^n)≤2*N := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ)<2^n by positivity)).mp
    calc
      _ = (B.card:ℝ)*((5:ℝ)^n*2^n)-B.card*(36*((5^n*2^n)*a^n)) := by ring
      _ ≤ _ := by rw [id1,id2]; linarith
  have gap := (lt_div_iff₀ (by positivity : (0:ℝ)<36*(2+η))).mp hn
  have pos : 2≤(2+η)*(1-36*a^n) := by linarith
  have lhs := mul_le_mul_of_nonneg_left pos (by positivity : (0:ℝ)≤(B.card:ℝ)*5^n)
  have rhs := mul_le_mul_of_nonneg_left raw (show 0≤2+η by linarith)
  nlinarith only [lhs,rhs]

end Erdos142.TernaryRigidity
