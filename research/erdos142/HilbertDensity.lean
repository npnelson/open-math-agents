import HilbertSpectrum

/-! The sharp size bound for an arbitrary four-free integer Hilbert cube. -/

namespace Erdos142.HilbertCube
open Finset Erdos142.TernaryRigidity
variable {n : ℕ}

noncomputable def exponent : ℝ := Real.log 5 / Real.log 3

theorem values_one {h : Fin n → ℤ} {a b : ℤ} :
    a∈values h univ 1 ↔ b+a∈Cube h b := by
  constructor
  · intro mem
    obtain ⟨x,hx,rfl⟩ := mem_values.mp mem
    exact ⟨x,hx.1,rfl⟩
  · rintro ⟨x,hx,eq⟩
    exact mem_values.mpr ⟨x,⟨hx,by simp⟩,by omega⟩

private lemma exponent_spec : 0<exponent ∧ 2*exponent≤3 ∧ (3:ℝ)^exponent=5 := by
  have pos : 0<Real.log 3 := Real.log_pos (by norm_num)
  have comp := Real.log_le_log (by norm_num : 0<(5:ℝ)^2) (by norm_num : (5:ℝ)^2≤3^3)
  rw [Real.log_pow,Real.log_pow] at comp
  refine ⟨div_pos (Real.log_pos (by norm_num)) pos,?_,?_⟩
  · dsimp [exponent]; rw [←mul_div_assoc,div_le_iff₀ pos]; norm_num at comp; linarith
  · rw [exponent,Real.rpow_def_of_pos (by norm_num),
      show Real.log 3*(Real.log 5/Real.log 3)=Real.log 5 by field_simp,
      Real.exp_log (by norm_num)]

private lemma power_cost {a b : ℕ} (ha : 1≤a) (c : a^3≤b^2) : (a:ℝ)^exponent≤(b:ℝ) := by
  have e := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha : 1≤(a:ℝ)) exponent_spec.2.1
  rw [mul_comm (2:ℝ),Real.rpow_mul (Nat.cast_nonneg _)] at e
  norm_num at e
  have bound : (a:ℝ)^3≤(b:ℝ)^2 := by exact_mod_cast c
  nlinarith only [e,bound,show 0≤(b:ℝ) by positivity,
    Real.rpow_nonneg (Nat.cast_nonneg a) exponent]

private lemma large_block (s : ℕ) (hs : 4 ≤ s) : 8^s≤(3^s-2^s)^2 := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have le : 2^s≤3^s := Nat.pow_le_pow_left (by decide) _
    have grow : 3*(3^s-2^s)≤3^(s+1)-2^(s+1) := by rw [pow_succ,pow_succ]; omega
    calc
      8^(s+1) = 8^s*8 := pow_succ _ _
      _ ≤ (3^s-2^s)^2*9 := Nat.mul_le_mul ih (by decide)
      _ = (3*(3^s-2^s))^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left grow _

private lemma block_cost {s : ℕ} (hs : 2 ≤ s) :
    ((2^s-1:ℕ):ℝ)^exponent≤((3^s-2^s:ℕ):ℝ) := by
  rcases eq_or_lt_of_le hs with rfl|h
  · simpa using exponent_spec.2.2.le
  · have ha : 1≤2^s-1 := by have := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ s by omega); omega
    apply power_cost ha
    rcases (show s=3 ∨ 4 ≤ s by omega) with rfl|big
    · decide
    · calc
        (2^s-1)^3 ≤ (2^s)^3 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
        _ = 8^s := by rw [←pow_mul, Nat.mul_comm,pow_mul]; norm_num
        _ ≤ _ := large_block _ big

theorem doubling_cost {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b))
    (nz : ∀ i, h i≠0) :
    ((values h univ 1).card:ℝ)^exponent≤((values h univ 2).card:ℝ) := by
  obtain ⟨f,ss,_,valid,count⟩ := spectrum free univ
  have good : ∀ s∈ss, 2 ≤ s := by
    intro s hs; obtain ⟨r,pr,rfl⟩ := valid s hs; exact min_size nz pr
  have prodCost (xs : List ℕ) (ok : ∀ s∈xs, 2 ≤ s) :
      (((xs.map (fun s => (2^s-1:ℕ))).prod:ℝ))^exponent≤
        ((xs.map (fun s => (3^s-2^s:ℕ))).prod:ℝ) := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons,List.prod_cons,Nat.cast_mul]
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact mul_le_mul (block_cost (ok a (by simp))) (ih fun s hs => ok s (by simp [hs]))
        (by positivity) (Nat.cast_nonneg _)
  have fcost : ((2:ℝ)^f)^exponent≤(3:ℝ)^f := by
    rw [←Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
    exact pow_le_pow_left₀ (by positivity) (power_cost (a:=2) (b:=3) (by decide) (by decide)) _
  rw [count 1 (by decide),count 2 (by decide)]
  simp only [Nat.reduceAdd,one_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
  exact mul_le_mul fcost (prodCost ss good) (by positivity) (by positivity)

theorem sharp_interval {h : Fin n → ℤ} {b L R : ℤ} (free : FourFree (Cube h b))
    (nz : ∀ i, h i≠0) (bounds : ∀ a∈Cube h b, L≤a ∧ a≤R) :
    ((values h univ 1).card:ℝ)^exponent ≤ 2*((R:ℝ)-L)+1 := by
  have inc : values h univ 2 ⊆ Icc (2*L-2*b) (2*R-2*b) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_values.mp ha
    let y i := min (x i) 1
    let z := x-y
    have digit (i : Fin n) : (0≤y i ∧ y i≤1) ∧ (0≤z i ∧ z i≤1) := by
      have := hx.1 i
      change (0 ≤ min (x i) 1 ∧ min (x i) 1≤1) ∧ (0≤x i-min (x i) 1 ∧ x i-min (x i) 1≤1)
      omega
    have a := bounds _ ⟨y,fun i => (digit i).1,rfl⟩
    have b' := bounds _ ⟨z,fun i => (digit i).2,rfl⟩
    dsimp [z] at b'; rw [map_sub] at b'
    exact mem_Icc.mpr (by omega)
  have order := bounds _ ⟨0,fun i => by change 0≤(0:ℤ) ∧ (0:ℤ)≤1; decide,rfl⟩
  have le := card_le_card inc
  rw [Int.card_Icc] at le
  have cast := Int.ofNat_le.mpr le
  rw [Int.toNat_of_nonneg (by omega)] at cast
  apply (doubling_cost free nz).trans
  exact_mod_cast (show ((values h univ 2).card:ℤ)≤2*(R-L)+1 by omega)

end Erdos142.HilbertCube
