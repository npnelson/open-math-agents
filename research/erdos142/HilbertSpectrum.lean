import HilbertBlocks

/-! Exact word-image cardinalities and the finite lower bound for distinct generators. -/

namespace Erdos142.HilbertCube
open Finset Erdos142.TernaryRigidity
variable {n : ℕ}

theorem spectrum {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b)) (J : Finset (Fin n)) :
    ∃ f : ℕ, ∃ blocks : List ℕ, f+blocks.sum=J.card ∧
      (∀ s∈blocks, ∃ r, Primitive h r ∧ (supp r).card=s) ∧
      ∀ k≤2, (values h J k).card=(k+1)^f*(blocks.map (fun s => (k+1)^s-k^s)).prod := by
  classical
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases dep : ∃ v, Signed h J v ∧ v≠0
    · obtain ⟨r,pr,incl⟩ := exists_primitive dep
      obtain ⟨i,hi⟩ := supp_nonempty pr.2.2.1
      have lt : J \ supp r ⊂ J := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun e => by
        have hmem : i∈J \ supp r := e.symm ▸ incl hi
        exact (mem_sdiff.mp hmem).2 hi⟩
      obtain ⟨f,ss,size,valid,count⟩ := ih _ lt
      refine ⟨f,(supp r).card::ss,?_,?_,?_⟩
      · have sz := card_sdiff_of_subset incl
        have le := card_le_card incl
        simp only [List.sum_cons]; omega
      · intro s hs
        rcases List.mem_cons.mp hs with rfl|mem
        · exact ⟨r,pr,rfl⟩
        · exact valid s mem
      · intro k hk
        rw [factor_count free pr incl hk,primitive_count free pr hk,count k hk]
        simp only [List.map_cons,List.prod_cons]; ring
    · push Not at dep
      exact ⟨J.card,[],by simp,by simp,fun k hk => by simpa using independent_count free dep hk⟩

private lemma sum_on_support (h r : Fin n → ℤ) :
    ∑ i ∈ supp r, r i*h i=value h r := by
  change (∑ i ∈ supp r, r i*h i)=∑ i, r i*h i
  apply sum_subset (subset_univ _)
  intro i _ no
  have ri : r i=0 := by simpa using no
  simp [ri]

theorem min_size {h r : Fin n → ℤ} (nz : ∀ i, h i≠0) (pr : Primitive h r) :
    2≤(supp r).card := by
  have pos := card_pos.mpr (supp_nonempty pr.2.2.1)
  by_contra! low
  obtain ⟨i,si⟩ := card_eq_one.mp (show (supp r).card=1 by omega)
  have ri := mem_supp.mp (show i∈supp r by simp [si])
  have eq := (sum_on_support h r).trans pr.2.1
  simp only [si,sum_singleton] at eq
  exact (mul_ne_zero ri (nz i)) eq

theorem min_size_distinct {h r : Fin n → ℤ} (pos : ∀ i, 0<h i)
    (inj : Function.Injective h) (pr : Primitive h r) : 3≤(supp r).card := by
  have lb := min_size (fun i => (pos i).ne') pr
  by_contra! low
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp (show (supp r).card=2 by omega)
  have ei := mem_supp.mp (show i∈supp r by simp [eq])
  have ej := mem_supp.mp (show j∈supp r by simp [eq])
  have a := pr.1 i; have c := pr.1 j
  have z := (sum_on_support h r).trans pr.2.1
  simp [eq,ne] at z
  have hd : h i≠h j := fun e => ne (inj e)
  rcases (show r i=1 ∨ r i= -1 by omega) with ri|ri <;>
    rcases (show r j=1 ∨ r j= -1 by omega) with rj|rj <;>
    simp [ri,rj] at z <;> have := pos i <;> have := pos j <;> omega

private lemma factor19 (s : ℕ) (hs : 3 ≤ s) : 19^s≤(3^s-2^s)^3 := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have le : 2^s≤3^s := Nat.pow_le_pow_left (by decide) _
    have diff : 3*(3^s-2^s)≤3^(s+1)-2^(s+1) := by rw [pow_succ,pow_succ]; omega
    calc
      19^(s+1) = 19^s*19 := pow_succ _ _
      _ ≤ (3^s-2^s)^3*27 := Nat.mul_le_mul ih (by decide)
      _ = (3*(3^s-2^s))^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_left diff _

/-- Nineteen values of the doubled cube per three distinct positive generators. -/
theorem nineteen_bound {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b))
    (pos : ∀ i, 0<h i) (inj : Function.Injective h) :
    19^n≤(values h univ 2).card^3 := by
  obtain ⟨f,ss,size,valid,count⟩ := spectrum free univ
  simp only [card_univ,Fintype.card_fin] at size
  have good : ∀ s∈ss, 3 ≤ s := by
    intro s hs; obtain ⟨r,pr,rfl⟩ := valid s hs; exact min_size_distinct pos inj pr
  have prodBound (xs : List ℕ) (hg : ∀ s∈xs, 3 ≤ s) :
      19^xs.sum≤(xs.map (fun s => 3^s-2^s)).prod^3 := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [List.sum_cons,pow_add,List.map_cons,List.prod_cons,mul_pow]
      exact Nat.mul_le_mul (factor19 _ (hg a (by simp))) (ih fun s hs => hg s (by simp [hs]))
  have freeB : 19^f≤(3^f)^3 := by
    rw [←pow_mul,Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by decide) f
  rw [count 2 (by decide),show 19^n=19^(f+ss.sum) from congrArg (19^·) size.symm,pow_add,mul_pow]
  exact Nat.mul_le_mul freeB (prodBound ss good)

theorem interval_nineteen {h : Fin n → ℤ} {b : ℤ} (free : FourFree (Cube h b))
    (pos : ∀ i, 0<h i) (inj : Function.Injective h) {M : ℕ} (bound : ∀ i, h i≤M) :
    19^n≤(2*n*M+1)^3 := by
  have incl : values h univ 2 ⊆ Icc (0:ℤ) (2*(n:ℤ)*M) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_values.mp ha
    apply mem_Icc.mpr
    change 0 ≤ ∑ i, x i*h i ∧ (∑ i, x i*h i) ≤ _
    refine ⟨sum_nonneg fun i _ => mul_nonneg (hx.1 i).1 (pos i).le,?_⟩
    have e := sum_le_sum (s:=(univ : Finset (Fin n))) (fun i _ =>
      mul_le_mul (hx.1 i).2 (bound i) (pos i).le (by norm_num : (0:ℤ)≤2))
    simpa [value,mul_comm,mul_left_comm,mul_assoc] using e
  have sz := card_le_card incl
  rw [Int.card_Icc] at sz
  have cast : (2*n*M+1 : ℕ)=((2:ℤ)*n*M+1-0).toNat := by
    rw [sub_zero,show (2:ℤ)*n*M+1=((2*n*M+1:ℕ):ℤ) by push_cast; rfl,Int.toNat_natCast]
  exact (nineteen_bound free pos inj).trans (Nat.pow_le_pow_left (cast ▸ sz) _)

end Erdos142.HilbertCube
