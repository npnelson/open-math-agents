import RadixPathMatching

/-! A small matching at one block length gives exponentially small vertex
covers for all concatenations of such blocks. -/

namespace Erdos142.RadixPaths
open Finset

private lemma mirror_letter : ∀ r e j,letter r (Fin.rev e) j=Fin.rev (letter r e j) := by decide
private lemma mirror_next : ∀ e j,next (Fin.rev e) j=Fin.rev (next e j) := by decide
private lemma mirror {n : ℕ} (r : Fin 3) (e : Fin 2) (w : Word n 6) :
    output r (Fin.rev e) w=Fin.rev ∘ output r e w := by
  induction n generalizing e with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · simp [output,mirror_letter]
    · simp [output,mirror_next,ih]

private def frequency {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (C : Finset V) (w : Fin k → V) := (univ.filter (fun i => w i∈C)).card

private def frequent {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V) (k : ℕ) :=
  univ.filter (fun w : Fin k → V => k≤3*frequency C w)

private lemma mass {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V) (t : ℚ) :
    (∑ j : V,if j∈C then t^3 else 1)=Fintype.card V+C.card*(t^3-1) := by
  have each (j : V) : (if j∈C then t^3 else 1)=(1:ℚ)+(if j∈C then t^3-1 else 0) := by
    split <;> simp_all
  simp only [each,sum_add_distrib]; simp; ring

private lemma frequent_bound {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V)
    (k : ℕ) (t : ℚ) (ht : 1<t) :
    ((frequent C k).card:ℚ)*t^k≤((Fintype.card V:ℚ)+C.card*(t^3-1))^k := by
  let f (j : V) := if j∈C then t^3 else 1
  have point (w) (hw : w∈frequent C k) : t^k≤∏ i,f (w i) := by
    calc
      _ ≤ t^(3*frequency C w) := pow_le_pow_right₀ ht.le (mem_filter.mp hw).2
      _ = _ := by simp [f,frequency,pow_mul,←prod_filter]
  calc
    _ = ∑ _w∈frequent C k,t^k := by simp
    _ ≤ ∑ w∈frequent C k,∏ i,f (w i) := sum_le_sum point
    _ ≤ ∑ w : Fin k → V, ∏ i,f (w i) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro w _ _; apply prod_nonneg; intro i _; dsimp [f]; split <;> positivity)
    _ = ∏ _i : Fin k,∑ j : V,f j := (Fintype.prod_sum _).symm
    _ = _ := by simp [f,mass C t]

private lemma frequent_hit {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (C : Fin 3 → Finset V) (W : Fin 3 → Fin k → V) (touch : ∀ i,∃ r,W r i∈C r) :
    ∃ r,W r∈frequent (C r) k := by
  have per (i) : 1 ≤ ∑ r : Fin 3,if W r i∈C r then 1 else 0 := by
    obtain ⟨r,hr⟩ := touch i
    calc
      1 = (if W r i∈C r then 1 else 0) := by simp [hr]
      _ ≤ _ := single_le_sum (fun j _ => Nat.zero_le (if W j i∈C j then 1 else 0)) (mem_univ r)
  have total : k≤∑ r,frequency (C r) (W r) := by
    calc
      _ = ∑ _i : Fin k,1 := by simp
      _ ≤ ∑ i : Fin k,∑ r : Fin 3,if W r i∈C r then 1 else 0 := sum_le_sum (fun i _ => per i)
      _ = _ := by rw [sum_comm]; simp [frequency]
  by_contra! miss
  have small (r) : 3*frequency (C r) (W r)<k := by simpa [frequent] using miss r
  rw [Fin.sum_univ_three] at total
  have := small 0; have := small 1; have := small 2; omega

/-- Either the block has a matching covering at least one sixth of its
word count in each role, or a proportion at most rho^k in each role hits
every triple of k blocks, allowing arbitrary incoming states at each block. -/
theorem matching_gap (n : ℕ) :
    (∃ S : Finset (Word n 6), Good S ∧ 3^n≤6*S.card) ∨
    ∃ ρ : ℚ,0<ρ ∧ ρ<1 ∧ ∀ k : ℕ,∃ E : Fin 3 → Finset (Fin k → Word n 3),
      (∀ r,((E r).card:ℚ)≤((3:ℚ)^n*ρ)^k) ∧
      ∀ W : Fin 3 → Fin k → Word n 3,
        (∀ i,∃ (e : Fin 2) (w : Word n 6),∀ r,W r i=output r e w) → ∃ r,W r∈E r := by
  classical
  obtain ⟨S,_,gs,cover⟩ := maximal_cover (univ : Finset (Word n 6))
  by_cases big : 3^n≤6*S.card
  · exact Or.inl ⟨_,gs,big⟩
  right
  let B (r : Fin 3) := S.image (output r 0)
  let C (r : Fin 3) := B r ∪ (B r).image (fun w : Word n 3 => Fin.rev ∘ w)
  have card (r) : (C r).card≤2*S.card := by
    have h : (B r).card≤S.card := card_image_le
    exact (card_union_le _ _).trans ((add_le_add h (card_image_le.trans h)).trans_eq (by omega))
  have local_hit (e : Fin 2) (w : Word n 6) : ∃ r,output r e w∈C r := by
    obtain ⟨v,hv,r,eq⟩ := cover w (mem_univ _)
    have b : output r 0 w∈B r := mem_image.mpr ⟨v,hv,eq.symm⟩
    refine ⟨r,?_⟩
    fin_cases e
    · exact mem_union_left _ b
    · have h := mirror r (0:Fin 2) w
      exact mem_union_right _ (mem_image.mpr ⟨_,b,h.symm⟩)
  let q : ℚ := 3^n
  let p : ℚ := (2*S.card)/q
  have qp : 0<q := by dsimp [q]; positivity
  have pp : 0≤p := by dsimp [p]; positivity
  have gap : 3*p<1 := by
    have h : (6:ℚ)*S.card<q := by dsimp [q]; exact_mod_cast (lt_of_not_ge big)
    dsimp [p]; rw [←mul_div_assoc]; apply (div_lt_iff₀ qp).mpr; linarith
  let t := 1+(1-3*p)/4
  have ht : 1<t := by dsimp [t]; linarith
  have tu : t≤5/4 := by dsimp [t]; linarith
  let ρ := (1+p*(t^3-1))/t
  have nonneg : 0≤t^3-1 := by nlinarith only [show (1:ℚ)^3≤t^3 from pow_le_pow_left₀ (by norm_num) ht.le 3]
  have pos : 0<ρ := by dsimp [ρ]; positivity
  have lt : ρ<1 := by
    have h1 : t^2+t+1 ≤ 3+4*(t-1) := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.le) (show 0≤2-t by linarith)]
    have h2 : p*(t^2+t+1)<1 := by
      have a := mul_le_mul_of_nonneg_left h1 pp
      have b := mul_lt_mul_of_pos_right (show p<1 by linarith) (sub_pos.mpr ht)
      dsimp [t] at *; nlinarith only [a,b]
    dsimp [ρ]; apply (div_lt_iff₀ (by linarith)).mpr
    nlinarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr h2)]
  refine ⟨ρ,pos,lt,fun k => ⟨fun r => frequent (C r) k,?_,?_⟩⟩
  · intro r
    have sizes : ((C r).card:ℚ)≤q*p := by
      have h : ((C r).card:ℚ)≤2*S.card := by exact_mod_cast card r
      have e : q*p=2*S.card := by dsimp [p]; field_simp
      rwa [e]
    have wb := frequent_bound (C r) k t ht
    have cardV : (Fintype.card (Word n 3):ℚ)=q := by simp [Word,q]
    rw [cardV] at wb
    have rhs : q+q*p*(t^3-1)=(q*ρ)*t := by dsimp [ρ]; field_simp
    have h := pow_le_pow_left₀ (show 0≤q+(C r).card*(t^3-1) by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_right sizes nonneg) q) k
    rw [rhs,mul_pow] at h
    exact le_of_mul_le_mul_right (wb.trans h) (by positivity : 0<t^k)
  · intro W hw; apply frequent_hit
    intro i; obtain ⟨e,w,eq⟩ := hw i; obtain ⟨r,hr⟩ := local_hit e w
    exact ⟨r,eq r ▸ hr⟩

end Erdos142.RadixPaths
