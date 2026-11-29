import RadixPathMatching

/-! An explicit binomial lower bound for disjoint crossings of three fixed
base-five grids, obtained by prescribing counts of the three digit actions. -/

namespace Erdos142.RadixPaths
open Finset Erdos142.RadixCrossing
variable {n : ℕ}

private abbrev Mask (n : ℕ) := (_ : Finset (Fin n)) × Finset (Fin n)
private def masks (n a b : ℕ) : Finset (Mask n) :=
  (univ.powersetCard a).sigma (fun S => (univ \ S).powersetCard b)
private def pattern (p : Mask n) : Word n 3 :=
  fun i => if i∈p.1 then 0 else if i∈p.2 then 1 else 2

private lemma parts {a b : ℕ} {p : Mask n} (hp : p∈masks n a b) :
    p.1.card=a ∧ p.2.card=b ∧ Disjoint p.1 p.2 := by
  have hs := mem_powersetCard.mp (mem_sigma.mp hp).1
  have ht := mem_powersetCard.mp (mem_sigma.mp hp).2
  exact ⟨hs.2,ht.2,disjoint_left.mpr (fun i hi ht' => (mem_sdiff.mp (ht.1 ht')).2 hi)⟩

private lemma mask_count (n a b : ℕ) :
    (masks n a b).card=n.choose a*(n-a).choose b := by
  rw [masks,card_sigma]
  have each (S : Finset (Fin n)) (h : S∈univ.powersetCard a) :
      ((univ \ S).powersetCard b).card=(n-a).choose b := by
    simp [card_sdiff_of_subset (subset_univ S),(mem_powersetCard.mp h).2]
  exact (sum_congr rfl each).trans (by simp)

private lemma mask_inj (n a b : ℕ) : Set.InjOn (@pattern n) (masks n a b : Set (Mask n)) := by
  rintro ⟨s,t⟩ hs ⟨u,v⟩ hu eq
  have st := disjoint_left.mp (parts hs).2.2
  have uv := disjoint_left.mp (parts hu).2.2
  have first : s=u := by
    ext i; have h := congrFun eq i
    by_cases x : i∈s <;> by_cases y : i∈u <;> simp_all [pattern] <;> split at h <;> contradiction
  subst u
  have second : t=v := by
    ext i; have h := congrFun eq i
    by_cases x : i∈s
    · exact iff_of_false (st x) (uv x)
    · by_cases y : i∈t <;> by_cases z : i∈v <;> simp_all [pattern]
  subst v; rfl

private lemma pattern_weight {a b : ℕ} {p : Mask n} (hp : p∈masks n a b) :
    weight (pattern p)=3^a*2^b := by
  have part := parts hp
  have loc (i : Fin n) : (pool (pattern p i)).card =
      (if i∈p.1 then 3 else 1)*(if i∈p.2 then 2 else 1) := by
    rw [pool_sizes]
    by_cases h : i∈p.1
    · have k := disjoint_left.mp part.2.2 h; simp [pattern,h,k]
    · by_cases k : i∈p.2 <;> simp [pattern,h,k]
  simp only [weight,loc,prod_mul_distrib,←prod_filter]
  simp [part.1,part.2.1]

theorem type_matching (n a b : ℕ) (bal : 3^a*2^b≤2^n) :
    ∃ S : Finset (Word n 6), n.choose a*(n-a).choose b*(3^a*2^b)≤3*2^n*S.card ∧
      (∀ r,Set.InjOn (@fullWord n r) (S : Set (Word n 6))) ∧
      ∀ w∈S,number (fullWord 0 w)+number (fullWord 2 w)-2*number (fullWord 1 w)=translation n := by
  let T := (masks n a b).image pattern
  have wt (v) (hv : v∈T) : weight v=3^a*2^b := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv; exact pattern_weight hp
  obtain ⟨S,num,inj,eq⟩ := matching_bound T (fun v hv => (wt v hv).le.trans bal)
  refine ⟨S,?_,inj,eq⟩
  have count : T.card=n.choose a*(n-a).choose b :=
    (card_image_of_injOn (mask_inj n a b)).trans (mask_count n a b)
  rw [sum_congr rfl wt] at num
  simpa [count] using num

theorem five_four_three (k : ℕ) :
    ∃ S : Finset (Word (12*k) 6),
      (12*k).choose (5*k)*(7*k).choose (4*k)*3888^k≤3*4096^k*S.card ∧
      (∀ r,Set.InjOn (@fullWord (12*k) r) (S : Set (Word (12*k) 6))) ∧
      ∀ w∈S,number (fullWord 0 w)+number (fullWord 2 w)-2*number (fullWord 1 w)=translation (12*k) := by
  have p : 3^(5*k)*2^(4*k)=3888^k := by rw [pow_mul,pow_mul,←mul_pow]; norm_num
  have q : 2^(12*k)=4096^k := by rw [pow_mul]; norm_num
  have h : 3^(5*k)*2^(4*k)≤2^(12*k) := by rw [p,q]; exact Nat.pow_le_pow_left (by decide) k
  simpa only [show 12*k-5*k=7*k by omega,p,q] using type_matching (12*k) (5*k) (4*k) h

end Erdos142.RadixPaths
