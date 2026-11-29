import RadixPaths

/-! Matchings in the base-five crossing fibre after restricting the middle
word to an explicit family of digit patterns. -/

namespace Erdos142.RadixPaths
open Finset Erdos142.RadixCrossing
variable {n : ℕ}

def pool (c : Fin 3) : Finset (Fin 6) := univ.filter (fun j => kind j=c)
def weight (v : Word n 3) : ℕ := ∏ i,(pool (v i)).card

theorem pool_sizes : ∀ c : Fin 3,(pool c).card=(![3,2,1] : Fin 3 → ℕ) c := by decide

private def allowed (T : Finset (Word n 3)) := univ.filter (fun w : Word n 6 => kind ∘ w∈T)

private lemma fibre_size (v : Word n 3) :
    (univ.filter (fun w : Word n 6 => kind ∘ w=v)).card=weight v := by
  have h : univ.filter (fun w : Word n 6 => kind ∘ w=v) = Fintype.piFinset (fun i => pool (v i)) := by
    ext w; simp [Fintype.mem_piFinset,pool,funext_iff]
  rw [h,Fintype.card_piFinset]; rfl

private lemma total_size (T : Finset (Word n 3)) : (allowed T).card=∑ v∈T,weight v := by
  unfold allowed
  rw [←sum_card_fiberwise_eq_card_filter (univ : Finset (Word n 6)) T (fun w => kind ∘ w)]
  exact sum_congr rfl (fun v _ => fibre_size v)

private def star (T : Finset (Word n 3)) (r : Fin 3) (v : Word n 6) :=
  (allowed T).filter (fun w => output r 0 w=output r 0 v)

private lemma star_bound (T : Finset (Word n 3)) (hT : ∀ v∈T,weight v≤2^n)
    (r : Fin 3) (v : Word n 6) (hv : v∈allowed T) : (star T r v).card≤2^n := by
  by_cases mid : r=1
  · subst r
    apply (card_le_card (t:=univ.filter (fun w : Word n 6 => kind ∘ w=kind ∘ v)) ?_).trans
      ((fibre_size _).le.trans (hT _ (mem_filter.mp hv).2))
    intro w hw; exact mem_filter.mpr ⟨mem_univ _,middle_decode 0 w v (mem_filter.mp hw).2⟩
  · have endpt : r=0 ∨ r=2 := by have := r.isLt; omega
    let tags (w : Word n 6) := tag ∘ w
    have inj : Set.InjOn tags (star T r v : Set _) := by
      intro w hw z hz eq
      exact endpoint_decode r endpt 0 w z ((mem_filter.mp hw).2.trans (mem_filter.mp hz).2.symm) (congrFun eq)
    simpa using card_le_card_of_injOn (s:=star T r v) (t:=univ) tags (fun _ _ => mem_univ _) inj

def Good (s : Finset (Word n 6)) := ∀ r,Set.InjOn (@output r n 0) (s : Set (Word n 6))

theorem maximal_cover (E : Finset (Word n 6)) :
    ∃ S ⊆ E, Good S ∧ ∀ w∈E, ∃ v∈S,∃ r,output r 0 w=output r 0 v := by
  classical
  let fam := E.powerset.filter Good
  have empty : ∅∈fam := by simp [fam,Good,Set.injOn_empty]
  obtain ⟨S,hs,maxi⟩ := fam.exists_max_image Finset.card ⟨_,empty⟩
  have subset := mem_powerset.mp (mem_filter.mp hs).1
  have gs : Good S := (mem_filter.mp hs).2
  refine ⟨S,subset,gs,?_⟩
  intro w wh
  by_contra miss
  have dis (v) (hv : v∈S) (r : Fin 3) : output r 0 w≠output r 0 v := by
    intro eq; exact miss ⟨v,hv,r,eq⟩
  have fresh : w∉S := fun h => dis w h 0 rfl
  have ins : insert w S∈fam := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset wh subset),?_⟩
    intro r x hx y hy eq
    rcases mem_insert.mp hx with xw|xs
    · subst x
      rcases mem_insert.mp hy with yw|ys
      · exact yw.symm
      · exact (dis y ys r eq).elim
    · rcases mem_insert.mp hy with yw|ys
      · subst y; exact (dis x xs r eq.symm).elim
      · exact gs r xs ys eq
  have m := maxi _ ins; rw [card_insert_of_notMem fresh] at m; omega

/-- All selected edges are actual crossings, and their point maps in each
chart are injective. T refers only to the three digit actions of a path. -/
theorem matching_bound (T : Finset (Word n 3)) (hT : ∀ v∈T,weight v≤2^n) :
    ∃ S : Finset (Word n 6), (∑ v∈T,weight v)≤3*2^n*S.card ∧
      (∀ r,Set.InjOn (@fullWord n r) (S : Set (Word n 6))) ∧
      ∀ w∈S,number (fullWord 0 w)+number (fullWord 2 w)-2*number (fullWord 1 w)=translation n := by
  classical
  obtain ⟨S,subset,gs,touch⟩ := maximal_cover (allowed T)
  let around (v : Word n 6) := univ.biUnion (fun r : Fin 3 => star T r v)
  have covers : allowed T ⊆ S.biUnion around := by
    intro w hw; obtain ⟨v,hv,r,eq⟩ := touch w hw
    exact mem_biUnion.mpr ⟨v,hv,mem_biUnion.mpr ⟨r,mem_univ _,mem_filter.mpr ⟨hw,eq⟩⟩⟩
  have cost (v) (hv : v∈S) : (around v).card≤3*2^n := by
    exact (card_biUnion_le).trans ((sum_le_sum (fun r _ => star_bound T hT r v (subset hv))).trans_eq (by simp))
  refine ⟨S,?_,?_,fun w _ => actual_crossing w⟩
  · rw [←total_size]
    exact (card_le_card covers).trans (card_biUnion_le.trans ((sum_le_sum cost).trans_eq (by simp [mul_comm])))
  · intro r u hu v hv eq
    apply gs r hu hv
    funext i; simpa [fullWord] using congrFun eq i.castSucc

end Erdos142.RadixPaths
