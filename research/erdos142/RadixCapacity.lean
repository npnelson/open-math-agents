import RadixMatchingGap
import RadixPathRecovery
import Mathlib.Analysis.Subadditive

/-! The ordinary crossing matching number has an exponential growth rate.
The free terminal carry does not cost a digit when concatenating matchings. -/

namespace Erdos142.RadixPaths.Capacity
open Finset Filter Topology Erdos142.RadixCrossing

private def join {q k : ℕ} : {n : ℕ} → Word n q → Word k q → Word (k+n) q
  | 0, _, v => v
  | _+1, u, v => Fin.cons (u 0) (join (fun i => u i.succ) v)

private lemma join_eq {n k q : ℕ} (u a : Word n q) (v b : Word k q) :
    join u v = join a b → u=a ∧ v=b := by
  induction n with
  | zero => exact fun h => ⟨Subsingleton.elim _ _,h⟩
  | succ n ih =>
    intro h
    have head := congrFun h 0
    have tail := ih (fun i => u i.succ) (fun i => a i.succ)
      (funext fun i => by simpa [join] using congrFun h i.succ)
    exact ⟨funext (Fin.cases (by simpa [join] using head) (fun i => congrFun tail.1 i)),tail.2⟩

private lemma output_join {n k : ℕ} (r : Fin 3) (e : Fin 2) (u : Word n 6) (v : Word k 6) :
    output r e (join u v)=join (output r e u) (output r (finish e u) v) := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => simp [join,output,finish,ih]

private lemma good_state {n : ℕ} {S : Finset (Word n 6)} (h : Good S) (e : Fin 2) :
    ∀ r, Set.InjOn (output r e) (S : Set (Word n 6)) := by
  intro r u hu v hv eq
  apply h r hu hv
  fin_cases e
  · exact eq
  · have a := mirror r 0 u; have b := mirror r 0 v
    have c : Fin.rev ∘ output r 0 u = Fin.rev ∘ output r 0 v := a.symm.trans (eq.trans b)
    exact funext fun i => Fin.rev_injective (congrFun c i)

private lemma maximizing (n : ℕ) :
    ∃ S : Finset (Word n 6), Good S ∧ ∀ T : Finset (Word n 6), Good T → T.card ≤ S.card := by
  classical
  let F := (univ : Finset (Word n 6)).powerset.filter Good
  have empty : ∅ ∈ F := by simp [F,Good,Set.injOn_empty]
  obtain ⟨S,h,maxi⟩ := F.exists_max_image card ⟨_,empty⟩
  exact ⟨S,(mem_filter.mp h).2,fun T hT => maxi T (by simp [F,hT])⟩

noncomputable def best (n : ℕ) := (maximizing n).choose
noncomputable def lowMax (n : ℕ) := (best n).card

private lemma best_good (n : ℕ) : Good (best n) := (maximizing n).choose_spec.1
private lemma optimal {n : ℕ} {S : Finset (Word n 6)} (h : Good S) : S.card ≤ lowMax n :=
  (maximizing n).choose_spec.2 S h

private lemma sizes (n : ℕ) : 0 < lowMax n ∧ lowMax n ≤ 3^n := by
  classical
  have one : Good ({fun _ => 0} : Finset (Word n 6)) := fun _ => by simp
  have bound := card_le_card_of_injOn (s := best n) (t := univ) (output 0 0)
    (fun _ _ => mem_univ _) (best_good n 0)
  exact ⟨by simpa [Nat.succ_le_iff] using optimal one, by simpa [Word,lowMax] using bound⟩

theorem supermultiplicative (n k : ℕ) : lowMax n * lowMax k ≤ lowMax (k+n) := by
  classical
  let J (p : Word n 6 × Word k 6) := join p.1 p.2
  have inj : Function.Injective J := by
    rintro ⟨u,v⟩ ⟨a,b⟩ h; obtain ⟨rfl,rfl⟩ := join_eq u a v b h; rfl
  let S := ((best n) ×ˢ (best k)).image J
  have good : Good S := by
    intro r w hw z hz eq
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨uS,vS⟩ := mem_product.mp hu
    obtain ⟨aS,bS⟩ := mem_product.mp ha
    simp only [J,output_join] at eq
    obtain ⟨left,right⟩ := join_eq _ _ _ _ eq
    obtain rfl := best_good n r uS aS left
    obtain rfl := good_state (best_good k) (finish 0 u) r vS bS right
    rfl
  simpa [S,card_image_of_injective _ inj,lowMax] using optimal good

/-- The limiting logarithmic rate of the matching of lower digit words. -/
theorem log_rate : ∃ L : ℝ, Tendsto (fun n : ℕ => Real.log (lowMax n) / n) atTop (𝓝 L) := by
  let u (n : ℕ) := -Real.log (lowMax n)
  have pos (n : ℕ) : 0 < (lowMax n : ℝ) := by exact_mod_cast (sizes n).1
  have sub : Subadditive u := by
    intro m n
    have h : (lowMax n : ℝ) * lowMax m ≤ lowMax (m+n) := by exact_mod_cast supermultiplicative n m
    have logh := Real.log_le_log (mul_pos (pos n) (pos m)) h
    rw [Real.log_mul (pos n).ne' (pos m).ne'] at logh
    dsimp [u]; linarith
  have bounded : BddBelow (Set.range fun n : ℕ => u n / n) := by
    refine ⟨-Real.log 3,?_⟩; rintro _ ⟨n,rfl⟩
    cases n with
    | zero => simp [Real.log_nonneg]
    | succ n =>
      have h : (lowMax (n+1) : ℝ) ≤ (3:ℝ)^(n+1) := by exact_mod_cast (sizes (n+1)).2
      have lh := Real.log_le_log (pos _) h
      rw [Real.log_pow] at lh; dsimp [u]
      apply (le_div_iff₀ (by positivity)).mpr; linarith
  refine ⟨-sub.lim,?_⟩
  have t := (sub.tendsto_lim bounded).neg
  convert t using 1
  ext n; simp [u,neg_div]

abbrev Triple (n : ℕ) := Fin 3 → Word (n+1) 3

def Feasible {n : ℕ} (S : Finset (Triple n)) : Prop :=
  (∀ w ∈ S, number (w 0)+number (w 2)-2*number (w 1)=translation n) ∧
  ∀ r : Fin 3, Set.InjOn (fun w : Triple n => w r) (S : Set (Triple n))

private lemma max_full (n : ℕ) : ∃ S : Finset (Triple n), Feasible S ∧
    ∀ T : Finset (Triple n), Feasible T → T.card ≤ S.card := by
  classical
  let F := (univ : Finset (Triple n)).powerset.filter Feasible
  have empty : ∅ ∈ F := by simp [F,Feasible,Set.injOn_empty]
  obtain ⟨S,h,maxi⟩ := F.exists_max_image card ⟨_,empty⟩
  exact ⟨S,(mem_filter.mp h).2,fun T hT => maxi T (by simp [F,hT])⟩

noncomputable def fullMax (n : ℕ) := (max_full n).choose.card

/-- Keeping or discarding the top digit changes the packing number by at most
a constant factor. Every full solution is included, with arbitrary top digits. -/
theorem compare (n : ℕ) : lowMax n ≤ fullMax n ∧ fullMax n ≤ 9 * lowMax n := by
  classical
  let pack (w : Word n 6) (r : Fin 3) := fullWord r w
  have distinct (r : Fin 3) : Set.InjOn (fun w => pack w r) (best n : Set (Word n 6)) := by
    intro u hu v hv eq; apply best_good n r hu hv
    exact funext fun i => by simpa [pack,fullWord] using congrFun eq i.castSucc
  have inj : Set.InjOn pack (best n : Set (Word n 6)) :=
    fun _ hu _ hv eq => distinct 0 hu hv (congrFun eq 0)
  have good : Feasible ((best n).image pack) := by
    constructor
    · intro w hw; obtain ⟨u,_,rfl⟩ := mem_image.mp hw; exact actual_crossing u
    · intro r w hw z hz eq
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hw; obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact congrArg pack (distinct r hu hv eq)
  refine ⟨by simpa [lowMax,fullMax,card_image_of_injOn inj] using (max_full n).choose_spec.2 _ good,?_⟩
  let T := (max_full n).choose
  have ht : Feasible T := (max_full n).choose_spec.1
  obtain ⟨S,_,gs,touch⟩ := maximal_cover (univ : Finset (Word n 6))
  have code (w : T) : ∃ r : Fin 3, ∃ v : S,
      output r 0 v.val = fun i : Fin n => w.val r i.castSucc := by
    obtain ⟨u,h0,h1,h2⟩ := recover_low _ _ _ (ht.1 _ w.property)
    obtain ⟨v,hv,r,eq⟩ := touch u (mem_univ _)
    refine ⟨r,⟨v,hv⟩,eq.symm.trans ?_⟩; fin_cases r <;> assumption
  choose role source heq using code
  let encode (w : T) : (Fin 3 × S) × Fin 3 :=
    ((role w,source w),w.val (role w) (Fin.last n))
  have cinj : Function.Injective encode := by
    intro w z eq
    have rr : role w=role z := congrArg (fun p => p.1.1) eq
    have ss : source w=source z := congrArg (fun p => p.1.2) eq
    have top : w.val (role w) (Fin.last n)=z.val (role z) (Fin.last n) := congrArg Prod.snd eq
    have lo := (heq w).symm
    rw [rr,ss,heq z] at lo
    apply Subtype.ext
    apply ht.2 (role z) w.property z.property
    funext i
    exact Fin.lastCases (by simpa [rr] using top) (fun j => by simpa [rr] using congrFun lo j) i
  have bound := Fintype.card_le_of_injective encode cinj
  have sz := optimal gs
  change T.card ≤ 9 * lowMax n
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at bound
  omega

/-- Existence of the exponential rate for the full crossing relation. -/
theorem full_log_rate : ∃ L : ℝ, Tendsto (fun n : ℕ => Real.log (fullMax n) / n) atTop (𝓝 L) := by
  obtain ⟨L,hL⟩ := log_rate
  refine ⟨L,?_⟩
  have small : Tendsto (fun n : ℕ => Real.log 9 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hL (by simpa using hL.add small)
  · intro n
    exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (sizes n).1)
      (by exact_mod_cast (compare n).1)) (by positivity)
  · intro n
    have pos : 0 < fullMax n := (sizes n).1.trans_le (compare n).1
    have h : (fullMax n : ℝ) ≤ 9 * (lowMax n:ℝ) := by exact_mod_cast (compare n).2
    have a := Real.log_le_log (by exact_mod_cast pos) h
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (sizes n).1.ne')] at a
    change _ ≤ Real.log (lowMax n)/(n:ℝ) + Real.log 9/(n:ℝ)
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end Erdos142.RadixPaths.Capacity
