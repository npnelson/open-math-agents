import RadixFiveWindow

/-! Exact simultaneous endpoint digit-sum marginals for the base-five
crossing problem. The middle word conditional on the initial carry is uniform.
Only the last row differs from the reference path. -/

namespace Erdos142.RadixPaths.DigitSum
open Finset

def digit (d : Fin 3) : ℤ := (d.val : ℤ)-1
def total {n : ℕ} (u : Word n 3) : ℤ := ∑ i, digit (u i)

private def append {n q : ℕ} (v : Word n q) (d : Fin q) : Word (n+1) q := Fin.snoc v d
private def front {n q : ℕ} (u : Word (n+1) q) : Word n q := fun i => u i.castSucc
private lemma append_front {n q : ℕ} (u : Word (n+1) q) : append (front u) (u (Fin.last n))=u :=
  Fin.snoc_init_self u
private lemma front_append {n q : ℕ} (v : Word n q) (d) : front (append v d)=v := by
  funext i; simp [append,front]
private lemma last_append {n q : ℕ} (v : Word n q) (d) : append v d (Fin.last n)=d := by simp [append]
private lemma total_append {n : ℕ} (v : Word n 3) (d) : total (append v d)=total v+digit d := by
  simp [total,Fin.sum_univ_castSucc,append]

private lemma append_cons {n q : ℕ} (a : Fin q) (u : Word n q) (b) :
    append (Fin.cons a u : Word (n+1) q) b=Fin.cons a (append u b) :=
  (Fin.cons_snoc_eq_snoc_cons a u b).symm

private lemma output_append {n : ℕ} (r : Fin 3) (e : Fin 2) (u : Word n 6) (j) :
    output r e (append u j)=append (output r e u) (letter r (finish e u) j) ∧
    finish e (append u j)=next (finish e u) j := by
  induction n generalizing e with
  | zero =>
    constructor
    · funext i; fin_cases i; rfl
    · rfl
  | succ n ih =>
    obtain ⟨a,v,rfl⟩ := Fin.exists_cons u
    rw [append_cons]
    obtain ⟨eq1,eq2⟩ := ih (next e a) v
    change Fin.cons (letter r e a) (output r (next e a) (append v j)) =
      append (Fin.cons (letter r e a) (output r (next e a) v)) (letter r (finish (next e a) v) j) ∧ _
    exact ⟨(congrArg (Fin.cons (letter r e a)) eq1).trans (append_cons ..).symm,eq2⟩

private def step (e : Fin 2) (d : Fin 3) : Fin 2 :=
  if d=0 then 1 else if d=2 then 0 else e
private def refRow (e : Fin 2) (d : Fin 3) : Fin 6 :=
  if d=1 then 1 else if (d=0)=(e=0) then 3 else 5

private theorem local_ref : ∀ e d, let j := refRow e d
    next e j=step e d ∧ letter 0 e j=d ∧
    digit (letter 2 e j)=digit d+(step e d).val-e.val := by decide
private theorem mid_inj : ∀ e d a, letter 1 e (refRow e d)=letter 1 e (refRow e a) → d=a := by decide

private def refPath : {n : ℕ} → Fin 2 → Word n 3 → Word n 6
  | 0,_,_ => Fin.elim0
  | _+1,e,v => Fin.cons (refRow e (v 0)) (refPath (step e (v 0)) (fun i => v i.succ))

private lemma ref_sums {n : ℕ} (e : Fin 2) (v : Word n 3) :
    total (output 0 e (refPath e v))=total v ∧
    total (output 2 e (refPath e v))=total v+(finish e (refPath e v)).val-e.val := by
  induction n generalizing e with
  | zero => simp [total,output,finish]
  | succ n ih =>
    have h := ih (step e (v 0)) (fun i => v i.succ)
    simp only [total] at h
    simp only [refPath,output,finish,Fin.cons_zero,Fin.cons_succ,(local_ref e (v 0)).1,
      total,Fin.sum_univ_succ,(local_ref e (v 0)).2.1,(local_ref e (v 0)).2.2]
    constructor <;> linarith [h.1,h.2]

private lemma ref_middle {n : ℕ} (e : Fin 2) :
    Function.Injective (fun v : Word n 3 => output 1 e (refPath e v)) := by
  induction n generalizing e with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro u v eq
    have a := mid_inj e (u 0) (v 0) (by simpa [refPath,output] using congrFun eq 0)
    have t := @ih (step e (v 0)) (fun i => u i.succ) (fun i => v i.succ)
      (funext fun i => by simpa [refPath,output,(local_ref _ _).1,a] using congrFun eq i.succ)
    exact funext (Fin.cases a (fun i => congrFun t i))

private lemma ref_append {n : ℕ} (e : Fin 2) (v : Word n 3) (d) :
    refPath e (append v d)=append (refPath e v) (refRow (finish e (refPath e v)) d) := by
  induction n generalizing e with
  | zero => funext i; fin_cases i; rfl
  | succ n ih =>
    obtain ⟨a,t,rfl⟩ := Fin.exists_cons v
    rw [append_cons]
    change Fin.cons (refRow e a) (refPath (step e a) (append t d)) =
      append (Fin.cons (refRow e a) (refPath (step e a) t)) (refRow (finish (next e (refRow e a)) (refPath (step e a) t)) d)
    rw [(local_ref e a).1,append_cons,ih]

private def lastSign : {n : ℕ} → Word n 3 → Fin 3
  | 0,_ => 1
  | n+1,u => if u (Fin.last n)=1 then lastSign (front u) else u (Fin.last n)
private lemma sign_append {n : ℕ} (u : Word n 3) (d) :
    lastSign (append u d)=(if d=1 then lastSign u else d) := by
  simp [lastSign,last_append,front_append]
private theorem compose_step : ∀ e s d, step (step e s) d=step e (if d=1 then s else d) := by decide
private lemma finish_ref {n : ℕ} (e : Fin 2) (v : Word n 3) :
    finish e (refPath e v)=step e (lastSign v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let u := front v; let d := v (Fin.last n)
    have rep : v=append u d := (append_front v).symm
    rw [rep,ref_append,(output_append 0 _ _ _).2,(local_ref _ _).1,ih,sign_append,compose_step]

/-- s=1 denotes an all-neutral prefix. Otherwise s is its last non-neutral digit. -/
private def mark (e : Fin 2) (s d : Fin 3) : Bool :=
  (d=1 && (if s=1 then e=0 else step e s=e)) || (d=0 && e=1 && s=2)
private def finalRow (e : Fin 2) (s d : Fin 3) : Fin 6 :=
  if mark e s d then
    if d=1 then 0 else 4
  else refRow (step e s) d

private theorem final_mid : ∀ e s d, letter 1 (step e s) (finalRow e s d) =
    letter 1 (step e s) (refRow (step e s) d) := by decide

def path : {n : ℕ} → Fin 2 → Word n 3 → Word n 6
  | 0,e,u => refPath e u
  | n+1,e,u => append (refPath e (front u)) (finalRow e (lastSign (front u)) (u (Fin.last n)))

private lemma path_append {n : ℕ} (e : Fin 2) (u : Word n 3) (d) :
    path e (append u d)=append (refPath e u) (finalRow e (lastSign u) d) := by
  simp [path,front_append,last_append]

theorem uniform_middle (n : ℕ) (e : Fin 2) :
    Function.Bijective (fun u : Word n 3 => output 1 e (path e u)) := by
  have eq (u : Word n 3) : output 1 e (path e u)=output 1 e (refPath e u) := by
    cases n with
    | zero => rfl
    | succ n =>
      rw [←append_front u,path_append,ref_append,(output_append 1 _ _ _).1,(output_append 1 _ _ _).1,
        finish_ref,final_mid]
  exact Finite.injective_iff_bijective.mp (by simpa only [eq] using ref_middle (n:=n) e)

private def offsetX (e : Fin 2) (s d : Fin 3) := digit (letter 0 (step e s) (finalRow e s d))
private def offsetZ (e : Fin 2) (s d : Fin 3) : ℤ :=
  ((step e s).val:ℤ)-e.val+digit (letter 2 (step e s) (finalRow e s d))
private lemma offsets {n : ℕ} (e : Fin 2) (v : Word n 3) (d) :
    total (output 0 e (path e (append v d)))=total v+offsetX e (lastSign v) d ∧
    total (output 2 e (path e (append v d)))=total v+offsetZ e (lastSign v) d := by
  rw [path_append,(output_append 0 _ _ _).1,(output_append 2 _ _ _).1,total_append,total_append,
    (ref_sums e v).1,(ref_sums e v).2,finish_ref]
  constructor
  · rfl
  · unfold offsetZ; ring

private lemma sum_append {n : ℕ} (f : Word (n+1) 3 → ℤ) :
    (∑ w,f w)=∑ v : Word n 3,∑ d : Fin 3,f (append v d) := by
  let E := Fin.snocEquiv (fun _ : Fin (n+1) => Fin 3)
  exact (E.sum_comp f).symm.trans ((Fintype.sum_prod_type _).trans sum_comm)

private def excess (f : ℤ → ℤ) (s : Fin 3) (b : ℤ) :=
  if s=2 then f (b-2)-f (b-1) else if s=0 then f (b+1)-f b else 0

private lemma local_balance (f : ℤ → ℤ) (s : Fin 3) (b : ℤ) :
    (∑ e : Fin 2, ∑ d : Fin 3, (f (b+offsetX e s d)+f (b+offsetZ e s d))) =
      4*(∑ d : Fin 3, f (b+digit d))+excess f s b := by
  fin_cases s <;> simp only [Fin.sum_univ_two,Fin.sum_univ_three]
  · change ((f (b+(-1))+f (b+0))+(f (b+0)+f (b+1))+(f (b+1)+f (b+1)))+((f (b+(-1))+f (b+(-1)))+(f (b+1)+f (b+(-1)))+(f (b+1)+f (b+0))) = 4*(f (b+(-1))+f (b+0)+f (b+1))+(f (b+1)-f b)
    ring_nf
  · change ((f (b+(-1))+f (b+0))+(f (b+(-1))+f (b+1))+(f (b+1)+f (b+1)))+((f (b+(-1))+f (b+(-1)))+(f (b+0)+f (b+0))+(f (b+1)+f (b+0))) = 4*(f (b+(-1))+f (b+0)+f (b+1))+0
    ring_nf
  · change ((f (b+(-1))+f (b+0))+(f (b+(-1))+f (b+1))+(f (b+1)+f (b+1)))+((f (b+0)+f (b+(-2)))+(f (b+0)+f (b+(-1)))+(f (b+1)+f (b+0))) = 4*(f (b+(-1))+f (b+0)+f (b+1))+(f (b-2)-f (b-1))
    ring_nf

private lemma excess_zero (n : ℕ) (f : ℤ → ℤ) :
    (∑ v : Word n 3, excess f (lastSign v) (total v))=0 := by
  induction n with
  | zero => simp [lastSign,excess]
  | succ n ih =>
    rw [sum_append]
    convert ih using 1
    apply sum_congr rfl; intro v _
    simp only [Fin.sum_univ_three,sign_append,total_append]
    have d0 : digit 0 = -1 := rfl
    have d1 : digit 1 = 0 := rfl
    have d2 : digit 2 = 1 := rfl
    norm_num [d0,d1,d2,excess,show (2:Fin 3)≠1 by decide,show (0:Fin 3)≠2 by decide]
    ring_nf

theorem endpoints (n : ℕ) (f : ℤ → ℤ) :
    (∑ e : Fin 2, ∑ u : Word n 3,
      (f (total (output 0 e (path e u)))+f (total (output 2 e (path e u))))) =
      4*(∑ u : Word n 3,f (total u)) := by
  cases n with
  | zero => simp [total,Word]; ring
  | succ n =>
    simp_rw [sum_append,(offsets _ _ _).1,(offsets _ _ _).2,total_append]
    rw [sum_comm]; simp_rw [local_balance]; rw [sum_add_distrib,←mul_sum,excess_zero,add_zero]

theorem displacement (n : ℕ) (e : Fin 2) (u : Word n 3) :
    |total (output 0 e (path e u))-total (output 2 e (path e u))| ≤ 2 := by
  cases n with
  | zero => simp [total]
  | succ n =>
    rw [←append_front u,(offsets _ _ _).1,(offsets _ _ _).2]
    have h : ∀ e s d, |offsetX e s d-offsetZ e s d|≤2 := by decide +kernel
    simpa using h e (lastSign (front u)) (u (Fin.last n))

private def swapRow : Fin 6 → Fin 6 := ![2,1,0,4,3,5]
private theorem swapTable : ∀ (r : Fin 3) e j,
    next e (swapRow j)=next e j ∧ letter r e (swapRow j)=letter (Fin.rev r) e j := by decide

private lemma swap_output {n : ℕ} (r : Fin 3) (e : Fin 2) (w : Word n 6) :
    output r e (swapRow ∘ w)=output (Fin.rev r) e w := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    change Fin.cons (α := fun _ : Fin (n+1) => Fin 3) (letter r e (swapRow (w 0)))
      (output r (next e (swapRow (w 0))) (swapRow ∘ (fun i => w i.succ))) = _
    rw [(swapTable r e (w 0)).1,(swapTable r e (w 0)).2,ih]; rfl

/-- Choose the initial carry, orientation, and input word independently and uniformly. -/
def sample {n : ℕ} (e o : Fin 2) (u : Word n 3) : Word n 6 :=
  if o=0 then path e u else swapRow ∘ path e u

theorem middle_marginal (n : ℕ) (e o : Fin 2) :
    Function.Bijective (fun u : Word n 3 => output 1 e (sample e o u)) := by
  by_cases h : o=0 <;> simpa only [sample,h,if_true,if_false,swap_output,show Fin.rev (1:Fin 3)=1 by decide]
    using uniform_middle n e

/-- Each endpoint separately has precisely the uniform word's digit-sum law.
The factor four accounts for the two independent bits. -/
theorem endpoint_marginal (n : ℕ) (r : Fin 3) (hr : r=0 ∨ r=2) (f : ℤ → ℤ) :
    (∑ e : Fin 2,∑ u : Word n 3,∑ o : Fin 2, f (total (output r e (sample e o u)))) =
      4*∑ u : Word n 3,f (total u) := by
  rcases hr with rfl|rfl <;>
    simp only [Fin.sum_univ_two,sample,if_true,show (1:Fin 2)≠0 by decide,if_false,swap_output,
      show Fin.rev (0:Fin 3)=2 by decide,show Fin.rev (2:Fin 3)=0 by decide] <;>
    simpa only [Fin.sum_univ_two,add_comm] using endpoints n f

private def safe (l h : ℤ) : {n : ℕ} → Fin 2 → ℤ → Word n 6 → Prop
  | 0,_,b,_ => l≤b ∧ b≤h
  | _+1,e,b,w => (l≤b ∧ b≤h) ∧ safe l h (next e (w 0))
    (b+(letter 0 e (w 0)).val-(letter 2 e (w 0)).val) (fun i => w i.succ)

private lemma reference_safe {n} (e : Fin 2) (v : Word n 3) (j : Fin 6) (A l h : ℤ)
    (bnd : ∀ t : Fin 2,l≤A-t.val ∧ A-t.val≤h)
    (lastOK : let t := finish e (refPath e v)
              let b := A-t.val+(letter 0 t j).val-(letter 2 t j).val
              l≤b ∧ b≤h) : safe l h e (A-e.val) (append (refPath e v) j) := by
  induction n generalizing e with
  | zero => exact ⟨bnd e,lastOK⟩
  | succ n ih =>
    obtain ⟨a,u,rfl⟩ := Fin.exists_cons v
    change safe l h e (A-e.val) (append (Fin.cons (refRow e a) (refPath (step e a) u)) j)
    rw [append_cons]
    have dx : A-e.val+(letter 0 e (refRow e a)).val-(letter 2 e (refRow e a)).val=A-(step e a).val := by
      have hh := (local_ref e a).2.2
      rw [(local_ref e a).2.1]; dsimp [digit] at hh; linarith
    refine ⟨bnd e,?_⟩
    change safe l h (next e (refRow e a)) _ (append (refPath (step e a) u) j)
    simp only [Fin.cons_zero]
    rw [(local_ref e a).1,dx]
    exact ih (step e a) u (by simpa only [refPath,finish,Fin.cons_zero,Fin.cons_succ,(local_ref e a).1] using lastOK)

private lemma safe_range {n} (l h b : ℤ) (e : Fin 2) (w : Word n 6) (hs : safe l h e b w) :
    let r := FiveWindow.prefixRange (output 0 e w) (output 2 e w)
    l≤b+r.1 ∧ b+r.2≤h := by
  induction n generalizing e b with
  | zero => simpa [FiveWindow.prefixRange,safe] using hs
  | succ n ih =>
    obtain ⟨hh,ht⟩ := hs
    have q := ih _ _ (fun i => w i.succ) ht
    let v : Word n 6 := fun i => w i.succ
    let t := next e (w 0)
    let R := FiveWindow.prefixRange (output 0 t v) (output 2 t v)
    let d : ℤ := (letter 0 e (w 0)).val-((letter 2 e (w 0)).val:ℤ)
    have tailBound : l≤b+d+R.1 ∧ b+d+R.2≤h := by
      change l≤b+(↑(letter 0 e (w 0)).val-↑(letter 2 e (w 0)).val)+R.1 ∧
        b+(↑(letter 0 e (w 0)).val-↑(letter 2 e (w 0)).val)+R.2≤h
      change l≤b+↑(letter 0 e (w 0)).val-↑(letter 2 e (w 0)).val+R.1 ∧
        b+↑(letter 0 e (w 0)).val-↑(letter 2 e (w 0)).val+R.2≤h at q
      omega
    change l≤b+min 0 (d+R.1) ∧ b+max 0 (d+R.2)≤h
    simp only [min_def,max_def]; split_ifs <;> omega

private lemma path_range (n : ℕ) (e : Fin 2) (u : Word n 3) :
    let r := FiveWindow.prefixRange (output 0 e (path e u)) (output 2 e (path e u))
    r.2-r.1≤2 := by
  cases n with
  | zero => decide +revert
  | succ n =>
    let v := front u
    let d := u (Fin.last n)
    let j := finalRow e (lastSign v) d
    have bnd : ∀ (e t : Fin 2), 2*(e.val:ℤ)-2≤(e.val:ℤ)-t.val ∧ (e.val:ℤ)-t.val≤2*e.val := by decide
    have lastOK : ∀ (e : Fin 2) (s d : Fin 3), let t := step e s
        let j := finalRow e s d
        let b := (e.val:ℤ)-t.val+(letter 0 t j).val-(letter 2 t j).val
        2*(e.val:ℤ)-2≤b ∧ b≤2*e.val := by decide
    have hs := reference_safe e v j (e.val:ℤ) (2*e.val-2) (2*e.val) (bnd e)
      (by simpa only [finish_ref] using lastOK e (lastSign v) d)
    have r := safe_range _ _ _ _ _ hs
    change (FiveWindow.prefixRange (output 0 e (append (refPath e v) j)) (output 2 e (append (refPath e v) j))).2-
      (FiveWindow.prefixRange (output 0 e (append (refPath e v) j)) (output 2 e (append (refPath e v) j))).1≤2
    dsimp only at r; omega

private lemma reverse_range {n} (x z : Word n 3) :
    FiveWindow.prefixRange z x = (-(FiveWindow.prefixRange x z).2,-(FiveWindow.prefixRange x z).1) := by
  induction n with
  | zero => simp [FiveWindow.prefixRange]
  | succ n ih =>
    simp only [FiveWindow.prefixRange,ih (fun i => x i.succ) (fun i => z i.succ)]
    apply Prod.ext <;> dsimp only <;> omega

/-- Every subinterval simultaneously has endpoint digit-sum difference at most two. -/
theorem all_intervals (n : ℕ) (e o : Fin 2) (u : Word n 3) :
    FiveWindow.excursion e (sample e o u)=0 := by
  have h := path_range n e u
  dsimp only at h
  by_cases h₀ : o=0
  · simp only [FiveWindow.excursion,sample,h₀,if_true]
    split <;> omega
  · simp only [FiveWindow.excursion,sample,h₀,if_false,swap_output,show Fin.rev (0:Fin 3)=2 by decide,show Fin.rev (2:Fin 3)=0 by decide,
      reverse_range (output 0 e (path e u)) (output 2 e (path e u))]
    split <;> omega

end Erdos142.RadixPaths.DigitSum
