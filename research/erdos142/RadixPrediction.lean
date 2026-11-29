import RadixPaths

/-! Two uniform whole words and the exact hit pattern against an arbitrary
predictor for the third. The predictor may read all earlier endpoint digits. -/

namespace Erdos142.RadixPaths.Prediction
open Finset

abbrev Predictor := List (Fin 3) → Fin 3
private abbrev State := Fin 2 × List (Fin 3)

private def pick (e : Fin 2) (b : Fin 3) (i : Fin 6) : Fin 6 :=
  let t := (if e=0 then b else Fin.rev b).val
  if i.val<2 then (if i.val<t then 1 else 0)
  else if i.val<4 then (if i.val-2<t then 3 else 4) else 5
private def hit (b d : Fin 3) : Fin 2 := if d=b then 1 else 0

private theorem local_full : ∀ e b (r : Fin 3), r=0 ∨ r=1 → ∀ d,
    (∑ i : Fin 6,if letter r e (pick e b i)=d then 1 else 0)=2 := by decide
private theorem local_hits : ∀ e b h,
    (∑ i : Fin 6,if hit b (letter 2 e (pick e b i))=h then 1 else 0)=
    2*(if h=1 then 1 else 2) := by decide
private theorem uniform_hits : ∀ b h,
    (∑ d : Fin 3,if hit b d=h then 1 else 0)=(if h=1 then 1 else 2) := by decide

private def stream {A : Type*} {k q : ℕ} (step : A → Fin k → A) (emit : A → Fin k → Fin q) :
    {n : ℕ} → A → Word n k → Word n q
  | 0,_,_ => Fin.elim0
  | _+1,s,w => Fin.cons (emit s (w 0)) (stream step emit (step s (w 0)) (fun i => w i.succ))

private lemma split {n k : ℕ} (f : Word (n+1) k → ℕ) :
    (∑ w,f w)=∑ j,∑ u : Word n k,f (Fin.cons j u) := by
  let E := Fin.consEquiv (fun _ : Fin (n+1) => Fin k)
  exact (E.sum_comp f).symm.trans (Fintype.sum_prod_type _)

private lemma stream_count {A : Type*} {k q n : ℕ} (step : A → Fin k → A) (emit : A → Fin k → Fin q)
    (freq : Fin q → ℕ) (table : ∀ s d,(∑ i : Fin k,if emit s i=d then 1 else 0)=freq d)
    (s : A) (v : Word n q) :
    (∑ w : Word n k,if stream step emit s w=v then 1 else 0)=∏ i,freq (v i) := by
  induction n generalizing s with
  | zero => simp [Subsingleton.elim (stream step emit s _) v]
  | succ n ih =>
    obtain ⟨d,t,rfl⟩ := Fin.exists_cons v
    rw [split,Fin.prod_univ_succ]
    simp only [stream,Fin.cons_zero,Fin.cons_succ,Fin.cons_inj]
    have per (j : Fin k) : (∑ u : Word n k,
        if emit s j=d ∧ stream step emit (step s j) u=t then 1 else 0) =
        (if emit s j=d then 1 else 0)*(∏ i,freq (t i)) := by
      by_cases h : emit s j=d <;> simp [h,ih]
    simp_rw [per]; rw [←sum_mul,table]

private def chosen (P : Predictor) (s : State) := pick s.1 (P s.2)
private def update (P : Predictor) (s : State) (i : Fin 6) : State :=
  let j := chosen P s i
  (next s.1 j,letter 2 s.1 j :: s.2)

/-- Sample a row path from six equiprobable choices per digit. Histories are
listed most recently observed digit first. -/
def sample (P : Predictor) {n : ℕ} (e : Fin 2) (u : Word n 6) : Word n 6 :=
  stream (update P) (chosen P) (e,[]) u

def observe (P : Predictor) {n : ℕ} (past : List (Fin 3)) (z : Word n 3) : Word n 2 :=
  stream (fun L d => d::L) (fun L d => hit (P L) d) past z

private lemma sampled {n} (P : Predictor) (r : Fin 3) (s : State) (w : Word n 6) :
    output r s.1 (stream (update P) (chosen P) s w)=
      stream (update P) (fun t i => letter r t.1 (chosen P t i)) s w := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change Fin.cons (α := fun _ : Fin (n+1) => Fin 3) _
      (output r (update P s (w 0)).1 (stream (update P) (chosen P) (update P s (w 0)) (fun i => w i.succ))) = _
    rw [ih]; rfl

private lemma observed {n} (P : Predictor) (s : State) (w : Word n 6) :
    observe P s.2 (output 2 s.1 (stream (update P) (chosen P) s w))=
    stream (update P) (fun t i => hit (P t.2) (letter 2 t.1 (chosen P t i))) s w := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change Fin.cons (α := fun _ : Fin (n+1) => Fin 2) _
      (observe P (update P s (w 0)).2 (output 2 (update P s (w 0)).1
        (stream (update P) (chosen P) (update P s (w 0)) (fun i => w i.succ)))) = _
    rw [ih]; rfl

theorem full_marginals {n} (P : Predictor) (e : Fin 2) (r : Fin 3) (hr : r=0 ∨ r=1) (v : Word n 3) :
    (∑ w : Word n 6,if output r e (sample P e w)=v then 1 else 0)=2^n := by
  have eq (w : Word n 6) := sampled P r (e,[]) w
  unfold sample; simp only at eq; simp_rw [eq]
  simpa using stream_count (update P) (fun t i => letter r t.1 (chosen P t i)) (fun _ => 2)
    (fun s d => local_full s.1 (P s.2) r hr d) (e,[]) v

theorem prediction_marginal {n} (P : Predictor) (e : Fin 2) (h : Word n 2) :
    (∑ w : Word n 6,if observe P [] (output 2 e (sample P e w))=h then 1 else 0) =
      2^n*(∑ z : Word n 3,if observe P [] z=h then 1 else 0) := by
  have sampledCount := stream_count (update P) (fun t i => hit (P t.2) (letter 2 t.1 (chosen P t i)))
    (fun d => 2*(if d=1 then 1 else 2)) (fun s d => local_hits s.1 (P s.2) d) (e,[]) h
  have ordinary := stream_count (fun (L : List (Fin 3)) d => d::L) (fun L d => hit (P L) d)
    (fun d => if d=1 then 1 else 2) (fun L d => uniform_hits (P L) d) [] h
  have eq (w : Word n 6) := observed P (e,[]) w
  unfold sample; simp only at eq; simp_rw [eq]
  rw [sampledCount,show (∑ z : Word n 3,if observe P [] z=h then 1 else 0)=_ from ordinary,prod_mul_distrib]
  simp

end Erdos142.RadixPaths.Prediction
