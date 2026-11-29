import RadixCrossing

/-! The six outgoing digit triples at each state of the base-five fibre. -/

namespace Erdos142.RadixPaths
open Finset Erdos142.TernaryRigidity Erdos142.RadixCrossing

abbrev Word (n q : ℕ) := Fin n → Fin q
def kind : Fin 6 → Fin 3 := ![0,0,0,1,1,2]
def tag : Fin 6 → Fin 2 := ![0,0,0,1,1,1]
private def raw (r : Fin 3) : Fin 6 → Fin 3 :=
  (![![0,1,2,0,1,2],![0,0,0,2,2,1],![2,1,0,1,0,2]] : Fin 3 → Fin 6 → Fin 3) r
def letter (r : Fin 3) (e : Fin 2) (j : Fin 6) : Fin 3 :=
  if e=0 then raw r j else Fin.rev (raw r j)
def next (e : Fin 2) (j : Fin 6) := if kind j=1 then Fin.rev e else e

lemma letter_value : ∀ (e : Fin 2) (j : Fin 6),
    ((letter 0 e j).val:ℤ)+(letter 2 e j).val-2*(letter 1 e j).val =
    2+e.val-5*(next e j).val := by decide
private lemma local_end : ∀ (r : Fin 3), r=0 ∨ r=2 → ∀ e j k,
    letter r e j=letter r e k → tag j=tag k → j=k := by decide
private lemma local_mid : ∀ e j k,letter 1 e j=letter 1 e k → kind j=kind k := by decide

def output (r : Fin 3) : {n : ℕ} → Fin 2 → Word n 6 → Word n 3
  | 0, _, _ => Fin.elim0
  | _+1,e,w => Fin.cons (letter r e (w 0)) (output r (next e (w 0)) (fun i => w i.succ))

def finish : {n : ℕ} → Fin 2 → Word n 6 → Fin 2
  | 0,e,_ => e
  | _+1,e,w => finish (next e (w 0)) (fun i => w i.succ)

theorem endpoint_decode {n : ℕ} (r : Fin 3) (hr : r=0 ∨ r=2) (e : Fin 2)
    (u v : Word n 6) (eq : output r e u=output r e v) (labels : ∀ i,tag (u i)=tag (v i)) : u=v := by
  induction n generalizing e with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have head := local_end r hr e _ _ (by simpa [output] using congrFun eq 0) (labels 0)
    have tail : (fun i : Fin n => u i.succ)=(fun i => v i.succ) := by
      apply ih (next e (v 0)) _ _ _ (fun i => labels i.succ)
      funext i; simpa [output,head] using congrFun eq i.succ
    exact funext (Fin.cases head (fun i => congrFun tail i))

theorem middle_decode {n : ℕ} (e : Fin 2) (u v : Word n 6) (eq : output 1 e u=output 1 e v) :
    (kind ∘ u)=(kind ∘ v) := by
  induction n generalizing e with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have head := local_mid e _ _ (by simpa [output] using congrFun eq 0)
    have nx : next e (u 0)=next e (v 0) := by simp [next,head]
    have tail := ih (next e (v 0)) (fun i : Fin n => u i.succ) (fun i => v i.succ)
      (funext fun i => by simpa [output,nx] using congrFun eq i.succ)
    exact funext (Fin.cases head (fun i => congrFun tail i))

def number {n : ℕ} (w : Word n 3) : ℤ := value radix (fun i => (w i).val)
private lemma number_cons {n : ℕ} (j : Fin 3) (w : Word n 3) :
    number (Fin.cons j w)=(j.val:ℤ)+5*number w := by
  simp [number,value,radix,Fin.sum_univ_succ,pow_succ,mul_sum]; ring_nf

theorem path_value {n : ℕ} (w : Word n 6) (e : Fin 2) :
    number (output 0 e w)+number (output 2 e w)-2*number (output 1 e w) =
      translation n+e.val-5^n*(finish e w).val := by
  induction n generalizing e with
  | zero => simp [output,number,value,translation,finish]
  | succ n ih =>
    have tr : translation (n+1)=2+5*translation n := by
      simp [translation,radix,Fin.sum_univ_succ,pow_succ,mul_sum]; ring_nf
      congr 1; rw [sum_mul]; apply sum_congr rfl; intros; ring
    have a := ih (fun i : Fin n => w i.succ) (next e (w 0))
    have b := letter_value e (w 0)
    simp only [output,number_cons,finish,tr,pow_succ]; linarith

def fullWord {n : ℕ} (r : Fin 3) (w : Word n 6) : Word (n+1) 3 :=
  Fin.lastCases (if r=0 then (finish 0 w).castLE (by decide) else 0) (output r 0 w)

theorem actual_crossing {n : ℕ} (w : Word n 6) :
    number (fullWord 0 w)+number (fullWord 2 w)-2*number (fullWord 1 w)=translation n := by
  have endVal (r : Fin 3) : number (fullWord r w)=number (output r 0 w)+
      (if r=0 then ((finish 0 w).val:ℤ) else 0)*5^n := by
    unfold number value; simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    rw [Fin.sum_univ_castSucc (fun i => ((fullWord r w i).val:ℤ)*radix i)]
    by_cases h : r=0 <;> simp [fullWord,h,radix]
  rw [endVal,endVal,endVal]; simp [show (2:Fin 3)≠0 by decide,show (1:Fin 3)≠0 by decide]
  have a := path_value w 0; norm_num at a; linarith

end Erdos142.RadixPaths
