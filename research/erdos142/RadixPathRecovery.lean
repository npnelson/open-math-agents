import RadixPaths

/-! Recover the carry path of every solution of the integer midpoint equation. -/

namespace Erdos142.RadixPaths
open Finset Erdos142.TernaryRigidity Erdos142.RadixCrossing

private lemma find_letter : ∀ (e : Fin 2) (x y z : Fin 3),
    (5:ℤ)∣2+e.val-(x.val+z.val-2*(y.val:ℤ)) →
    ∃ j : Fin 6,letter 0 e j=x ∧ letter 1 e j=y ∧ letter 2 e j=z := by decide

private lemma split_num {n : ℕ} (v : Word (n+1) 3) :
    number v=(v 0).val+5*number (fun i : Fin n => v i.succ) := by
  simp [number,value,radix,Fin.sum_univ_succ,pow_succ,mul_sum]; ring_nf

theorem recover {n : ℕ} (e : Fin 2) (x y z : Word n 3) (q : ℤ)
    (eq : number x+number z-2*number y=translation n+e.val-5^n*q) :
    ∃ w : Word n 6, output 0 e w=x ∧ output 1 e w=y ∧ output 2 e w=z ∧ ((finish e w).val:ℤ)=q := by
  induction n generalizing e with
  | zero =>
    refine ⟨Fin.elim0,Subsingleton.elim _ _,Subsingleton.elim _ _,Subsingleton.elim _ _,?_⟩
    simp [number,value,translation] at eq; simp [finish]; omega
  | succ n ih =>
    let X (i : Fin n) := x i.succ; let Y (i : Fin n) := y i.succ; let Z (i : Fin n) := z i.succ
    have tr : translation (n+1)=2+5*translation n := by
      simp [translation,radix,Fin.sum_univ_succ,pow_succ,mul_sum]; ring_nf
      congr 1; rw [sum_mul]; apply sum_congr rfl; intros; ring
    rw [split_num x,split_num y,split_num z,tr,pow_succ] at eq
    change (x 0).val+5*number X+((z 0).val+5*number Z)-2*((y 0).val+5*number Y)=_ at eq
    have dv : (5:ℤ)∣2+e.val-((x 0).val+(z 0).val-2*((y 0).val:ℤ)) :=
      ⟨number X+number Z-2*number Y-translation n+5^n*q,by linarith⟩
    obtain ⟨j,jx,jy,jz⟩ := find_letter e _ _ _ dv
    have digit : ((x 0).val:ℤ)+(z 0).val-2*(y 0).val=2+e.val-5*(next e j).val := by
      rw [←jx,←jy,←jz]; exact letter_value e j
    obtain ⟨w,hx,hy,hz,hq⟩ := ih (next e j) X Y Z (by linarith)
    refine ⟨Fin.cons j w,?_,?_,?_,?_⟩
    · funext i; refine Fin.cases ?_ (fun k => ?_) i
      · simpa [output] using jx
      · simpa [output,X] using congrFun hx k
    · funext i; refine Fin.cases ?_ (fun k => ?_) i
      · simpa [output] using jy
      · simpa [output,Y] using congrFun hy k
    · funext i; refine Fin.cases ?_ (fun k => ?_) i
      · simpa [output] using jz
      · simpa [output,Z] using congrFun hz k
    · simpa [finish] using hq

theorem recover_low {n : ℕ} (x y z : Word (n+1) 3)
    (eq : number x+number z-2*number y=translation n) :
    ∃ w : Word n 6,output 0 0 w=(fun i => x i.castSucc) ∧
      output 1 0 w=(fun i => y i.castSucc) ∧ output 2 0 w=(fun i => z i.castSucc) := by
  have expand (v : Word (n+1) 3) :
      number v=number (fun i : Fin n => v i.castSucc)+((v (Fin.last n)).val:ℤ)*5^n := by
    simp [number,value,radix,Fin.sum_univ_castSucc]
  rw [expand x,expand y,expand z] at eq
  let q := ((x (Fin.last n)).val:ℤ)+(z (Fin.last n)).val-2*(y (Fin.last n)).val
  obtain ⟨w,wx,wy,wz,_⟩ := recover (n:=n) 0 (fun i => x i.castSucc) (fun i => y i.castSucc)
    (fun i => z i.castSucc) q (by dsimp [q]; linarith)
  exact ⟨w,wx,wy,wz⟩

private def runList (r : Fin 3) (e : Fin 2) : List (Fin 6) → List (Fin 3)
  | [] => []
  | j::w => letter r e j :: runList r (next e j) w

private lemma as_list {n : ℕ} (w : Word n 6) (r : Fin 3) (e : Fin 2) :
    List.ofFn (output r e w)=runList r e (List.ofFn w) := by
  induction n generalizing e with
  | zero => simp [runList]
  | succ n ih =>
    simp [List.ofFn_succ,output,runList,ih]

private lemma run_take (len : ℕ) (W : List (Fin 6)) (e : Fin 2) (r : Fin 3) :
    (runList r e W).take len=runList r e (W.take len) := by
  induction len generalizing W e with
  | zero => simp [runList]
  | succ len ih => cases W <;> simp [runList,ih]

private lemma run_drop (off : ℕ) (W : List (Fin 6)) (e : Fin 2) :
    ∃ e',∀ r,(runList r e W).drop off=runList r e' (W.drop off) := by
  induction off generalizing W e with
  | zero => exact ⟨e,by simp⟩
  | succ off ih =>
    cases W with
    | nil => exact ⟨e,by simp [runList]⟩
    | cons j W => simpa [runList] using ih W (next e j)

/-- Each consecutive window, including a window not starting at the least
significant digit, belongs to the same two-state block relation. -/
theorem window {n len : ℕ} (w : Word n 6) (e : Fin 2) (off : ℕ) (bound : off+len≤n) :
    ∃ (e' : Fin 2) (v : Word len 6),∀ r,
      ((List.ofFn (output r e w)).drop off).take len=List.ofFn (output r e' v) := by
  let block := ((List.ofFn w).drop off).take len
  have size : block.length=len := by simp [block]; omega
  let v (i : Fin len) := block[i.val]'(by rw [size]; exact i.isLt)
  have identified : List.ofFn v=block := by
    apply List.ext_getElem
    · simp [size]
    · intro i hi hj; simp [v]
  obtain ⟨e',h⟩ := run_drop off (List.ofFn w) e
  exact ⟨e',v,fun r => by rw [as_list,h,run_take,as_list,identified]⟩

end Erdos142.RadixPaths
