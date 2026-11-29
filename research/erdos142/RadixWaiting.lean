import RadixPaths

/-! A five-digit obstruction for time-homogeneous hidden-state samplers.
If the forced row is a scalar identity transition, placing one exceptional
row among four forced rows gives five paths of identical mass. -/

namespace Erdos142.RadixPaths.Waiting
open Finset

variable {S : Type*} [Fintype S] [DecidableEq S]
abbrev Kernel (S : Type*) := S → Fin 6 → S → ℝ
noncomputable def row (K : Kernel S) (s : S) (j : Fin 6) := ∑ t,K s j t
noncomputable def mass (K : Kernel S) (s : S) : List (Fin 6) → ℝ
  | [] => 1
  | j::v => ∑ t,K s j t*mass K t v

omit [DecidableEq S] in
private lemma nonneg (K : Kernel S) (hp : ∀ s j t,0≤K s j t) (s : S) (v) : 0 ≤ mass K s v := by
  induction v generalizing s with
  | nil => simp [mass]
  | cons j v ih => exact sum_nonneg (fun t _ => mul_nonneg (hp _ _ _) (ih t))

private def record (j k : Fin 6) : Word 5 6 := fun i => if i.val=k.val then j else 5
private theorem rec_eq : ∀ j k, List.ofFn (record j k)=
    (if k=5 then List.replicate 5 5 else List.replicate k.val 5 ++ j :: List.replicate (4-k.val) 5) := by decide
private theorem inject : ∀ j : Fin 6,j≠5 → Function.Injective (record j) := by decide
private theorem role_extreme : ∀ (e : Fin 2) (k : Fin 6) (r : Fin 3) (j : Fin 6),
    (r=0 ∧ j=2 ∨ r=2 ∧ j=0) →
    output r e (record j k)=(fun _ => 0) ∨ output r e (record j k)=(fun _ => 2) := by decide

private lemma record_sum (K : Kernel S)
    (wait : ∀ s t, K s 5 t = if s=t then 1/3 else 0) (s : S) (j : Fin 6) :
    (∑ k,mass K s (List.ofFn (record j k)))=1/243+(5/81)*row K s j := by
  have first (t : S) (v : List (Fin 6)) : mass K t (5::v)=(1/3)*mass K t v := by
    simp [mass,wait,ite_mul]
  have prefix_mass (k : ℕ) (t : S) (v : List (Fin 6)) :
      mass K t (List.replicate k 5 ++ v)=(1/3)^k*mass K t v := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ,List.cons_append,first,ih,pow_succ]; ring
  have constant (k : ℕ) (t : S) : mass K t (List.replicate k 5)=(1/3)^k := by
    simpa [mass] using prefix_mass k t []
  have coeff : ∀ k : Fin 6,k≠5 → (1/3:ℝ)^k.val*(1/3)^(4-k.val)=1/81 := by
    intro k h; fin_cases k <;> norm_num at *
    exact (h rfl).elim
  have each (k : Fin 6) : mass K s (List.ofFn (record j k))=
      (if k=5 then 1/243 else (1/81)*row K s j) := by
    rw [rec_eq]; split_ifs with h
    · rw [constant]; norm_num
    · rw [prefix_mass,mass]; simp_rw [constant]; rw [←sum_mul]; unfold row
      linear_combination (∑ t,K s j t)*(coeff k h)
  simp_rw [each]
  rw [Fin.sum_univ_castSucc]
  have ne : ∀ k : Fin 5,k.castSucc≠(5:Fin 6) := by decide
  simp [ne,show Fin.last 5=(5:Fin 6) by decide]; ring

private lemma six (f : Fin 6 → ℝ) : (∑ j,f j)=f 0+(f 1+(f 2+(f 3+(f 4+f 5)))) := by
  simp [Fin.sum_univ_succ]

omit [DecidableEq S] in
private lemma first_split (K : Kernel S) (p : S → ℝ) (e : S → Fin 2)
    (one : ∑ s,p s=1)
    (neutral : ∀ s,row K s 0+row K s 1+row K s 2=1/3)
    (flip : ∀ s,row K s 3+row K s 4=1/3)
    (centre : ∀ r : Fin 3,r=0 ∨ r=2 →
      (∑ s,p s*(∑ j,if letter r (e s) j=1 then row K s j else 0))=1/3) :
    (∑ s,p s*row K s 0)+(∑ s,p s*row K s 2)=1/6 := by
  have table : ∀ e j,(letter 0 e j=1 ↔ j=1 ∨ j=4) ∧
      (letter 2 e j=1 ↔ j=1 ∨ j=3) := by decide
  have x := centre 0 (Or.inl rfl); have z := centre 2 (Or.inr rfl)
  simp_rw [(table _ _).1,six] at x
  simp_rw [(table _ _).2,six] at z
  norm_num [Fin.ext_iff,mul_add,sum_add_distrib] at x z
  have a := sum_congr (s₁:=univ) rfl (fun s _ => congrArg (p s * ·) (neutral s))
  have b := sum_congr (s₁:=univ) rfl (fun s _ => congrArg (p s * ·) (flip s))
  simp only [mul_add,sum_add_distrib,←sum_mul,one] at a b
  linarith

private lemma extreme_upper (K : Kernel S) (p : S → ℝ) (e : S → Fin 2)
    (hp : ∀ s,0≤p s) (hk : ∀ s j t,0≤K s j t) (one : ∑ s,p s=1)
    (wait : ∀ s t,K s 5 t=if s=t then 1/3 else 0)
    (r : Fin 3) (j : Fin 6) (pair : r=0 ∧ j=2 ∨ r=2 ∧ j=0)
    (words : ∀ v : Word 5 3,
      (∑ s,p s*(∑ w : Word 5 6,if output r (e s) w=v then mass K s (List.ofFn w) else 0))=1/243) :
    1/243+(5/81)*(∑ s,p s*row K s j) ≤ 2/243 := by
  let pay (s : S) (v : Word 5 3) (w : Word 5 6) :=
    if output r (e s) w=v then mass K s (List.ofFn w) else 0
  let f (s : S) (w : Word 5 6) := pay s (fun _ => 0) w+pay s (fun _ => 2) w
  have pos (s v w) : 0≤pay s v w := by unfold pay; split <;> simp [nonneg K hk]
  have jj : j≠5 := by rcases pair with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have cover (s : S) : (∑ k,mass K s (List.ofFn (record j k))) ≤ ∑ w,f s w := by
    calc
      _ ≤ ∑ k,f s (record j k) := by
        apply sum_le_sum; intro k _
        rcases role_extreme (e s) k r j pair with hh|hh
        · exact (le_add_of_nonneg_right (pos s (fun _ => 2) (record j k))).trans_eq
            (by simp [f,pay,hh])
        · exact (le_add_of_nonneg_left (pos s (fun _ => 0) (record j k))).trans_eq
            (by simp [f,pay,hh])
      _ = ∑ w ∈ univ.image (record j), f s w := (sum_image (fun _ _ _ _ h => inject j jj h)).symm
      _ ≤ _ := sum_le_univ_sum_of_nonneg (fun w => add_nonneg (pos s _ w) (pos s _ w))
  have h := sum_le_sum (s:=univ) (fun s _ => mul_le_mul_of_nonneg_left (cover s) (hp s))
  change _ ≤ (∑ s,p s*(∑ w,(pay s (fun _ => 0) w+pay s (fun _ => 2) w))) at h
  have total (v : Word 5 3) : (∑ s,p s*(∑ w,pay s v w))=1/243 := words v
  simp only [record_sum K wait,sum_add_distrib,mul_add,total,
    show ∀ a b : ℝ,a*(5/81*b)=5/81*(a*b) by intros; ring,←mul_sum,←sum_mul,one] at h
  linarith

/-- No time-homogeneous sampler can have uniform endpoint words at ranks one
and five if the forced row has transition matrix one third of the identity
and the middle digit is uniform conditional on every hidden state. -/
theorem obstruction (K : Kernel S) (p : S → ℝ) (e : S → Fin 2)
    (hp : ∀ s,0≤p s) (hk : ∀ s j t,0≤K s j t) (one : ∑ s,p s=1)
    (wait : ∀ s t,K s 5 t=if s=t then 1/3 else 0)
    (neutral : ∀ s,row K s 0+row K s 1+row K s 2=1/3)
    (flip : ∀ s,row K s 3+row K s 4=1/3)
    (centre : ∀ r : Fin 3,r=0 ∨ r=2 →
      (∑ s,p s*(∑ j,if letter r (e s) j=1 then row K s j else 0))=1/3) :
    ¬∀ (r : Fin 3),r=0 ∨ r=2 → ∀ v : Word 5 3,
      (∑ s,p s*(∑ w : Word 5 6,if output r (e s) w=v then mass K s (List.ofFn w) else 0))=1/243 := by
  intro words
  have a := first_split K p e one neutral flip centre
  have b := extreme_upper K p e hp hk one wait 0 2 (Or.inl ⟨rfl,rfl⟩) (words 0 (Or.inl rfl))
  have c := extreme_upper K p e hp hk one wait 2 0 (Or.inr ⟨rfl,rfl⟩) (words 2 (Or.inr rfl))
  linarith

end Erdos142.RadixPaths.Waiting
