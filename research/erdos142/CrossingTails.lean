import TernaryRotation

/-! A common exceptional set for crossing triples whose coordinate defects
belong to a prescribed finite family. -/

namespace Erdos142.CrossingRotation
open Finset Erdos142.TernaryRigidity
variable {n : ℕ}

def support (v : Fin n → ℤ) := (univ.filter (fun i => v i≠0)).card
private def sign (j : ℤ) : ℤ := if j<0 then -1 else if j=0 then 0 else 1
private def signedSum (v : Fin n → ℤ) (w : Fin n → Fin 3) := ∑ i, sign (v i)*ternary w i
def carry (x y z : Fin n → Fin 3) := ternary x+ternary z-ternary y-ternary y

private def tail (v : Fin n → ℤ) (e : ℤ) :=
  univ.filter (fun w : Fin n → Fin 3 => (support v:ℤ) ≤ 4*e*signedSum v w)

private def localExp (v e : ℤ) (j : Fin 3) : ℤ :=
  4*e*sign v*((j.val:ℤ)-1)-(if v=0 then 0 else 1)
private def factor (v e : ℤ) (j : Fin 3) : ℚ := (9/8 : ℚ)^localExp v e j

private lemma digit (v e : ℤ) (he : e=1 ∨ e= -1) :
    (∑ j, factor v e j) ≤ 3*(if v≠0 then (24/25:ℚ) else 1) := by
  rcases lt_trichotomy v 0 with neg|rfl|pos
  · rcases he with rfl|rfl <;> norm_num [Fin.sum_univ_three,factor,localExp,sign,neg,neg.ne]
  · rcases he with rfl|rfl <;> norm_num [Fin.sum_univ_three,factor,localExp,sign]
  · rcases he with rfl|rfl <;> norm_num [Fin.sum_univ_three,factor,localExp,sign,pos.ne',not_lt.mpr pos.le]

private lemma prod_exp (f : Fin n → ℤ) (S : Finset (Fin n)) :
    (∏ i ∈ S,(9/8:ℚ)^(f i))=(9/8:ℚ)^(∑ i∈S,f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha,sum_insert ha,ih,zpow_add₀ (by norm_num)]

private lemma supp_sum (v : Fin n → ℤ) : (support v:ℤ) = ∑ i, if v i=0 then 0 else 1 := by
  simp [support,Finset.sum_ite]

private lemma tail_bound (v : Fin n → ℤ) (e : ℤ) (he : e=1 ∨ e= -1) :
    ((tail v e).card:ℚ)≤3^n*(24/25:ℚ)^(support v) := by
  classical
  have point (w) (hw : w∈tail v e) : (1:ℚ)≤∏ i,factor (v i) e (w i) := by
    change _≤∏ i,(9/8:ℚ)^(localExp (v i) e (w i))
    rw [prod_exp]; apply one_le_zpow₀ (by norm_num)
    have h := (mem_filter.mp hw).2
    change (support v:ℤ)≤4*e*signedSum v w at h
    have eq : (∑ i,localExp (v i) e (w i))=4*e*signedSum v w-support v := by
      rw [supp_sum]; simp only [localExp,sum_sub_distrib,signedSum,mul_sum,ternary,mul_assoc]
    rw [eq]; omega
  calc
    _ = ∑ _w ∈ tail v e,(1:ℚ) := by simp
    _ ≤ ∑ w ∈ tail v e,∏ i,factor (v i) e (w i) := sum_le_sum point
    _ ≤ ∑ w : Fin n → Fin 3,∏ i,factor (v i) e (w i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; apply prod_nonneg; intros; unfold factor; positivity)
    _ = ∏ i, ∑ j, factor (v i) e j := (Fintype.prod_sum _).symm
    _ ≤ ∏ i,3*(if v i≠0 then (24/25:ℚ) else 1) :=
      prod_le_prod (by intros; apply sum_nonneg; intros; unfold factor; positivity) (fun i _ => digit _ _ he)
    _ = _ := by rw [prod_mul_distrib,←prod_filter]; simp [support,div_pow]

def denseExceptions (V : Finset (Fin n → ℤ)) (s : ℕ) :=
  (V.filter (fun v => s<support v)).biUnion (fun v => tail v 1 ∪ tail v (-1))

theorem dense_bound (V : Finset (Fin n → ℤ)) (s : ℕ) :
    ((denseExceptions V s).card:ℚ)≤2*V.card*3^n*(24/25:ℚ)^s := by
  classical
  let D := V.filter (fun v => s<support v)
  have each (v) (hv : v∈D) : (((tail v 1 ∪ tail v (-1)).card:ℕ):ℚ)≤2*(3:ℚ)^n*(24/25:ℚ)^s := by
    have un : (((tail v 1 ∪ tail v (-1)).card:ℕ):ℚ)≤(tail v 1).card+(tail v (-1)).card := by
      exact_mod_cast (card_union_le (tail v 1) (tail v (-1)))
    have p := tail_bound v 1 (Or.inl rfl)
    have q := tail_bound v (-1) (Or.inr rfl)
    have t := pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤24/25) (by norm_num : (24/25:ℚ)≤1)
      (mem_filter.mp hv).2.le
    nlinarith only [un,p,q,mul_le_mul_of_nonneg_left t (by positivity : (0:ℚ)≤3^n)]
  have total : ((denseExceptions V s).card:ℚ)≤∑ v∈D,((tail v 1 ∪ tail v (-1)).card:ℚ) := by
    exact_mod_cast (card_biUnion_le (s:=D) (t:=fun v => tail v 1 ∪ tail v (-1)))
  have cnt : (D.card:ℚ)≤V.card := by exact_mod_cast (card_le_card (filter_subset _ _) : D.card≤V.card)
  calc
    _ ≤ ∑ _v∈D,2*(3:ℚ)^n*(24/25:ℚ)^s := total.trans (sum_le_sum each)
    _ = D.card*(2*(3:ℚ)^n*(24/25:ℚ)^s) := by simp
    _ ≤ V.card*(2*(3:ℚ)^n*(24/25:ℚ)^s) := mul_le_mul_of_nonneg_right cnt (by positivity)
    _ = _ := by ring

/-- A common set of words hits every triple with a listed high-support defect. -/
theorem dense_hit (V : Finset (Fin n → ℤ)) (s : ℕ) (x y z : Fin n → Fin 3)
    (member : carry x y z∈V) (large : s<support (carry x y z)) :
    x∈denseExceptions V s ∨ y∈denseExceptions V s ∨ z∈denseExceptions V s := by
  classical
  let v := carry x y z
  have lb : (support v:ℤ) ≤ signedSum v x+signedSum v z-2*signedSum v y := by
    rw [supp_sum]; unfold signedSum; rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_le_sum; intro i _
    have h : v i=ternary x i+ternary z i-ternary y i-ternary y i := rfl
    rcases lt_trichotomy (v i) 0 with neg|eq|pos
    · simp [sign,neg,neg.ne]; omega
    · simp [sign,eq]
    · simp [sign,pos.ne',not_lt.mpr pos.le]; omega
  have upper (w : Fin n → Fin 3) (miss : w∉denseExceptions V s) :
      4*signedSum v w<support v ∧ -4*signedSum v w<support v := by
    have nm : w∉tail v 1 ∪ tail v (-1) := fun bad => miss (mem_biUnion.mpr ⟨v,
      mem_filter.mpr ⟨member,large⟩,bad⟩)
    simpa [tail,not_or] using nm
  by_contra! no
  have X := upper x no.1; have Y := upper y no.2.1; have Z := upper z no.2.2
  omega

end Erdos142.CrossingRotation
