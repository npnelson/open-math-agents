import FlatScales
import Mathlib

/-! Upper and lower occupancy of progressions in an exact interval extremizer.
The error is the total loss from partitioning at one finer length. -/

namespace Erdos142.FlatScales

open Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- Number of selected points in a, a+d, ..., a+(n-1)d. -/
def hits (A : Finset ℕ) (a d n : ℕ) : ℕ := ∑ j ∈ range n, if a+j*d ∈ A then 1 else 0

private lemma hits_add (A : Finset ℕ) (a d u v : ℕ) :
    hits A a d (u+v) = hits A a d u + hits A (a+u*d) d v := by
  simp only [hits,sum_range_add,Nat.add_mul,Nat.add_assoc]

private lemma hits_partition (A : Finset ℕ) (a d n : ℕ) :
    (∑ i ∈ range d, hits A (a+i) d n) = hits A a 1 (n*d) := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    rw [Nat.succ_mul,hits_add]
    calc
      _ = (∑ i ∈ range d, hits A (a+i) d n) + ∑ i ∈ range d,
          (if a+i+n*d ∈ A then 1 else 0) := by simp only [hits,sum_range_succ,sum_add_distrib]
      _ = _ := by rw [ih]; simp [hits,Nat.add_right_comm]

private lemma full_hits {A : Finset ℕ} {N : ℕ} (inside : A ⊆ Icc 1 N) :
    hits A 1 1 N = A.card := by
  let U := (range N).filter (fun x => 1+x ∈ A)
  have mapped : U.image Nat.succ = A := by
    ext z
    constructor
    · rintro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      simpa [Nat.add_comm] using (mem_filter.mp hx).2
    · intro hz
      have zbd := mem_Icc.mp (inside hz)
      obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [Nat.add_comm] using hz⟩,rfl⟩
  have hcard := congrArg Finset.card mapped
  simpa only [hits,U,mul_one,card_image_of_injective _ Nat.succ_injective,card_filter] using hcard

theorem hits_le {A : Finset ℕ} {k a d n : ℕ} (hk : 1 < k) (hd : 0 < d)
    (free : (A : Set ℕ).IsAPOfLengthFree k) : hits A a d n ≤ r k n := by
  let U := (range n).filter (fun j => a+j*d ∈ A)
  let B := U.image Nat.succ
  have sub : B ⊆ Icc 1 n := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have bd := mem_range.mp (mem_filter.mp hy).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have bf : (B : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨x,t,ht,ap⟩
    have hx : 1 ≤ x := (mem_Icc.mp (sub (by simpa using ap 0 (by omega)))).1
    apply (apFree_iff hk).mp free ⟨a+(x-1)*d,t*d,Nat.mul_pos ht hd,?_⟩
    intro i hi
    obtain ⟨y,hy,eq⟩ := mem_image.mp (ap i hi)
    have ey : y = x-1+i*t := by omega
    have mem := (mem_filter.mp hy).2
    change a+y*d ∈ A at mem
    change _ ∈ A
    convert mem using 1
    rw [ey]; ring
  simpa only [hits,B,U,card_image_of_injective _ Nat.succ_injective,card_filter] using card_le_r sub bf

private lemma rounded_r {k n m : ℕ} (hk : 1 < k) (hm : 0 < m) :
    m*r k n ≤ (n+m)*r k m := by
  have eq := Nat.div_add_mod n m
  have hi : n ≤ (n/m+1)*m := by
    have rem := Nat.mod_lt n hm
    rw [Nat.add_mul,one_mul,Nat.mul_comm (n/m) m]
    omega
  have cap := (r_mono hk hi).trans (r_mul_le hk m (n/m+1))
  have tile : m*(n/m+1) ≤ n+m := by rw [Nat.mul_add,Nat.mul_one]; omega
  calc
    _ ≤ m*((n/m+1)*r k m) := Nat.mul_le_mul_left _ cap
    _ = (m*(n/m+1))*r k m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ tile

private lemma rounded {A : Finset ℕ} {k a d n m : ℕ} (hk : 1 < k) (hd : 0 < d)
    (hm : 0 < m) (free : (A : Set ℕ).IsAPOfLengthFree k) :
    m*hits A a d n ≤ (n+m)*r k m :=
  (Nat.mul_le_mul_left m (hits_le hk hd free)).trans (rounded_r hk hm)

/-- q=d*t fine tiles cover the interval at stride d. The tested progression
starts after u points in residue i+1 and has arbitrary length l. The exact
lower estimate pays for the two partially intersected tiles. -/
theorem progression_discrepancy {A : Finset ℕ} {k d t m : ℕ}
    (hk : 1 < k) (hd : 0 < d) (hm : 0 < m) (inside : A ⊆ Icc 1 ((d*t)*m))
    (free : (A : Set ℕ).IsAPOfLengthFree k) (i u l : ℕ) (hi : i < d) (fit : u+l ≤ t*m) :
    let H := hits A (1+i+u*d) d l
    m*H ≤ (l+m)*r k m ∧
      l*r k m + m*A.card ≤ m*H + ((d*t)*m+2*m)*r k m := by
  refine ⟨rounded hk hd hm free,?_⟩
  let n := t*m
  let R := r k m
  let cnt (j : ℕ) := hits A (1+j) d n
  have total : (∑ j ∈ range d, cnt j) = A.card := by
    change (∑ j ∈ range d, hits A (1+j) d n) = _
    rw [hits_partition,full_hits]
    convert inside using 2; dsimp [n]; ring
  have cap (j : ℕ) : cnt j ≤ t*R := (hits_le hk hd free).trans (r_mul_le hk m t)
  have others : (∑ j ∈ (range d).erase i, cnt j) ≤ (d-1)*(t*R) := by
    calc
      _ ≤ ∑ _j ∈ (range d).erase i, t*R := sum_le_sum (fun j _ => cap j)
      _ = _ := by simp [card_erase_of_mem (mem_range.mpr hi)]
  have all := sum_erase_add (range d) cnt (mem_range.mpr hi)
  rw [total] at all
  let v := n-(u+l)
  have lengths : n=u+l+v := by dsimp [v,n] at *; omega
  have split : cnt i = hits A (1+i) d u + hits A (1+i+u*d) d l +
      hits A (1+i+(u+l)*d) d v := by
    change hits A (1+i) d n = _
    conv_lhs => rw [lengths,hits_add,hits_add]
  have left := rounded (a := 1+i) (n := u) hk hd hm free
  have right := rounded (a := 1+i+(u+l)*d) (n := v) hk hd hm free
  change m*hits A (1+i) d u ≤ (u+m)*R at left
  change m*hits A (1+i+(u+l)*d) d v ≤ (v+m)*R at right
  have outside : A.card ≤ (d-1)*(t*R)+cnt i := by omega
  rw [split] at outside
  have de : (d-1)+1 = d := by omega
  have volume : m*((d-1)*(t*R)) + n*R = (d*t)*m*R := by
    rw [← de]
    simp only [Nat.add_sub_cancel]
    dsimp [n]; ring
  change l*R + m*A.card ≤ m*hits A (1+i+u*d) d l + ((d*t)*m+2*m)*R
  nlinarith only [Nat.mul_le_mul_left m outside,left,right,volume,congrArg (· * R) lengths]

/-- Every progression above the stated length threshold captures nearly its own
extremal number. This holds for every maximizer at the upper scale. -/
theorem near_full_slice {A : Finset ℕ} {k d t m : ℕ} {ε η : ℝ}
    (hk : 1 < k) (hd : 0 < d) (ht : 0 < t) (hm : 0 < m)
    (inside : A ⊆ Icc 1 ((d*t)*m)) (free : (A : Set ℕ).IsAPOfLengthFree k)
    (exact_size : A.card = r k ((d*t)*m))
    (flat : loss k ((d*t)*m) ≤ loss k m + ε)
    (i u l : ℕ) (hi : i < d) (fit : u+l ≤ t*m) (hη : η ≤ 1)
    (size : 3*(m:ℝ)+ε*((d*t)*m:ℕ) ≤ η*(l+m)) :
    (1-η)*r k l ≤ (hits A (1+i+u*d) d l : ℝ) := by
  have mass := flat_mass hk (Nat.mul_pos hd ht) hm flat
  rw [← exact_size] at mass
  have disc : (l:ℝ)*r k m + m*(A.card:ℝ) ≤ m*(hits A (1+i+u*d) d l:ℝ) +
      (((d*t)*m:ℕ)+2*(m:ℝ))*r k m := by
    exact_mod_cast (progression_discrepancy hk hd hm inside free i u l hi fit).2
  have cap : (m:ℝ)*r k l ≤ ((l:ℝ)+m)*r k m := by exact_mod_cast rounded_r (n:=l) hk hm
  push_cast at size mass disc
  apply le_of_mul_le_mul_left (a := (m:ℝ)) _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left mass (show (0:ℝ) ≤ m by positivity),disc,
    mul_le_mul_of_nonneg_right size (show (0:ℝ) ≤ r k m by positivity),
    mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr hη)]

/-- For a partition into Q consecutive intervals and Q residue classes, the
deficit in any one of the Q² cells is at most the deficit of the entire set. -/
theorem grid_deficit {A : Finset ℕ} {k Q M : ℕ} (hk : 1 < k) (hQ : 0 < Q)
    (inside : A ⊆ Icc 1 (Q*Q*M)) (free : (A : Set ℕ).IsAPOfLengthFree k)
    {i j : ℕ} (hi : i < Q) (hj : j < Q) :
    A.card + r k M ≤ hits A (1+i*(Q*M)+j) Q M + (Q*Q)*r k M := by
  let f (u v : ℕ) := hits A (1+u*(Q*M)+v) Q M
  have row (i : ℕ) : ∑ j ∈ range Q, f i j = hits A (1+i*(Q*M)) 1 (Q*M) := by
    simpa only [f,Nat.mul_comm M Q] using hits_partition A (1+i*(Q*M)) Q M
  have rows (s : ℕ) : (∑ i ∈ range s, ∑ j ∈ range Q, f i j) = hits A 1 1 (s*(Q*M)) := by
    induction s with
    | zero => simp [hits]
    | succ s ih => rw [sum_range_succ,ih,row,Nat.succ_mul,hits_add,Nat.mul_one]
  have total : (∑ i ∈ range Q, ∑ j ∈ range Q, f i j) = A.card := by
    rw [rows,← Nat.mul_assoc]
    exact full_hits inside
  have cap (u v : ℕ) : f u v ≤ r k M := hits_le hk hQ free
  have bound (u : ℕ) : (∑ v ∈ range Q, f u v) ≤ Q*r k M := by
    simpa using sum_le_sum (s:=range Q) (fun v _ => cap u v)
  have rest := sum_le_sum (s:=(range Q).erase i) (fun u _ => bound u)
  have other := sum_le_sum (s:=(range Q).erase j) (fun v _ => cap i v)
  simp only [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_range.mpr hi),
    card_erase_of_mem (mem_range.mpr hj),card_range] at rest other
  have outer := sum_erase_add (range Q) (fun u => ∑ v ∈ range Q, f u v) (mem_range.mpr hi)
  have inner := sum_erase_add (range Q) (f i) (mem_range.mpr hj)
  rw [total] at outer
  have e : Q-1+1=Q := by omega
  have eq : (Q-1)*(Q*r k M)+(Q-1)*r k M+r k M = Q*Q*r k M := by
    nlinarith only [congrArg (· * r k M) e,congrArg (· * (Q*r k M)) e]
  change A.card+r k M ≤ f i j+_
  calc
    A.card+r k M =
        (∑ u ∈ (range Q).erase i, ∑ v ∈ range Q, f u v) +
        ((∑ v ∈ (range Q).erase j, f i v)+f i j)+r k M := by
          rw [inner,outer]
    _ ≤ (Q-1)*(Q*r k M)+((Q-1)*r k M+f i j)+r k M := by
      gcongr
      · exact_mod_cast rest
      · exact_mod_cast other
    _ = _ := by rw [← eq]; ring

/-- Every cell of a fixed interval/residue partition is nearly optimal in an
exact extremizer within a bounded dilation of any starting length. -/
theorem near_optimal_grid_transport (Q p : ℕ) (hQ : 2 ≤ Q) (hp : 2 ≤ p) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, 0 < n → ∃ (M : ℕ) (A : Finset ℕ), 0 < M ∧
      Q*Q*M ≤ B*n ∧ r 3 (Q*Q*M)*n ≤ (Q*Q*M)*r 3 n ∧ r 4 n ≤ A.card ∧
      A.card = r 4 (Q*Q*M) ∧ A ⊆ Icc 1 (Q*Q*M) ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
      ∀ i < Q, ∀ j < Q, ∀ T : Finset ℕ, T ⊆ Icc 1 M → (T : Set ℕ).IsAPOfLengthFree 4 →
        (p-1)*T.card ≤ p*
        ((range M).filter (fun u => 1+i*(Q*M)+j+u*Q ∈ A)).card := by
  let q := Q*Q
  have qp : 0<q := by dsimp [q]; positivity
  have qq : 2≤q := by dsimp [q]; nlinarith
  let ε := 1/((p:ℝ)*q)
  have he : 0<ε := by dsimp [ε]; positivity
  obtain ⟨b,budget⟩ := long_enough (θ:=1) (by norm_num) he
    (Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (show 1≤q by omega)))
  norm_num only [one_add_one_eq_two] at budget
  refine ⟨q*q^b,Nat.mul_pos qp (pow_pos qp b),?_⟩
  intro n hn
  obtain ⟨j,hj,flat⟩ := flat_window_at qq hn budget
  let M := q^j*n
  have hm : 0<M := Nat.mul_pos (pow_pos qp _) hn
  obtain ⟨A,inside,free,card⟩ := exists_maximizer (by decide : 1<4) (q*M)
  have grow : n ≤ q*M := by
    rw [show q*M = (q*q^j)*n by dsimp [M]; ring]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos qp (pow_pos qp j))
  have scaled : q*M ≤ (q*q^b)*n := by
    calc
      q*M ≤ q*(q^b*n) := Nat.mul_le_mul_left q (Nat.mul_le_mul_right n (Nat.pow_le_pow_right qp hj))
      _ = _ := by ring
  refine ⟨M,A,hm,scaled,?_,(r_mono (by decide) grow).trans card.le,card.symm,inside,free,?_⟩
  · change r 3 (q*M)*n ≤ (q*M)*r 3 n
    rw [show q*M = (q*q^j)*n by dsimp [M]; ring]
    have h := Nat.mul_le_mul_right n (r_mul_le (by decide : 1<3) n (q*q^j))
    convert h using 1
    ring
  intro i hi v hv T subT freeT
  have mass := flat_mass (k:=4) (by decide) qp hm flat.2
  rw [card] at mass
  have low : (p:ℝ)*(q:ℝ)*r 4 M ≤ p*A.card + r 4 M := by
    dsimp [ε] at mass
    have clean := mul_le_mul_of_nonneg_left mass (show (0:ℝ) ≤ p by positivity)
    have eq : (p:ℝ)*((1-1/((p:ℝ)*q))*q*r 4 M) = p*q*r 4 M-r 4 M := by
      field_simp
    rw [eq] at clean
    linarith
  have natlow : p*q*r 4 M ≤ p*A.card+r 4 M := by exact_mod_cast low
  have slice := grid_deficit (by decide) (show 0<Q by omega) inside free hi hv
  let H := hits A (1+i*(Q*M)+v) Q M
  change A.card+r 4 M ≤ H+q*r 4 M at slice
  have single : (p-1)*r 4 M ≤ p*H := by
    have e : p-1+1=p := by omega
    have eq := congrArg (· * r 4 M) e
    nlinarith only [Nat.mul_le_mul_left p slice,natlow,eq]
  have answer := (Nat.mul_le_mul_left (p-1) (card_le_r subT freeT)).trans single
  simpa only [H,hits,card_filter] using answer

/-- All four consecutive fibres can be 99 percent extremal and still admit no
transversal solving the two midpoint equations, even with a zero low step. -/
theorem quartet_obstruction {M : ℕ} {A : Finset ℕ} (hm : 0<M)
    (inside : A ⊆ Icc 1 (4*M)) (free : (A : Set ℕ).IsAPOfLengthFree 4)
    (card : r 4 (4*M) = A.card) (flat : Flat 4 (1/400) M) :
    (∀ i < 4, 99*r 4 M ≤ 100*hits A (1+i*M) 1 M) ∧
    ¬ ∃ x : Fin 4 → ℕ, (∀ i, x i ∈ Icc 1 M ∧ (i:ℕ)*M+x i ∈ A) ∧
      x 0+x 2=2*x 1 ∧ x 1+x 3=2*x 2 := by
  constructor
  · intro i hi
    let f (u : ℕ) := hits A (1+u*M) 1 M
    have rows (s : ℕ) : (∑ u ∈ range s, f u) = hits A 1 1 (s*M) := by
      induction s with
      | zero => simp [hits]
      | succ s ih => rw [sum_range_succ,ih,Nat.succ_mul,hits_add,Nat.mul_one]
    have whole := sum_erase_add (range 4) f (mem_range.mpr hi)
    rw [rows,full_hits inside] at whole
    have others := sum_le_sum (s:=(range 4).erase i)
      (fun u _ => (show f u ≤ r 4 M from hits_le (by decide) (by decide) free))
    have rest : (∑ u ∈ (range 4).erase i, f u) ≤ 3*r 4 M := by
      simpa [card_erase_of_mem (mem_range.mpr hi)] using others
    have mass := flat_mass (k:=4) (by decide) (by decide) hm flat.2
    rw [card] at mass
    have low : (399:ℝ)*r 4 M ≤ 100*A.card := by linarith
    have low' : 399*r 4 M ≤ 100*A.card := by exact_mod_cast low
    change 99*r 4 M ≤ 100*f i
    omega
  · rintro ⟨x,hx,h0,h1⟩
    have first := (mem_Icc.mp (hx 0).1).2
    have second := (mem_Icc.mp (hx 1).1).1
    let d := M+x 1-x 0
    have pos : 0<d := by dsimp [d]; omega
    apply (apFree_iff (by decide : 1<4)).mp free ⟨x 0,d,pos,?_⟩
    intro i hi
    interval_cases i
    · simpa using (hx 0).2
    · rw [show x 0+1*d=1*M+x 1 by dsimp [d]; omega]
      exact (hx 1).2
    · rw [show x 0+2*d=2*M+x 2 by dsimp [d]; omega]
      exact (hx 2).2
    · rw [show x 0+3*d=3*M+x 3 by dsimp [d]; omega]
      exact (hx 3).2

/-- Given any forbidden set of low coordinates, some translated block avoids
them after paying at most one column extremal number per forbidden coordinate
in the total count over all blocks. -/
theorem avoiding_fibre {k q M : ℕ} {A : Finset ℕ} (hk : 1<k) (hq : 0<q) (hm : 0<M)
    (inside : A ⊆ Icc 1 (q*M)) (free : (A : Set ℕ).IsAPOfLengthFree k) (T : Finset ℕ) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 M ∧ (B : Set ℕ).IsAPOfLengthFree k ∧ Disjoint B T ∧
      A.card ≤ q*B.card+T.card*r k q := by
  let kept := (range M).filter (fun x => x+1 ∉ T)
  let lost := (range M).filter (fun x => x+1 ∈ T)
  let f (x i : ℕ) : ℕ := if 1+x+i*M ∈ A then 1 else 0
  let row (i : ℕ) := (kept.filter (fun x => 1+x+i*M ∈ A)).image Nat.succ
  have row_sum (i : ℕ) : (row i).card = ∑ x ∈ kept, f x i := by
    simp only [row,card_image_of_injective _ Nat.succ_injective,card_filter,f]
  obtain ⟨i,_,best⟩ := (range q).exists_max_image (fun i => (row i).card)
    ⟨0,mem_range.mpr hq⟩
  have lo : (∑ x ∈ kept, hits A (1+x) M q) ≤ q*(row i).card := by
    change (∑ x ∈ kept, ∑ j ∈ range q, f x j) ≤ _
    rw [sum_comm]
    simpa only [← row_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_id] using
      sum_le_sum (s:=range q) (fun j hj => best j hj)
  have lost_size : lost.card ≤ T.card := by
    apply card_le_card_of_injOn (fun x => x+1)
    · intro x hx; exact (mem_filter.mp hx).2
    · exact fun _ _ _ _ e => Nat.add_right_cancel e
  have hi : (∑ x ∈ lost, hits A (1+x) M q) ≤ T.card*r k q := by
    calc
      _ ≤ ∑ _x ∈ lost, r k q := sum_le_sum (fun x _ => hits_le hk hm free)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (r k q) lost_size
  have split : (∑ x ∈ lost, hits A (1+x) M q) + (∑ x ∈ kept, hits A (1+x) M q) = A.card := by
    dsimp only [lost,kept]
    rw [sum_filter_add_sum_filter_not,hits_partition,full_hits inside]
  have mem {z : ℕ} (hz : z ∈ row i) : z ∈ Icc 1 M ∧ z ∉ T ∧ i*M+z ∈ A := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨keep,hit⟩ := mem_filter.mp hx
    obtain ⟨range_x,allowed⟩ := mem_filter.mp keep
    have bd := mem_range.mp range_x
    exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,allowed,
      by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hit⟩
  refine ⟨row i,fun _ h => (mem h).1,?_,disjoint_left.mpr (fun _ h => (mem h).2.1),by omega⟩
  apply (apFree_iff hk).mpr
  rintro ⟨x,d,hd,h⟩
  apply (apFree_iff hk).mp free ⟨i*M+x,d,hd,?_⟩
  intro j hj
  change i*M+x+j*d ∈ A
  simpa only [Nat.add_assoc] using (mem (h j hj)).2.2

/-- At the bottom of a flat window, any prescribed template can be deleted
at a cost proportional to its size times the extremal density at q. -/
theorem flat_avoiding {k q M : ℕ} {ε : ℝ} (hk : 1<k) (hq : 0<q) (hm : 0<M)
    (flat : loss k (q*M) ≤ loss k M+ε) (T : Finset ℕ) :
    ∃ B : Finset ℕ, B ⊆ Icc 1 M ∧ (B : Set ℕ).IsAPOfLengthFree k ∧ Disjoint B T ∧
      (1-ε)*r k M ≤ B.card + ((r k q:ℝ)/q)*T.card := by
  obtain ⟨A,sub,free,card⟩ := exists_maximizer hk (q*M)
  obtain ⟨B,hB,fB,disj,size⟩ := avoiding_fibre hk hq hm sub free T
  refine ⟨B,hB,fB,disj,?_⟩
  have mass := flat_mass hk hq hm flat
  rw [card] at mass
  have size' : (A.card:ℝ) ≤ q*(B.card:ℝ)+T.card*r k q := by exact_mod_cast size
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have total := mass.trans size'
  apply le_of_mul_le_mul_left (a := (q:ℝ)) _ qp
  calc
    _ ≤ (q:ℝ)*B.card+T.card*r k q := by linarith only [total]
    _ = _ := by field_simp

end Erdos142.FlatScales
