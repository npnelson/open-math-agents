import Mathlib.Tactic
import Mathlib.Order.CountableDenseLinearOrder

/-! Exact elimination of a variable from strict homogeneous inequalities on the nonnegative orthant. -/

namespace SemiprimeProbes.Feasibility

abbrev Form (d : ℕ) := Fin d → ℚ
def val {d} (f x : Form d) := ∑ i, f i * x i
def tail {d} (f : Form (d+1)) : Form d := fun i => f i.succ

def merge {d} (f g : Form (d+1)) : Form d :=
  fun i => f 0*g i.succ - g 0*f i.succ

def project {d} (L : List (Form (d+1))) : List (Form d) :=
  ((L.filter (fun f => decide (f 0 ≤ 0))).map tail) ++
    (L.filter (fun f => decide (0 < f 0))).flatMap fun f =>
      (L.filter (fun g => decide (g 0 < 0))).map (merge f)

def feasible {d} (L : List (Form d)) := ∃ x : Form d, (∀ i, 0≤x i) ∧ ∀ f ∈ L, 0 < val f x

private theorem split_val {d} (f : Form (d+1)) (a : ℚ) (x : Form d) :
    val f (Fin.cons a x) = f 0 * a + val (tail f) x := by
  simp [val,Fin.sum_univ_succ,tail]

private theorem merge_val {d} (f g : Form (d+1)) (x : Form d) :
    val (merge f g) x = f 0*val (tail g) x - g 0*val (tail f) x := by
  simp [val,merge,tail,Finset.mul_sum,←Finset.sum_sub_distrib,sub_mul,mul_assoc]

private theorem projected {d} (L : List (Form (d+1))) (x : Form d) :
    (∀ t ∈ project L, 0<val t x) ↔
    (∀ f ∈ L, f 0≤0 → 0<val (tail f) x) ∧
    (∀ f ∈ L, 0<f 0 → ∀ g ∈ L, g 0<0 →
      0 < f 0*val (tail g) x - g 0*val (tail f) x) := by
  simp only [project,List.mem_append,List.mem_map,List.mem_filter,List.mem_flatMap,decide_eq_true_eq]
  constructor
  · intro H
    exact ⟨fun f hf h => H _ (.inl ⟨f,⟨hf,h⟩,rfl⟩),
      fun f hf h g hg hn => (merge_val f g x) ▸ H _ (.inr ⟨f,⟨hf,h⟩,g,⟨hg,hn⟩,rfl⟩)⟩
  · rintro ⟨hz,hm⟩ t (⟨f,⟨hf,h⟩,rfl⟩|⟨f,⟨hf,h⟩,g,⟨hg,hn⟩,rfl⟩)
    · exact hz f hf h
    · rw [merge_val]
      exact hm f hf h g hg hn

theorem eliminate {d} (L : List (Form (d+1))) : feasible L ↔ feasible (project L) := by
  constructor
  · rintro ⟨x,hx,good⟩
    have atf (f : Form (d+1)) (hf : f ∈ L) : 0 < f 0*x 0 + val (tail f) (tail x) := by
      simpa [val,tail,Fin.sum_univ_succ] using good f hf
    refine ⟨tail x,fun i => hx i.succ,(projected L _).mpr ⟨?_,?_⟩⟩
    · intro f hf neg
      exact lt_of_lt_of_le (atf f hf) (by nlinarith [mul_nonpos_of_nonpos_of_nonneg neg (hx 0)])
    · intro f hf pos g hg neg
      nlinarith only [mul_pos pos (atf g hg),mul_neg_of_neg_of_pos neg (atf f hf)]
  · rintro ⟨x,hx,hL⟩
    obtain ⟨hz,hm⟩ := (projected L x).mp hL
    let cut := fun f : Form (d+1) => -val (tail f) x / f 0
    let lo := insert 0 (((L.filter fun f => decide (0<f 0)).map cut).toFinset)
    let hi := ((L.filter fun f => decide (f 0<0)).map cut).toFinset
    have sep : ∀ a ∈ lo, ∀ b ∈ hi, a < b := by
      intro a ha b hb
      obtain ⟨g,⟨hg,neg⟩,rfl⟩ : ∃ g, (g∈L ∧ g 0<0) ∧ cut g=b := by simpa [hi] using hb
      rcases (show a=0 ∨ ∃ f, (f∈L ∧ 0<f 0) ∧ cut f=a by simpa [lo] using ha) with rfl|⟨f,⟨hf,pos⟩,rfl⟩
      · exact div_pos_of_neg_of_neg (neg_neg_of_pos (hz g hg neg.le)) neg
      · dsimp [cut]
        rw [div_lt_iff₀ pos,←mul_div_right_comm,lt_div_iff_of_neg neg]
        linarith [hm f hf pos g hg neg]
    obtain ⟨a,hlo,hhi⟩ := Order.exists_between_finsets lo hi sep
    refine ⟨Fin.cons a x,Fin.forall_fin_succ.mpr ⟨(hlo 0 (by simp [lo])).le,hx⟩,?_⟩
    intro f hf
    rw [split_val]
    rcases lt_trichotomy (f 0) 0 with neg|zero|pos
    · have ub := hhi (cut f) (by simp [hi]; exact ⟨f,⟨hf,neg⟩,rfl⟩)
      have := (lt_div_iff_of_neg neg).mp ub
      linarith
    · simpa [zero] using hz f hf zero.le
    · have lb := hlo (cut f) (by apply Finset.mem_insert_of_mem; simp; exact ⟨f,⟨hf,pos⟩,rfl⟩)
      have := (div_lt_iff₀ pos).mp lb
      linarith

/-- In one dimension every feasible system has witness 1, so no pair elimination is needed. -/
def test : (d : ℕ) → List (Form d) → Bool
  | 0, L => L.isEmpty
  | 1, L => L.all (fun f => decide (0 < f 0))
  | d+2, L => test (d+1) (project L)

theorem test_iff {d} (L : List (Form d)) : test d L = true ↔ feasible L := by
  induction d with
  | zero =>
    cases L with
    | nil => simp [test,feasible]
    | cons f fs =>
      constructor
      · simp [test]
      · rintro ⟨x,_,h⟩
        simpa [val] using h f (by simp)
  | succ d ih =>
    cases d with
    | zero =>
      simp only [test,List.all_eq_true,decide_eq_true_eq]
      constructor
      · intro good
        exact ⟨fun _ => 1,by simp,fun f hf => by simpa [val] using good f hf⟩
      · rintro ⟨x,hx,h⟩ f hf
        have pos : 0 < f 0 * x 0 := by simpa [val] using h f hf
        exact pos_of_mul_pos_left pos (hx 0)
    | succ d => exact (ih _).trans (eliminate L).symm

theorem natural_iff {d} (L : List (Form d)) : feasible L ↔
    ∃ y : Fin d → ℕ, ∀ f ∈ L, 0 < val f (fun i => (y i : ℚ)) := by
  constructor
  · rintro ⟨x,hx,hL⟩
    let D := ∏ i, (x i).den
    have pos : 0<D := Finset.prod_pos fun i _ => (x i).den_pos
    have clear (i : Fin d) : ∃ n : ℕ, (n:ℚ) = D*x i := by
      obtain ⟨b,hb⟩ : (x i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      refine ⟨b*(x i).num.toNat,?_⟩
      have sign := Rat.num_nonneg.mpr (hx i)
      rw [hb,Nat.cast_mul,Nat.cast_mul,←Int.cast_natCast (R:=ℚ) (x i).num.toNat,
        Int.toNat_of_nonneg sign]
      have eq := (div_eq_iff (by exact_mod_cast (x i).den_ne_zero : ((x i).den:ℚ)≠0)).mp (x i).num_div_den
      nlinarith [congrArg ((b:ℚ)*·) eq]
    choose y hy using clear
    refine ⟨y,fun f hf => ?_⟩
    have h : val f (fun i => (y i:ℚ)) = D*val f x := by
      simp only [val,Finset.mul_sum,hy]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h]
    exact mul_pos (by exact_mod_cast pos) (hL f hf)
  · rintro ⟨y,hy⟩
    exact ⟨fun i => (y i:ℚ),fun i => by positivity,hy⟩

end SemiprimeProbes.Feasibility
