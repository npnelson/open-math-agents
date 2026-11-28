import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace RationalOffsets

def cubic (x : ℚ) := x*(x-4225)*(x-7569)
def doubleX (x : ℚ) := (x^2-4225*7569)^2/(4*cubic x)

theorem tangent (x y : ℚ) (curve : y^2=cubic x) (ny : y≠0) :
    let slope := (3*x^2-2*(4225+7569)*x+4225*7569)/(2*y)
    let u := slope^2+4225+7569-2*x
    u=doubleX x ∧ (slope*(x-u)-y)^2=cubic u := by
  let m := (3*x^2-2*(4225+7569)*x+4225*7569)/(2*y)
  let u := m^2+4225+7569-2*x
  change u=doubleX x ∧ (m*(x-u)-y)^2=cubic u
  have deriv : 2*y*m=3*x^2-2*(4225+7569)*x+4225*7569 := by
    dsimp [m]; field_simp
  have ncurve : cubic x ≠ 0 := by rw [←curve]; exact pow_ne_zero _ ny
  constructor
  · unfold doubleX
    apply (eq_div_iff (mul_ne_zero (by norm_num) ncurve)).mpr
    calc
      _ = (2*y*m)^2+4*(4225+7569-2*x)*y^2 := by rw [←curve]; dsimp only [u]; ring
      _ = _ := by rw [deriv,curve]; dsimp [cubic]; ring
  · have factor (t : ℚ) : cubic t-(m*(t-x)+y)^2=(t-x)^2*(t-u) := by
      dsimp only [cubic,u] at curve ⊢
      linear_combination -curve-(t-x)*deriv
    have eq := factor u
    rw [sub_self,mul_zero] at eq
    linear_combination -eq

/-- A secant factors the cubic minus the squared line into three linear
factors. Specializing at the three rational roots gives the square classes. -/
theorem secant (x y m l : ℚ) (hne : x≠y) (hx : cubic x=(m*x+l)^2)
    (hy : cubic y=(m*y+l)^2) (t : ℚ) :
    cubic t-(m*t+l)^2=(t-x)*(t-y)*(t-(4225+7569+m^2-x-y)) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne : x-y≠0)
  dsimp [cubic] at *
  linear_combination (t-y)*hx+(x-t)*hy

private theorem subtract_integer {x : ℚ} (hx : padicValRat 2 x<0) (c : ℕ) (hc : c≠0) :
    x-c≠0 ∧ padicValRat 2 (x-c)=padicValRat 2 x := by
  have v : 0 ≤ padicValRat 2 (c:ℚ) := by rw [padicValRat.of_nat]; positivity
  have ne : x-(c:ℚ)≠0 := by intro h; rw [sub_eq_zero.mp h] at hx; omega
  refine ⟨ne,?_⟩
  rw [sub_eq_add_neg] at ne ⊢
  apply padicValRat.add_eq_of_lt ne (by intro h; simp [h] at hx) (neg_ne_zero.mpr (by exact_mod_cast hc))
  rw [padicValRat.neg]; omega

theorem double_valuation (x : ℚ) (hx : padicValRat 2 x<0) :
    padicValRat 2 (doubleX x) = padicValRat 2 x-2 := by
  have xn : x≠0 := by intro h; simp [h] at hx
  have s := subtract_integer hx 4225 (by decide)
  have t := subtract_integer hx 7569 (by decide)
  have square : padicValRat 2 (x^2)<0 := by rw [padicValRat.pow]; push_cast; omega
  have u := subtract_integer square (4225*7569) (by decide)
  push_cast at s t u
  have two : padicValRat 2 (2:ℚ)=1 := padicValRat.self (by decide : 1<2)
  have four : padicValRat 2 4 = 2 := by
    rw [show (4:ℚ)=2^2 by norm_num,padicValRat.pow,two]; norm_num
  unfold doubleX cubic
  rw [show (4225:ℚ)*7569=31979025 by norm_num]
  rw [padicValRat.div (pow_ne_zero _ u.1) (by exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero xn s.1) t.1)),
    padicValRat.pow,padicValRat.mul (by norm_num : (4:ℚ)≠0) (mul_ne_zero (mul_ne_zero xn s.1) t.1),
    padicValRat.mul (mul_ne_zero xn s.1) t.1,padicValRat.mul xn s.1,s.2,t.2,u.2,padicValRat.pow,four]
  push_cast; ring

def orbit : ℕ → ℚ
  | 0 => doubleX 3600
  | j+1 => doubleX (orbit j)

theorem orbit_valuation (j : ℕ) : padicValRat 2 (orbit j) = -6-2*(j:ℤ) := by
  induction j with
  | zero =>
    have oddVal (n : ℕ) (odd : ¬2∣n) : padicValRat 2 (n:ℚ)=0 := by
      rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd odd]; rfl
    have h : orbit 0=7145151841/(2^6*11025) := by norm_num [orbit,doubleX,cubic]
    have two : padicValRat 2 (2:ℚ)=1 := padicValRat.self (by decide : 1<2)
    rw [h,padicValRat.div (by norm_num) (by norm_num),padicValRat.mul (by norm_num) (by norm_num),
      padicValRat.pow,two,show padicValRat 2 7145151841=0 from oddVal 7145151841 (by decide),
      show padicValRat 2 11025=0 from oddVal 11025 (by decide)]
    norm_num
  | succ j ih =>
    rw [orbit,double_valuation _ (by omega),ih]
    push_cast; ring

theorem orbit_injective : Function.Injective orbit := by
  intro i j eq
  have same := congrArg (padicValRat 2) eq
  rw [orbit_valuation,orbit_valuation] at same
  omega

private theorem orbit_ne_nat (j c : ℕ) : orbit j ≠ (c:ℚ) := by
  intro eq
  have h := orbit_valuation j
  rw [eq,padicValRat.of_nat] at h
  omega

private def nextY (x y : ℚ) :=
  (3*x^2-2*(4225+7569)*x+4225*7569)/(2*y)*(x-doubleX x)-y

private def orbitY : ℕ → ℚ
  | 0 => nextY 3600 94500
  | j+1 => nextY (orbit j) (orbitY j)

private theorem on_curve (j : ℕ) : (orbitY j)^2=cubic (orbit j) := by
  induction j with
  | zero => norm_num [orbitY,orbit,nextY,doubleX,cubic]
  | succ j ih =>
    have nz : orbitY j≠0 := by
      intro eq
      have nonzero : cubic (orbit j) ≠ 0 := mul_ne_zero (mul_ne_zero (orbit_ne_nat j 0)
        (sub_ne_zero.mpr (orbit_ne_nat j 4225))) (sub_ne_zero.mpr (orbit_ne_nat j 7569))
      apply nonzero; rw [←ih,eq]; norm_num
    obtain ⟨hu,hv⟩ := tangent _ _ ih nz
    rw [hu] at hv
    exact hv

private theorem double_squares (x y : ℚ) (curve : y^2=cubic x) (ny : y≠0) :
    ∃ q r s : ℚ, doubleX x=q^2 ∧ doubleX x-4225=r^2 ∧ doubleX x-7569=s^2 := by
  refine ⟨(x^2-4225*7569)/(2*y),(x^2-2*4225*x+4225*7569)/(2*y),
    (x^2-2*7569*x+4225*7569)/(2*y),?_⟩
  unfold doubleX
  rw [←curve]
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> dsimp [cubic] at curve
  · linear_combination -16*4225*curve
  · linear_combination -16*7569*curve

private theorem orbit_squares (j : ℕ) :
    ∃ q r s : ℚ, orbit j=q^2 ∧ orbit j-4225=r^2 ∧ orbit j-7569=s^2 := by
  cases j with
  | zero => exact double_squares 3600 94500 (by norm_num [cubic]) (by norm_num)
  | succ i =>
    apply double_squares _ (orbitY i) (on_curve i)
    intro eq
    have h := on_curve i
    have nonzero : cubic (orbit i) ≠ 0 := mul_ne_zero (mul_ne_zero (orbit_ne_nat i 0)
      (sub_ne_zero.mpr (orbit_ne_nat i 4225))) (sub_ne_zero.mpr (orbit_ne_nat i 7569))
    apply nonzero; rw [←h,eq]; norm_num

private def slope (j : ℕ) := (orbitY j-94500)/(orbit j-3600)
private def thirdX (j : ℕ) := 4225+7569+(slope j)^2-3600-orbit j

private theorem root_product (j : ℕ) (e : ℚ) (root : cubic e=0) :
    (3600-e)*(orbit j-e)*(thirdX j-e)=(slope j*(e-3600)+94500)^2 := by
  let m := slope j
  let l := 94500-m*3600
  have hp : cubic 3600=(m*3600+l)^2 := by dsimp only [l]; ring_nf; norm_num [cubic]
  have hq : cubic (orbit j)=(m*orbit j+l)^2 := by
    have den : orbit j-3600 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast orbit_ne_nat j 3600)
    have eq : m*orbit j+l=orbitY j := by dsimp [m,l,slope]; field_simp [den]; ring
    rw [eq,on_curve]
  have fact := secant 3600 _ m l (orbit_ne_nat j 3600).symm hp hq e
  rw [root] at fact
  dsimp only [l,m,thirdX] at *
  linear_combination fact

theorem rational_squares (j : ℕ) :
    ∃ d u v : ℚ, thirdX j=d^2 ∧ 4225-thirdX j=u^2 ∧ 7569-thirdX j=v^2 := by
  obtain ⟨q,r,s,hq,hr,hs⟩ := orbit_squares j
  have nq : q≠0 := by intro eq; apply orbit_ne_nat j 0; rw [hq,eq]; norm_num
  have nr : r≠0 := by intro eq; apply orbit_ne_nat j 4225; change orbit j=4225; rw [eq] at hr; linarith
  have ns : s≠0 := by intro eq; apply orbit_ne_nat j 7569; change orbit j=7569; rw [eq] at hs; linarith
  refine ⟨(slope j*(0-3600)+94500)/(60*q),(slope j*(4225-3600)+94500)/(25*r),
    (slope j*(7569-3600)+94500)/(63*s),?_⟩
  have h0 := root_product j 0 (by norm_num [cubic])
  have h1 := root_product j 4225 (by norm_num [cubic])
  have h2 := root_product j 7569 (by norm_num [cubic])
  rw [sub_zero,hq] at h0
  rw [hr] at h1
  rw [hs] at h2
  constructor
  · field_simp; linear_combination h0
  constructor
  · field_simp; linear_combination h1
  · field_simp; linear_combination h2

open Polynomial

private noncomputable def slopePoly (z : ℚ) : ℚ[X] :=
  C (3600*(z-3600))*X^2 + C (2*94500*3600)*X^1 +
  C (3600*z*(4225+7569-3600-z)-94500^2)

private theorem slope_root (j : ℕ) : slope j ∈ (slopePoly (thirdX j)).roots := by
  have nonzero : slopePoly (thirdX j) ≠ 0 := by
    intro eq
    have coeff := congrArg (fun p : ℚ[X] => p.coeff 1) eq
    simp only [slopePoly,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero] at coeff
    norm_num at coeff
  apply (mem_roots nonzero).2
  have h0 := root_product j 0 (by norm_num [cubic])
  change (slopePoly (thirdX j)).eval (slope j)=0
  simp only [slopePoly,eval_add,eval_mul,eval_C,eval_pow,eval_X,pow_one]
  dsimp only [thirdX] at *
  linear_combination h0

theorem infinitely_many_squared_offsets : (Set.range thirdX).Infinite := by
  classical
  intro finite
  let F := finite.toFinset
  let potentials := F.biUnion fun z => (slopePoly z).roots.toFinset.image fun m => 4225+7569+m^2-3600-z
  apply (Set.infinite_range_of_injective orbit_injective)
  apply (Finset.finite_toSet potentials).subset
  rintro x ⟨j,rfl⟩
  exact Finset.mem_biUnion.mpr ⟨thirdX j,finite.mem_toFinset.mpr ⟨j,rfl⟩,
    Finset.mem_image.mpr ⟨slope j,Multiset.mem_toFinset.mpr (slope_root j),by dsimp [thirdX]; ring⟩⟩

/-- Infinitely many genuine rational secant offsets for the two specified
circles, with neither an axis degeneracy nor tangency. -/
theorem infinitely_many_rational_offsets :
    {d : ℚ | 0<d ∧ d<65 ∧ ∃ u v : ℚ, d^2+u^2=65^2 ∧ d^2+v^2=87^2}.Infinite := by
  classical
  intro fin
  apply infinitely_many_squared_offsets
  apply ((fin.image (fun d : ℚ => d^2)).union (({0,4225} : Finset ℚ).finite_toSet)).subset
  rintro _ ⟨j,rfl⟩
  by_cases hz : thirdX j=0
  · right; simp [hz]
  by_cases ha : thirdX j=4225
  · right; simp [ha]
  obtain ⟨d,u,v,hd,hu,hv⟩ := rational_squares j
  have pos : 0 < abs d := abs_pos.mpr (by intro eq; apply hz; simp [hd,eq])
  have small : thirdX j<4225 := lt_of_le_of_ne (by nlinarith [sq_nonneg u]) ha
  have absSq := sq_abs d
  left
  refine ⟨abs d,⟨pos,by nlinarith, u,v,by nlinarith,by nlinarith⟩,?_⟩
  exact absSq.trans hd.symm

end RationalOffsets
