import KernelBase

/-! Exact integer certificate for the larger spectral value. The entries
of the seven symmetric matrices include the Bernstein binomial factors.
Each negative derivative coefficient is given as four rational squares. -/
namespace SharpBMV.Kernel
open Finset
noncomputable section
variable {I : Type} [Fintype I]

set_option maxHeartbeats 1800000

theorem ratio (x t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => x/s) (-(x/t)/t) t := by
  have h := (hasDerivAt_const t x).fun_div (hasDerivAt_id' t) ht.ne'
  exact h.congr_deriv (by ring)

def weight (i : ℕ) (t : ℝ) := t^i*(1-t)^(8-i)

theorem weight_nonneg (i : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    0 ≤ weight i t := mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg (sub_nonneg.mpr ht.2) _)

theorem weight_rate (i : ℕ) (hi : i < 8) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (weight i) ((i * weight i t - (8-i:ℝ)*weight (i+1) t)/t) t := by
  have h := ((hasDerivAt_id' t).fun_pow i).mul (((hasDerivAt_id' t).const_sub 1).fun_pow (8-i))
  refine h.congr_deriv ?_
  dsimp [weight]
  interval_cases i <;> norm_num <;> field_simp <;> ring

def P0 (_x _y : ℝ) : ℝ :=
  (8)

theorem rate0 (x y t : ℝ) (_ht : 0 < t) :
    HasDerivAt (fun s => P0 (x/s) (y/s)) (0) t := by
  exact hasDerivAt_const t (8:ℝ)

def P1 (x y : ℝ) : ℝ :=
  (18) +
  (19) * y +
  (3) * y^2 +
  (19) * x +
  (27) * x * y +
  (3) * x * y^2 +
  (-1) * x * y^4 +
  (3) * x^2 +
  (3) * x^2 * y +
  (2) * x^2 * y^2 +
  (-1) * x^4 * y +
  (1) * x^4 * y^4

def L10 (x : ℝ) : ℝ := (46) + (3)*x^2

def L11 (x : ℝ) : ℝ := (1242)*x + (276)*x^2 + (-184)*x^4

def L12 (x : ℝ) : ℝ := (5553)*x^2 + (1104)*x^4

def L13 (x : ℝ) : ℝ := (34599)*x^4

def D1 (x y : ℝ) : ℝ :=
  (1/46) * (L10 x * L10 y) +
  (1/57132) * (L11 x * L11 y) +
  (1/6896826) * (L12 x * L12 y) +
  (1/192128247) * (L13 x * L13 y)

theorem goodD1 (u : I → ℝ) : Good (fun a b => D1 (u a) (u b)) :=
  (((((rank (fun a => L10 (u a))).mul (r := 1/46) (by norm_num)).add
    ((rank (fun a => L11 (u a))).mul (r := 1/57132) (by norm_num))).add
    ((rank (fun a => L12 (u a))).mul (r := 1/6896826) (by norm_num))).add
    ((rank (fun a => L13 (u a))).mul (r := 1/192128247) (by norm_num)))

theorem rate1 (x y t : ℝ) (_ht : 0 < t) :
    HasDerivAt (fun s => P1 (x/s) (y/s)) ((-D1 (x/t) (y/t) - 1 * P1 (x/t) (y/t) + 8 * P0 (x/t) (y/t))/t) t := by
  have hx := ratio x t _ht
  have hy := ratio y t _ht
  have h := ((((((((((((hasDerivAt_const t (18:ℝ)).add (hy.const_mul (19:ℝ))).add ((hy.fun_pow 2).const_mul (3:ℝ))).add (hx.const_mul (19:ℝ))).add ((hx.const_mul (27:ℝ)).mul hy)).add ((hx.const_mul (3:ℝ)).mul (hy.fun_pow 2))).add ((hx.const_mul (-1:ℝ)).mul (hy.fun_pow 4))).add ((hx.fun_pow 2).const_mul (3:ℝ))).add (((hx.fun_pow 2).const_mul (3:ℝ)).mul hy)).add (((hx.fun_pow 2).const_mul (2:ℝ)).mul (hy.fun_pow 2))).add (((hx.fun_pow 4).const_mul (-1:ℝ)).mul hy)).add (((hx.fun_pow 4).const_mul (1:ℝ)).mul (hy.fun_pow 4)))
  refine h.congr_deriv ?_
  simp only [P1,P0,D1,L10,L11,L12,L13]
  ring

def P2 (x y : ℝ) : ℝ :=
  (29) +
  (45) * y +
  (5) * y^2 +
  (-3) * y^4 +
  (45) * x +
  (213) * x * y +
  (12) * x * y^2 +
  (2) * x * y^4 +
  (5) * x^2 +
  (12) * x^2 * y +
  (4) * x^2 * y^2 +
  (-1) * x^2 * y^4 +
  (-3) * x^4 +
  (2) * x^4 * y +
  (-1) * x^4 * y^2 +
  (2) * x^4 * y^4

def L20 (x : ℝ) : ℝ := (68) + (88)*x + (21)*x^2 + (-6)*x^4

def L21 (x : ℝ) : ℝ := (5108)*x + (396)*x^2 + (460)*x^4

def L22 (x : ℝ) : ℝ := (76943)*x^2 + (-13646)*x^4

def L23 (x : ℝ) : ℝ := (1337854)*x^4

def D2 (x y : ℝ) : ℝ :=
  (1/68) * (L20 x * L20 y) +
  (1/347344) * (L21 x * L21 y) +
  (1/393024844) * (L22 x * L22 y) +
  (1/102938500322) * (L23 x * L23 y)

theorem goodD2 (u : I → ℝ) : Good (fun a b => D2 (u a) (u b)) :=
  (((((rank (fun a => L20 (u a))).mul (r := 1/68) (by norm_num)).add
    ((rank (fun a => L21 (u a))).mul (r := 1/347344) (by norm_num))).add
    ((rank (fun a => L22 (u a))).mul (r := 1/393024844) (by norm_num))).add
    ((rank (fun a => L23 (u a))).mul (r := 1/102938500322) (by norm_num)))

theorem rate2 (x y t : ℝ) (_ht : 0 < t) :
    HasDerivAt (fun s => P2 (x/s) (y/s)) ((-D2 (x/t) (y/t) - 2 * P2 (x/t) (y/t) + 7 * P1 (x/t) (y/t))/t) t := by
  have hx := ratio x t _ht
  have hy := ratio y t _ht
  have h := ((((((((((((((((hasDerivAt_const t (29:ℝ)).add (hy.const_mul (45:ℝ))).add ((hy.fun_pow 2).const_mul (5:ℝ))).add ((hy.fun_pow 4).const_mul (-3:ℝ))).add (hx.const_mul (45:ℝ))).add ((hx.const_mul (213:ℝ)).mul hy)).add ((hx.const_mul (12:ℝ)).mul (hy.fun_pow 2))).add ((hx.const_mul (2:ℝ)).mul (hy.fun_pow 4))).add ((hx.fun_pow 2).const_mul (5:ℝ))).add (((hx.fun_pow 2).const_mul (12:ℝ)).mul hy)).add (((hx.fun_pow 2).const_mul (4:ℝ)).mul (hy.fun_pow 2))).add (((hx.fun_pow 2).const_mul (-1:ℝ)).mul (hy.fun_pow 4))).add ((hx.fun_pow 4).const_mul (-3:ℝ))).add (((hx.fun_pow 4).const_mul (2:ℝ)).mul hy)).add (((hx.fun_pow 4).const_mul (-1:ℝ)).mul (hy.fun_pow 2))).add (((hx.fun_pow 4).const_mul (2:ℝ)).mul (hy.fun_pow 4)))
  refine h.congr_deriv ?_
  simp only [P2,P1,D2,L20,L21,L22,L23]
  ring

def P3 (x y : ℝ) : ℝ :=
  (30) +
  (39) * y +
  (2) * y^2 +
  (-7) * y^4 +
  (39) * x +
  (606) * x * y +
  (-13) * x * y^2 +
  (-8) * x * y^4 +
  (2) * x^2 +
  (-13) * x^2 * y +
  (6) * x^2 * y^2 +
  (-3) * x^2 * y^4 +
  (-7) * x^4 +
  (-8) * x^4 * y +
  (-3) * x^4 * y^2 +
  (10) * x^4 * y^4

def L30 (x : ℝ) : ℝ := (84) + (192)*x + (28)*x^2 + (-25)*x^4

def L31 (x : ℝ) : ℝ := (19584)*x + (672)*x^2 + (4464)*x^4

def L32 (x : ℝ) : ℝ := (399360)*x^2 + (-166272)*x^4

def L33 (x : ℝ) : ℝ := (15539584)*x^4

def D3 (x y : ℝ) : ℝ :=
  (1/84) * (L30 x * L30 y) +
  (1/1645056) * (L31 x * L31 y) +
  (1/7821066240) * (L32 x * L32 y) +
  (1/6205888266240) * (L33 x * L33 y)

theorem goodD3 (u : I → ℝ) : Good (fun a b => D3 (u a) (u b)) :=
  (((((rank (fun a => L30 (u a))).mul (r := 1/84) (by norm_num)).add
    ((rank (fun a => L31 (u a))).mul (r := 1/1645056) (by norm_num))).add
    ((rank (fun a => L32 (u a))).mul (r := 1/7821066240) (by norm_num))).add
    ((rank (fun a => L33 (u a))).mul (r := 1/6205888266240) (by norm_num)))

theorem rate3 (x y t : ℝ) (_ht : 0 < t) :
    HasDerivAt (fun s => P3 (x/s) (y/s)) ((-D3 (x/t) (y/t) - 3 * P3 (x/t) (y/t) + 6 * P2 (x/t) (y/t))/t) t := by
  have hx := ratio x t _ht
  have hy := ratio y t _ht
  have h := ((((((((((((((((hasDerivAt_const t (30:ℝ)).add (hy.const_mul (39:ℝ))).add ((hy.fun_pow 2).const_mul (2:ℝ))).add ((hy.fun_pow 4).const_mul (-7:ℝ))).add (hx.const_mul (39:ℝ))).add ((hx.const_mul (606:ℝ)).mul hy)).add ((hx.const_mul (-13:ℝ)).mul (hy.fun_pow 2))).add ((hx.const_mul (-8:ℝ)).mul (hy.fun_pow 4))).add ((hx.fun_pow 2).const_mul (2:ℝ))).add (((hx.fun_pow 2).const_mul (-13:ℝ)).mul hy)).add (((hx.fun_pow 2).const_mul (6:ℝ)).mul (hy.fun_pow 2))).add (((hx.fun_pow 2).const_mul (-3:ℝ)).mul (hy.fun_pow 4))).add ((hx.fun_pow 4).const_mul (-7:ℝ))).add (((hx.fun_pow 4).const_mul (-8:ℝ)).mul hy)).add (((hx.fun_pow 4).const_mul (-3:ℝ)).mul (hy.fun_pow 2))).add (((hx.fun_pow 4).const_mul (10:ℝ)).mul (hy.fun_pow 4)))
  refine h.congr_deriv ?_
  simp only [P3,P2,D3,L30,L31,L32,L33]
  ring

def P4 (x y : ℝ) : ℝ :=
  (19) +
  (-4) * y +
  (4) * y^2 +
  (-3) * y^4 +
  (-4) * x +
  (869) * x * y +
  (-97) * x * y^2 +
  (-48) * x * y^4 +
  (4) * x^2 +
  (-97) * x^2 * y +
  (17) * x^2 * y^2 +
  (8) * x^2 * y^4 +
  (-3) * x^4 +
  (-48) * x^4 * y +
  (8) * x^4 * y^2 +
  (3) * x^4 * y^4

def L40 (x : ℝ) : ℝ := (74) + (207)*x + (2)*x^2 + (-35)*x^4

def L41 (x : ℝ) : ℝ := (52759)*x + (1954)*x^2 + (733)*x^4

def L42 (x : ℝ) : ℝ := (1528322)*x^2 + (83311)*x^4

def L43 (x : ℝ) : ℝ := (69114157)*x^4

def D4 (x y : ℝ) : ℝ :=
  (1/74) * (L40 x * L40 y) +
  (1/3904166) * (L41 x * L41 y) +
  (1/80632740398) * (L42 x * L42 y) +
  (1/105628686654554) * (L43 x * L43 y)

theorem goodD4 (u : I → ℝ) : Good (fun a b => D4 (u a) (u b)) :=
  (((((rank (fun a => L40 (u a))).mul (r := 1/74) (by norm_num)).add
    ((rank (fun a => L41 (u a))).mul (r := 1/3904166) (by norm_num))).add
    ((rank (fun a => L42 (u a))).mul (r := 1/80632740398) (by norm_num))).add
    ((rank (fun a => L43 (u a))).mul (r := 1/105628686654554) (by norm_num)))

theorem rate4 (x y t : ℝ) (_ht : 0 < t) :
    HasDerivAt (fun s => P4 (x/s) (y/s)) ((-D4 (x/t) (y/t) - 4 * P4 (x/t) (y/t) + 5 * P3 (x/t) (y/t))/t) t := by
  have hx := ratio x t _ht
  have hy := ratio y t _ht
  have h := ((((((((((((((((hasDerivAt_const t (19:ℝ)).add (hy.const_mul (-4:ℝ))).add ((hy.fun_pow 2).const_mul (4:ℝ))).add ((hy.fun_pow 4).const_mul (-3:ℝ))).add (hx.const_mul (-4:ℝ))).add ((hx.const_mul (869:ℝ)).mul hy)).add ((hx.const_mul (-97:ℝ)).mul (hy.fun_pow 2))).add ((hx.const_mul (-48:ℝ)).mul (hy.fun_pow 4))).add ((hx.fun_pow 2).const_mul (4:ℝ))).add (((hx.fun_pow 2).const_mul (-97:ℝ)).mul hy)).add (((hx.fun_pow 2).const_mul (17:ℝ)).mul (hy.fun_pow 2))).add (((hx.fun_pow 2).const_mul (8:ℝ)).mul (hy.fun_pow 4))).add ((hx.fun_pow 4).const_mul (-3:ℝ))).add (((hx.fun_pow 4).const_mul (-48:ℝ)).mul hy)).add (((hx.fun_pow 4).const_mul (8:ℝ)).mul (hy.fun_pow 2))).add (((hx.fun_pow 4).const_mul (3:ℝ)).mul (hy.fun_pow 4)))
  refine h.congr_deriv ?_
  simp only [P4,P3,D4,L40,L41,L42,L43]
  ring

def P5 (x y : ℝ) : ℝ :=
  (10) +
  (-24) * y +
  (9) * y^2 +
  (-3) * y^4 +
  (-24) * x +
  (595) * x * y +
  (-94) * x * y^2 +
  (-61) * x * y^4 +
  (9) * x^2 +
  (-94) * x^2 * y +
  (23) * x^2 * y^2 +
  (-10) * x^2 * y^4 +
  (-3) * x^4 +
  (-61) * x^4 * y +
  (-10) * x^4 * y^2 +
  (10) * x^4 * y^4

def L50 (x : ℝ) : ℝ := (26) + (80)*x + (-11)*x^2 + (-9)*x^4

def L51 (x : ℝ) : ℝ := (37566)*x + (-4320)*x^2 + (-4272)*x^4

def L52 (x : ℝ) : ℝ := (797859)*x^2 + (-26397)*x^4

def L53 (x : ℝ) : ℝ := (16097859)*x^4

def D5 (x y : ℝ) : ℝ :=
  (1/26) * (L50 x * L50 y) +
  (1/976716) * (L51 x * L51 y) +
  (1/29972371194) * (L52 x * L52 y) +
  (1/12843821683881) * (L53 x * L53 y)

theorem goodD5 (u : I → ℝ) : Good (fun a b => D5 (u a) (u b)) :=
  (((((rank (fun a => L50 (u a))).mul (r := 1/26) (by norm_num)).add
    ((rank (fun a => L51 (u a))).mul (r := 1/976716) (by norm_num))).add
    ((rank (fun a => L52 (u a))).mul (r := 1/29972371194) (by norm_num))).add
    ((rank (fun a => L53 (u a))).mul (r := 1/12843821683881) (by norm_num)))

theorem rate5 (x y t : ℝ) (_ht : 0 < t) :
    HasDerivAt (fun s => P5 (x/s) (y/s)) ((-D5 (x/t) (y/t) - 5 * P5 (x/t) (y/t) + 4 * P4 (x/t) (y/t))/t) t := by
  have hx := ratio x t _ht
  have hy := ratio y t _ht
  have h := ((((((((((((((((hasDerivAt_const t (10:ℝ)).add (hy.const_mul (-24:ℝ))).add ((hy.fun_pow 2).const_mul (9:ℝ))).add ((hy.fun_pow 4).const_mul (-3:ℝ))).add (hx.const_mul (-24:ℝ))).add ((hx.const_mul (595:ℝ)).mul hy)).add ((hx.const_mul (-94:ℝ)).mul (hy.fun_pow 2))).add ((hx.const_mul (-61:ℝ)).mul (hy.fun_pow 4))).add ((hx.fun_pow 2).const_mul (9:ℝ))).add (((hx.fun_pow 2).const_mul (-94:ℝ)).mul hy)).add (((hx.fun_pow 2).const_mul (23:ℝ)).mul (hy.fun_pow 2))).add (((hx.fun_pow 2).const_mul (-10:ℝ)).mul (hy.fun_pow 4))).add ((hx.fun_pow 4).const_mul (-3:ℝ))).add (((hx.fun_pow 4).const_mul (-61:ℝ)).mul hy)).add (((hx.fun_pow 4).const_mul (-10:ℝ)).mul (hy.fun_pow 2))).add (((hx.fun_pow 4).const_mul (10:ℝ)).mul (hy.fun_pow 4)))
  refine h.congr_deriv ?_
  simp only [P5,P4,D5,L50,L51,L52,L53]
  ring

def P6 (x y : ℝ) : ℝ :=
  (3) +
  (-20) * y +
  (5) * y^2 +
  (8) * y^4 +
  (-20) * x +
  (343) * x * y +
  (-92) * x * y^2 +
  (-135) * x * y^4 +
  (5) * x^2 +
  (-92) * x^2 * y +
  (27) * x^2 * y^2 +
  (36) * x^2 * y^4 +
  (8) * x^4 +
  (-135) * x^4 * y +
  (36) * x^4 * y^2 +
  (55) * x^4 * y^4

def L60 (x : ℝ) : ℝ := (12) + (28)*x + (7)*x^2 + (-25)*x^4

def L61 (x : ℝ) : ℝ := (4172)*x + (-268)*x^2 + (124)*x^4

def L62 (x : ℝ) : ℝ := (39559)*x^2 + (-61549)*x^4

def L63 (x : ℝ) : ℝ := (2557721)*x^4

def D6 (x y : ℝ) : ℝ :=
  (1/12) * (L60 x * L60 y) +
  (1/50064) * (L61 x * L61 y) +
  (1/165040148) * (L62 x * L62 y) +
  (1/101180885039) * (L63 x * L63 y)

theorem goodD6 (u : I → ℝ) : Good (fun a b => D6 (u a) (u b)) :=
  (((((rank (fun a => L60 (u a))).mul (r := 1/12) (by norm_num)).add
    ((rank (fun a => L61 (u a))).mul (r := 1/50064) (by norm_num))).add
    ((rank (fun a => L62 (u a))).mul (r := 1/165040148) (by norm_num))).add
    ((rank (fun a => L63 (u a))).mul (r := 1/101180885039) (by norm_num)))

theorem rate6 (x y t : ℝ) (_ht : 0 < t) :
    HasDerivAt (fun s => P6 (x/s) (y/s)) ((-D6 (x/t) (y/t) - 6 * P6 (x/t) (y/t) + 3 * P5 (x/t) (y/t))/t) t := by
  have hx := ratio x t _ht
  have hy := ratio y t _ht
  have h := ((((((((((((((((hasDerivAt_const t (3:ℝ)).add (hy.const_mul (-20:ℝ))).add ((hy.fun_pow 2).const_mul (5:ℝ))).add ((hy.fun_pow 4).const_mul (8:ℝ))).add (hx.const_mul (-20:ℝ))).add ((hx.const_mul (343:ℝ)).mul hy)).add ((hx.const_mul (-92:ℝ)).mul (hy.fun_pow 2))).add ((hx.const_mul (-135:ℝ)).mul (hy.fun_pow 4))).add ((hx.fun_pow 2).const_mul (5:ℝ))).add (((hx.fun_pow 2).const_mul (-92:ℝ)).mul hy)).add (((hx.fun_pow 2).const_mul (27:ℝ)).mul (hy.fun_pow 2))).add (((hx.fun_pow 2).const_mul (36:ℝ)).mul (hy.fun_pow 4))).add ((hx.fun_pow 4).const_mul (8:ℝ))).add (((hx.fun_pow 4).const_mul (-135:ℝ)).mul hy)).add (((hx.fun_pow 4).const_mul (36:ℝ)).mul (hy.fun_pow 2))).add (((hx.fun_pow 4).const_mul (55:ℝ)).mul (hy.fun_pow 4)))
  refine h.congr_deriv ?_
  simp only [P6,P5,D6,L60,L61,L62,L63]
  ring

def L70 (x : ℝ) : ℝ := (6) + (-40)*x + (10)*x^2 + (16)*x^4

def L71 (x : ℝ) : ℝ := (2516)*x + (-704)*x^2 + (-980)*x^4

def L72 (x : ℝ) : ℝ := (11328)*x^2 + (-928)*x^4

def L73 (x : ℝ) : ℝ := (41728)*x^4

def D7 (x y : ℝ) : ℝ :=
  (1/6) * (L70 x * L70 y) +
  (1/15096) * (L71 x * L71 y) +
  (1/28501248) * (L72 x * L72 y) +
  (1/472694784) * (L73 x * L73 y)

theorem goodD7 (u : I → ℝ) : Good (fun a b => D7 (u a) (u b)) :=
  (((((rank (fun a => L70 (u a))).mul (r := 1/6) (by norm_num)).add
    ((rank (fun a => L71 (u a))).mul (r := 1/15096) (by norm_num))).add
    ((rank (fun a => L72 (u a))).mul (r := 1/28501248) (by norm_num))).add
    ((rank (fun a => L73 (u a))).mul (r := 1/472694784) (by norm_num)))

end
end SharpBMV.Kernel
