import KernelCertificate

/-! The exact kernel on the interval (0,1]. -/
namespace SharpBMV.Kernel
open Finset
noncomputable section
variable {I : Type} [Fintype I]

open Triangle
set_option maxHeartbeats 3400000

def curve (t x y : ℝ) :=
  weight 0 t * P0 (x/t) (y/t) +
  weight 1 t * P1 (x/t) (y/t) +
  weight 2 t * P2 (x/t) (y/t) +
  weight 3 t * P3 (x/t) (y/t) +
  weight 4 t * P4 (x/t) (y/t) +
  weight 5 t * P5 (x/t) (y/t) +
  weight 6 t * P6 (x/t) (y/t)

def loss (t x y : ℝ) :=
  (1/t) * (weight 1 t * D1 (x/t) (y/t) +
    weight 2 t * D2 (x/t) (y/t) +
    weight 3 t * D3 (x/t) (y/t) +
    weight 4 t * D4 (x/t) (y/t) +
    weight 5 t * D5 (x/t) (y/t) +
    weight 6 t * D6 (x/t) (y/t) +
    weight 7 t * D7 (x/t) (y/t))

theorem curve_rate (t x y : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => curve s x y) (-loss t x y) t := by
  have h := ((((((((weight_rate 0 (by decide) t ht).mul (rate0 x y t ht)).add
    ((weight_rate 1 (by decide) t ht).mul (rate1 x y t ht))).add
    ((weight_rate 2 (by decide) t ht).mul (rate2 x y t ht))).add
    ((weight_rate 3 (by decide) t ht).mul (rate3 x y t ht))).add
    ((weight_rate 4 (by decide) t ht).mul (rate4 x y t ht))).add
    ((weight_rate 5 (by decide) t ht).mul (rate5 x y t ht))).add
    ((weight_rate 6 (by decide) t ht).mul (rate6 x y t ht)))
  refine h.congr_deriv ?_
  have h7 (a b : ℝ) : D7 a b = 2*P6 a b := by
    unfold D7 P6 L70 L71 L72 L73
    ring
  unfold loss
  rw [h7]
  ring

theorem top (u : I → ℝ) (hu : ∀ i, u i ∈ Set.Ioc (0:ℝ) 1) :
    Good (fun i j => curve (max (u i) (u j)) (u i) (u j)) := by
  refine flow u hu (fun t i j => curve t (u i) (u j)) (fun t i j => loss t (u i) (u j)) ?_
    (fun t ht i j => curve_rate t (u i) (u j) ht.1) ?_
  · intro G _
    norm_num [curve,weight]
  · intro t ht
    let v := fun i => u i/t
    have hv := ((((((((goodD1 v).mul (weight_nonneg 1 ht)).add
    ((goodD2 v).mul (weight_nonneg 2 ht))).add
    ((goodD3 v).mul (weight_nonneg 3 ht))).add
    ((goodD4 v).mul (weight_nonneg 4 ht))).add
    ((goodD5 v).mul (weight_nonneg 5 ht))).add
    ((goodD6 v).mul (weight_nonneg 6 ht))).add
    ((goodD7 v).mul (weight_nonneg 7 ht)))
    exact hv.mul (div_nonneg zero_le_one ht.1.le)

def phi (r : ℝ) := 2*r-r^2
def anchor (c a b : ℝ) :=
  c^2*(a-c)*(b-c)*((a+c)*(b+c)+4*a*b)

theorem decompose_one (b c : ℝ) (hb : 0 < b) :
    F 1 b c = F 1 b 0 * F 1 c 0 + (b^2*c^2)*curve b b c/4 + anchor c 1 b * phi b := by
  suffices ∀ z : ℝ, F 1 b (b*z) = F 1 b 0 * F 1 (b*z) 0 +
      (b^2*(b*z)^2)*curve b b (b*z)/4 + anchor (b*z) 1 b * phi b by
    simpa only [mul_div_cancel₀ _ hb.ne'] using this (c/b)
  intro z
  rw [curve,div_self hb.ne',mul_div_cancel_left₀ _ hb.ne']
  unfold F anchor phi weight P0 P1 P2 P3 P4 P5 P6
  ring

#print axioms top
#print axioms decompose_one
end
end SharpBMV.Kernel
