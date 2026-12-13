import FourFinal

/-! Resolvent deformation for the quartic residual. -/
namespace SharpBMV.EqualFour
open Matrix RefinedBMVShift Finset Filter
open OMA.Physics.refined_bmv_general_lower_bound
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
variable {I : Type} [Fintype I] {d : ℕ}

def rem (a b c e : ℝ) :=
  (a-c)^4 + (b-e)^4 + (a+c)*(b+e)*((a^2+c^2)+(b^2+e^2)) -
    4*(a^2+c^2)*(b^2+e^2) + a*c*(b^2+e^2) + b*e*(a^2+c^2) - 4*a*c*b*e

def feature (a c b : ℝ) := (a-c)^2 + (a+c)*b - 2*b^2

def blockRate (a b c e : ℝ) :=
  5*(a+c)*(feature a c b * feature a c e)

def weight (x t : ℝ) := 1/(1+t*x)
def point (x t : ℝ) := x * weight x t

def value (a b c e t : ℝ) :=
  (weight a t * weight b t * weight c t * weight e t) *
    rem (point a t) (point b t) (point c t) (point e t)

def rate (a b c e t : ℝ) :=
  (weight a t * weight b t * weight c t * weight e t) *
    blockRate (point a t) (point b t) (point c t) (point e t)

theorem weight_pos {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) : 0 < weight x t := by
  unfold weight
  positivity

private theorem weight_diff {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    HasDerivAt (weight x) (-(weight x t * point x t)) t := by
  have h := (hasDerivAt_const t (1:ℝ)).fun_div
    ((hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_id' t).mul_const x))
    (show 1+t*x ≠ 0 by positivity)
  exact h.congr_deriv (by simp only [Pi.add_apply,point,weight]; field_simp; ring)

private theorem point_diff {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    HasDerivAt (point x) (-(point x t)^2) t :=
  ((weight_diff hx ht).const_mul x).congr_deriv (by unfold point; ring)

set_option maxHeartbeats 1600000 in
private theorem rem_diff {A B C E : ℝ → ℝ} {t : ℝ}
    (ha : HasDerivAt A (-(A t)^2) t) (hb : HasDerivAt B (-(B t)^2) t)
    (hc : HasDerivAt C (-(C t)^2) t) (he : HasDerivAt E (-(E t)^2) t) :
    HasDerivAt (fun s => rem (A s) (B s) (C s) (E s))
      ((A t+B t+C t+E t)*rem (A t) (B t) (C t) (E t) -
        blockRate (A t) (B t) (C t) (E t) - blockRate (B t) (C t) (E t) (A t)) t := by
  have u := (ha.fun_pow 2).add (hc.fun_pow 2)
  have v := (hb.fun_pow 2).add (he.fun_pow 2)
  have g := (((ha.sub hc).fun_pow 4).add ((hb.sub he).fun_pow 4)).add
    (((ha.add hc).mul (hb.add he)).mul (u.add v))
  have h := (((g.sub ((u.const_mul 4).mul v)).add ((ha.mul hc).mul v)).add
    ((hb.mul he).mul u)).sub ((((ha.const_mul 4).mul hc).mul hb).mul he)
  exact h.congr_deriv (by
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,rem,blockRate,feature]
    ring)

theorem value_diff {a b c e t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : 0 < e) (ht : 0 ≤ t) :
    HasDerivAt (value a b c e) (-(rate a b c e t + rate b c e a t)) t := by
  have w := (((weight_diff ha ht).mul (weight_diff hb ht)).mul (weight_diff hc ht)).mul
    (weight_diff he ht)
  have h := w.mul (rem_diff (point_diff ha ht) (point_diff hb ht)
    (point_diff hc ht) (point_diff he ht))
  exact h.congr_deriv (by simp only [Pi.mul_apply,rate]; ring)

theorem value_limit {a b c e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    Tendsto (value a b c e) atTop (𝓝 0) := by
  have w {x : ℝ} (hx : 0 < x) : Tendsto (weight x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hx)
  have p {x : ℝ} (hx : 0 < x) : Tendsto (point x) atTop (𝓝 0) := by
    have h := (w hx).const_mul x
    rw [mul_zero] at h
    exact h
  have h := (((w ha).mul (w hb)).mul (w hc)).mul (w he)
  have hr : Tendsto (fun t => rem (point a t) (point b t) (point c t) (point e t))
      atTop (𝓝 (rem 0 0 0 0)) := by
    unfold rem
    have ha' := p ha
    have hb' := p hb
    have hc' := p hc
    have he' := p he
    repeat' first
      | exact ha' | exact hb' | exact hc' | exact he' | exact tendsto_const_nhds
      | apply Tendsto.sub | apply Tendsto.add | apply Tendsto.mul
  have hh := h.mul hr
  simp only [zero_mul] at hh
  exact hh

end
end SharpBMV.EqualFour
