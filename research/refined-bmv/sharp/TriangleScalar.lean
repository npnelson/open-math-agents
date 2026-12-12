import TripleWords

/-! Three distinct spectral labels at the equal count. -/
namespace SharpBMV.Triangle
open Matrix NormedSpace RefinedBMVShift Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open OMA.Physics.refined_bmv_general_lower_bound
noncomputable section
variable {d : ℕ}

def F (a b c : ℝ) : ℝ :=
  a^6+b^6+c^6+a^4*(b^2+c^2)+b^4*(a^2+c^2)+c^4*(a^2+b^2)
  -4*(a^3*b^3+a^3*c^3+b^3*c^3)+3*a^2*b^2*c^2

theorem F₂ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ F a b b := by
  rw [show F a b b = a^2*(a-b)^2*(a^2+2*a*b+5*b^2) by unfold F; ring]
  positivity

private def remainder (a b c : ℝ) : ℝ :=
  a^4*(b+c)^2+b^4*(a+c)^2+c^4*(a+b)^2+
  6*((a*b)^3+(b*c)^3+(c*a)^3)+16*(a*b*c)^2+
  14*a*b*c*(a^2*(b+c)+b^2*(a+c)+c^2*(a+b))

set_option maxHeartbeats 3000000 in
theorem triangle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (F a b c)^2 ≤ F a b b*F a c c+F b a a*F b c c+F c a a*F c b b := by
  have he : F a b b*F a c c+F b a a*F b c c+F c a a*F c b b - (F a b c)^2 =
      2*(a-b)^2*(a-c)^2*(b-c)^2*remainder a b c := by
    unfold F remainder
    ring
  rw [← sub_nonneg,he]
  unfold remainder
  positivity

private theorem pair {u v r s t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : t^2 ≤ r*s) :
    u*v*(2*t)^2 ≤ (u*r+v*s)^2 := by
  nlinarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hu hv),sq_nonneg (u*r-v*s)]

theorem combine {a b c r s u v w z t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (h₁ : t^2 ≤ r*s) (h₂ : t^2 ≤ u*v) (h₃ : t^2 ≤ w*z) :
    0 ≤ F a b b*r + F a c c*s + F b a a*u + F b c c*v +
        F c a a*w + F c b b*z + 2*F a b c*t := by
  let L := F a b b*r + F a c c*s
  let M := F b a a*u + F b c c*v
  let N := F c a a*w + F c b b*z
  have hl := pair (F₂ ha hb) (F₂ ha hc) h₁
  have hm := pair (F₂ hb ha) (F₂ hb hc) h₂
  have hn := pair (F₂ hc ha) (F₂ hc hb) h₃
  have ht := mul_le_mul_of_nonneg_right (triangle ha hb hc) (sq_nonneg (2*t))
  have hl' : 0 ≤ L := add_nonneg (mul_nonneg (F₂ ha hb) hr) (mul_nonneg (F₂ ha hc) hs)
  have hm' : 0 ≤ M := add_nonneg (mul_nonneg (F₂ hb ha) hu) (mul_nonneg (F₂ hb hc) hv)
  have hn' : 0 ≤ N := add_nonneg (mul_nonneg (F₂ hc ha) hw) (mul_nonneg (F₂ hc hb) hz)
  have hx : (-(2*F a b c*t))^2 ≤ (L+M+N)^2 := by
    have h : (2*F a b c*t)^2 ≤ L^2+M^2+N^2 := by
      unfold L M N
      linarith only [hl,hm,hn,ht]
    nlinarith only [h,mul_nonneg hl' hm',mul_nonneg hl' hn',mul_nonneg hm' hn']
  have he : -(2*F a b c*t) ≤ L+M+N :=
    le_of_sq_le_sq hx (by positivity)
  unfold L M N at he
  linarith only [he]

#print axioms triangle
#print axioms combine
end
end SharpBMV.Triangle
