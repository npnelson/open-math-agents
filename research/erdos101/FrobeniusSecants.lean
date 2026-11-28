import Mathlib

/-! Secants of the quartic Frobenius graph and the two-axis anchor certificate. -/
namespace FrobeniusSecants

variable {K : Type*} [Field K]

private theorem four_add [CharP K 2] (a b : K) : (a+b)^4 = a^4 + b^4 :=
  add_pow_char_pow a b 2 2

/-- The graph point with first coordinate a+t*d lies on the secant joining
the graph points over a and a+d exactly at the four subfield parameters. -/
theorem secant_iff [CharP K 2] (a d t ω : K) (hd : d ≠ 0) (hw : ω^2 + ω + 1 = 0) :
    (a+t*d)^4 = a^4 + t*((a+d)^4-a^4) ↔ t = 0 ∨ t = 1 ∨ t = ω ∨ t = ω^2 := by
  have hsum : ω^2+ω = -1 := by linear_combination hw
  have hcube : ω^3 = 1 := by linear_combination (ω-1)*hw
  have factors : (t-ω)*(t-ω^2) = t^2+t+1 := by
    calc
      _ = t^2 - t*(ω^2+ω) + ω^3 := by ring
      _ = _ := by rw [hsum,hcube]; ring
  have diff : t^4 - t = t*(t-1)*((t-ω)*(t-ω^2)) := by rw [factors]; ring
  rw [four_add, four_add, mul_pow]
  constructor
  · intro he
    have prod : (t^4-t)*d^4 = 0 := by linear_combination he
    have eq := (mul_eq_zero.mp prod).resolve_right (pow_ne_zero 4 hd)
    rw [diff] at eq
    simpa only [mul_eq_zero, sub_eq_zero, or_assoc] using eq
  · intro ht
    have eq : t*(t-1)*((t-ω)*(t-ω^2)) = 0 := by
      simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using ht
    rw [← diff] at eq
    linear_combination d^4*eq

def mix (t : K) (a b : K × K) : K × K :=
  ((1-t)*a.1+t*b.1, (1-t)*a.2+t*b.2)

def graph (x : K) : K × K := (x,x^4)

theorem graph_mix_iff [CharP K 2] (a b t ω : K) (hab : a ≠ b) (hw : ω^2+ω+1 = 0) :
    mix t (graph a) (graph b) = graph ((1-t)*a+t*b) ↔
    t = 0 ∨ t = 1 ∨ t = ω ∨ t = ω^2 := by
  have h := secant_iff a (b-a) t ω (sub_ne_zero.mpr hab.symm) hw
  rw [show a+(b-a) = b by ring, show a+t*(b-a) = (1-t)*a+t*b by ring,
      show a^4+t*(b^4-a^4) = (1-t)*a^4+t*b^4 by ring] at h
  simpa only [mix, graph, Prod.mk.injEq, true_and] using (eq_comm.trans h)

/-- In the two-dimensional coordinate system over the intermediate field,
both interpolations use axis points. The last clause certifies that the
second pair's horizontal endpoint is off the entire first affine line. -/
theorem two_axis_secants (x y t : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) (hu : 1-t ≠ 0) (hdiff : t ≠ 1-t) :
    let a : K × K := (x/(1-t),0)
    let b : K × K := (0,y/t)
    let c : K × K := (x/t,0)
    let d : K × K := (0,y/(1-t))
    mix t a b = (x,y) ∧ mix (1-t) c d = (x,y) ∧ ∀ s, mix s a b ≠ c := by
  dsimp [mix]
  constructor
  · ext <;> dsimp <;> field_simp <;> ring
  constructor
  · ext <;> dsimp <;> field_simp <;> ring
  · intro s he
    have h₂ := congrArg Prod.snd he
    simp at h₂
    have hs : s = 0 := h₂.resolve_right (fun h => h.elim hy ht)
    subst s
    have h₁ := congrArg Prod.fst he
    simp at h₁
    have eq := (div_eq_div_iff hu ht).mp h₁
    exact hdiff (mul_left_cancel₀ hx eq)

end FrobeniusSecants
