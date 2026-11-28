import Mathlib

/-! The algebraic obstruction for the reflected triangles in README.md.
Brackets test collinearity of points and, dually, concurrence of lines. -/

namespace DesarguesStrip

abbrev Triple := ℝ × ℝ × ℝ

def cross (p q : Triple) : Triple :=
  (p.2.1*q.2.2 - p.2.2*q.2.1,
   p.2.2*q.1 - p.1*q.2.2,
   p.1*q.2.1 - p.2.1*q.1)

def bracket (p q r : Triple) : ℝ :=
  (cross p q).1*r.1 + (cross p q).2.1*r.2.1 + (cross p q).2.2*r.2.2

set_option maxHeartbeats 4000000 in
theorem axis_identity (A B C a b c : Triple) :
    bracket (cross (cross B C) (cross b c))
            (cross (cross C A) (cross c a))
            (cross (cross A B) (cross a b)) =
    bracket A B C * bracket a b c * bracket (cross A a) (cross B b) (cross C c) := by
  simp only [bracket, cross]
  ring

theorem connectors_concurrent (A B C a b c : Triple)
    (h₁ : bracket A B C ≠ 0) (h₂ : bracket a b c ≠ 0)
    (axis : bracket (cross (cross B C) (cross b c))
                    (cross (cross C A) (cross c a))
                    (cross (cross A B) (cross a b)) = 0) :
    bracket (cross A a) (cross B b) (cross C c) = 0 := by
  rw [axis_identity] at axis
  exact (mul_eq_zero.mp axis).resolve_left (mul_ne_zero h₁ h₂)

/-- Three consecutive perspective centers coincide when neighboring strips
share two distinct lines with a unique crossing. -/
theorem five_concurrent {P : Type*} (a b c d e : Set P)
    (hbc : ∀ p ∈ b, p ∈ c → ∀ q ∈ b, q ∈ c → p = q)
    (hcd : ∀ p ∈ c, p ∈ d → ∀ q ∈ c, q ∈ d → p = q)
    (left : ∃ p, p ∈ a ∧ p ∈ b ∧ p ∈ c)
    (middle : ∃ q, q ∈ b ∧ q ∈ c ∧ q ∈ d)
    (right : ∃ r, r ∈ c ∧ r ∈ d ∧ r ∈ e) :
    ∃ p, p ∈ a ∧ p ∈ b ∧ p ∈ c ∧ p ∈ d ∧ p ∈ e := by
  obtain ⟨p,pa,pb,pc⟩ := left
  obtain ⟨q,qb,qc,qd⟩ := middle
  obtain ⟨r,rc,rd,re⟩ := right
  obtain rfl := hbc p pb pc q qb qc
  obtain rfl := hcd p pc qd r rc rd
  exact ⟨p,pa,pb,pc,qd,re⟩

end DesarguesStrip
