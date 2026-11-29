import Mathlib

/-! A twelve-vertex plane in the seven-letter permutation set, the exact
quotient-direction test, and the binary norm encoding of an integral circle. -/

namespace DistinctPlanes

/-- Linear coordinates on the plane, translated to the alphabet 0 through 6. -/
def word (x y : ℤ) : List ℤ :=
  [3+x, 3+y, 3-x-y, 3-x, 3-y, 3+x+y, 3]

def parameters : Fin 12 → ℤ × ℤ :=
  ![(1,2), (2,1), (1,-3), (-3,1), (2,-3), (-3,2),
    (-1,-2), (-2,-1), (-1,3), (3,-1), (-2,3), (3,-2)]

theorem twelve_distinct_permutations :
    (∀ i, (word (parameters i).1 (parameters i).2).Perm [0,1,2,3,4,5,6]) ∧
    (∀ i j, word (parameters i).1 (parameters i).2 =
        word (parameters j).1 (parameters j).2 → i = j) ∧
    ∀ i, (parameters i).1^2 + (parameters i).1*(parameters i).2 +
      (parameters i).2^2 = 7 := by decide

theorem plane_metric (x y : ℝ) :
    x^2+y^2+(-x-y)^2+(-x)^2+(-y)^2+(x+y)^2 =
      4*(x^2+x*y+y^2) := by ring

/-- Four translated copies of the axial slopes and one diagonal block. -/
def sixteenWord (x y : ℤ) : List ℤ :=
  ([8,9,13,14] : List ℤ).flatMap (fun c => [c+x,c-x,c+y,c-y]) ++
    [11+x+y,11+x-y,11-x+y,11-x-y,3,11,19]

def radius65 : Fin 16 → ℤ × ℤ :=
  ![(1,8),(1,-8),(-1,8),(-1,-8),(8,1),(8,-1),(-8,1),(-8,-1),
    (4,7),(4,-7),(-4,7),(-4,-7),(7,4),(7,-4),(-7,4),(-7,-4)]

private def signed {T : Type*} [AddCommGroup T] (x y : T) : List T :=
  [x+y,x-y,-x+y,-x-y]

private def profile {T : Type*} [AddCommGroup T] (x y a b : T) : List T :=
  signed x y ++ signed x a ++ signed x b ++ signed y a ++ signed y b

private theorem map_signed {T U : Type*} [AddCommGroup T] [AddCommGroup U]
    (f : T →+ U) (x y : T) : (signed x y).map f = signed (f x) (f y) := by
  simp [signed]

/-- An identity of twenty signed linear forms. The two parameter points and
all their signed coordinate swaps have the same alphabet. -/
theorem two_orbit_switch (a b : ℤ) :
    (profile (a+2*b) (2*a-b) a b).Perm (profile (2*a+b) (2*b-a) a b) := by
  let f : ℤ × ℤ →+ ℤ :=
    { toFun := fun z => z.1*a+z.2*b
      map_zero' := by simp
      map_add' := by intro x y; simp; ring }
  have coeff :
      (profile ((1,2) : ℤ × ℤ) (2,-1) (1,0) (0,1)).Perm
      (profile (2,1) (-1,2) (1,0) (0,1)) := by decide
  have identity := coeff.map f
  simp only [profile, List.map_append, map_signed] at identity
  simpa [profile, f, sub_eq_add_neg, add_comm] using identity

/-- The sixteen explicit affine words give sixteen distinct permutations of
the consecutive alphabet, and every squared pair distance is multiplied by 12. -/
theorem sixteen_distinct_permutations :
    let f := fun i => sixteenWord (radius65 i).1 (radius65 i).2
    (∀ i, (f i).Perm ((List.range 23).map Int.ofNat)) ∧
    (∀ i j, f i = f j → i = j) ∧
    (∀ i, (radius65 i).1^2 + (radius65 i).2^2 = 65) ∧
    ∀ i j, (List.zipWith (fun a b => (a-b)^2) (f i) (f j)).sum =
      12*(((radius65 i).1-(radius65 j).1)^2 + ((radius65 i).2-(radius65 j).2)^2) := by decide

/-- An explicit common affine two-parameter representation of the words.
The same integer vectors also witness coplanarity over the reals. -/
theorem sixteen_affine_plane :
    ∃ c u v : Fin 23 → ℤ, ∀ (i : Fin 16) (j : Fin 23),
      (sixteenWord (radius65 i).1 (radius65 i).2).getD j 0 =
        c j + (radius65 i).1*u j + (radius65 i).2*v j := by
  let c := fun (j : Fin 23) => (sixteenWord 0 0).getD j 0
  refine ⟨c, fun j => (sixteenWord 1 0).getD j 0 - c j,
    fun j => (sixteenWord 0 1).getD j 0 - c j, ?_⟩
  dsimp only [c]
  decide

/-- The pivot-coordinate test used to group triples by affine plane. -/
theorem quotient_test {ι : Type*} (u v w : ι → ℚ) (p : ι) (hu : u p ≠ 0) :
    (∃ a b : ℚ, ∀ h, w h = a*u h + b*v h) ↔
      ∃ b : ℚ, ∀ h, u p*w h-w p*u h = b*(u p*v h-v p*u h) := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨b, fun i => ?_⟩
    rw [h i, h p]
    ring
  · rintro ⟨b,h⟩
    refine ⟨(w p-b*v p)/u p, b, fun i => ?_⟩
    field_simp
    linear_combination h i

/-- The norm identity uses the Gram entries of two chord vectors.
The affine circle equation on their span is Q(s,t) = A*s+B*t. -/
theorem circle_norm (A B C s t : ℝ)
    (circle : A*s^2+2*C*s*t+B*t^2 = A*s+B*t) :
    (2*(A*B-C^2)*t-A*(B-C))^2 + (A*B-C^2)*(2*(A*s+C*t)-A)^2 =
      A^2*B*(A+B-2*C) := by
  linear_combination 4*A*(A*B-C^2)*circle

/-- The two norm coordinates determine the plane parameters. -/
theorem norm_injective (A B C : ℝ) (hA : A ≠ 0) (hΔ : A*B-C^2 ≠ 0) :
    Function.Injective (fun p : ℝ × ℝ =>
      (2*(A*B-C^2)*p.2-A*(B-C), 2*(A*p.1+C*p.2)-A)) := by
  rintro ⟨s,t⟩ ⟨s',t'⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp at h₁ h₂
  have ht : t = t' := by
    apply (mul_left_cancel₀ hΔ)
    linarith
  subst t'
  have hs : s = s' := by
    apply (mul_left_cancel₀ hA)
    linarith
  exact Prod.ext hs rfl

/-- Even though s,t can have denominators, the norm coordinates are integral
as soon as the dot products A*s+C*t and C*s+B*t are integral. -/
theorem integer_norm_coordinates (A B C x y : ℤ) (s t : ℝ)
    (hx : (x : ℝ) = A*s+C*t) (hy : (y : ℝ) = C*s+B*t) :
    (((2*(A*y-C*x)-A*(B-C) : ℤ) : ℝ), ((2*x-A : ℤ) : ℝ)) =
    (2*((A : ℝ)*B-C^2)*t-A*(B-C), 2*(A*s+C*t)-A) := by
  push_cast
  rw [hx, hy]
  congr 1
  ring

end DistinctPlanes
