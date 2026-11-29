import Mathlib

/-! Eight eligible middle words that cannot all be matched between two
length-three endpoint blocks with both boundary states fixed at zero. -/

namespace Erdos142.RadixPaths

def blockDigits : List ℕ := (List.range 3).flatMap fun a => (List.range 3).flatMap fun b =>
  (List.range 3).map fun c => a+5*b+25*c

private def fits : List ℕ → List ℕ → List ℕ → Bool
  | [], _, _ => true
  | y::ys, X, Z => X.any (fun x => Z.any (fun z =>
    (x+z==2*y+62) && fits ys (X.erase x) (Z.erase z)))

private lemma fits_of_matching (ys X Z : List ℕ) (f g : ℕ → ℕ) (nodup : ys.Nodup)
    (xmem : ∀ y∈ys,f y∈X) (zmem : ∀ y∈ys,g y∈Z)
    (fx : Set.InjOn f {y | y∈ys}) (gz : Set.InjOn g {y | y∈ys})
    (eq : ∀ y∈ys,f y+g y=2*y+62) : fits ys X Z=true := by
  induction ys generalizing X Z with
  | nil => rfl
  | cons y ys ih =>
    have nd := List.nodup_cons.mp nodup
    have inTail (u) (hu : u∈ys) : u∈y::ys := List.mem_cons_of_mem _ hu
    have hy : y∈y::ys := List.mem_cons_self ..
    apply List.any_eq_true.mpr
    refine ⟨f y,xmem y hy,List.any_eq_true.mpr ⟨g y,zmem y hy,?_⟩⟩
    simp only [Bool.and_eq_true,beq_iff_eq]
    refine ⟨eq y hy,ih _ _ nd.2 ?_ ?_ (fx.mono (fun u => inTail u)) (gz.mono (fun u => inTail u))
      (fun u hu => eq u (inTail u hu))⟩
    · intro u hu
      have ne : f u≠f y := fun h => nd.1 (fx (inTail u hu) hy h ▸ hu)
      exact (List.mem_erase_of_ne ne).mpr (xmem u (inTail u hu))
    · intro u hu
      have ne : g u≠g y := fun h => nd.1 (gz (inTail u hu) hy h ▸ hu)
      exact (List.mem_erase_of_ne ne).mpr (zmem u (inTail u hu))

def critical : List ℕ := [31,6,26,30,11,1,27,25]

set_option maxRecDepth 16000 in
theorem eight_obstruction : ¬∃ f g : ℕ → ℕ,
    (∀ y∈critical,f y∈blockDigits ∧ g y∈blockDigits ∧ f y+g y=2*y+62) ∧
    Set.InjOn f {y | y∈critical} ∧ Set.InjOn g {y | y∈critical} := by
  rintro ⟨f,g,eq,fx,gz⟩
  have good := fits_of_matching critical blockDigits blockDigits f g (by decide)
    (fun y hy => (eq y hy).1) (fun y hy => (eq y hy).2.1) fx gz (fun y hy => (eq y hy).2.2)
  have fail : fits critical blockDigits blockDigits=false := by decide +kernel
  simp [fail] at good

end Erdos142.RadixPaths
