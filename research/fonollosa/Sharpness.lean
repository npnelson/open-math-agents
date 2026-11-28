import FormalConjectures.Arxiv.«2607.08366».MinModulus

/-! A finite sharpness example for the weighted short-return estimate. -/
namespace FonollosaResearch

private lemma counts (a b c d e f : ℕ) (total : a+b+c+d+e+f=6)
    (mass : (b+3*c+9*d+19*e+39*f)%72=71) :
    a=1 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=1 ∧ f=1 := by
  have hf : f ≤ 6 := by omega
  interval_cases f <;> (first | omega | (
    have he : e ≤ 6 := by omega
    interval_cases e <;> omega))

/-- All six labels are necessary at the target residue. -/
theorem sharp_example_valid :
    Arxiv.«2607.08366».IsValidMod ({0,1,3,9,19,39} : Finset (ZMod 72)) := by
  intro m hs hw x hx
  have h0 : (0 : ZMod 72) ∉ ({1,3,9,19,39} : Finset _) := by decide
  have h1 : (1 : ZMod 72) ∉ ({3,9,19,39} : Finset _) := by decide
  have h3 : (3 : ZMod 72) ∉ ({9,19,39} : Finset _) := by decide
  have h9 : (9 : ZMod 72) ∉ ({19,39} : Finset _) := by decide
  have h19 : (19 : ZMod 72) ∉ ({39} : Finset _) := by decide
  have card : ({0,1,3,9,19,39} : Finset (ZMod 72)).card = 6 := by decide
  simp only [Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_insert h3,
    Finset.sum_insert h9,Finset.sum_insert h19,Finset.sum_singleton,card] at hs hw
  have splitSize : m 0+m 1+m 3+m 9+m 19+m 39 = 6 := by
    omega
  have sumMod : ((m 1+3*m 3+9*m 9+19*m 19+39*m 39 : ℕ) : ZMod 72) = (71 : ℕ) := by
    push_cast
    linear_combination hw
  have congruence := (ZMod.natCast_eq_natCast_iff' _ _ _).mp sumMod
  have allOne := counts _ _ _ _ _ _ splitSize congruence
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private def maskWeight (t : Fin 16) := t.val.testBit

private def residue (t : Fin 16) : ℕ :=
  ((if maskWeight t 0 then 1 else 0) + (if maskWeight t 1 then 3 else 0) +
   (if maskWeight t 2 then 19 else 0) + (if maskWeight t 3 then 39 else 0)) % 72

private def weight (t : Fin 16) : ℕ :=
  (List.range 4).countP (maskWeight t)

private def nextMask (t : Fin 16) (k : ℕ) :=
  (List.finRange 16).find? (fun u => residue u == (residue t + 9*k) % 72)

private def saving (t : Fin 16) : ℕ := Id.run do
  for k in [1:9] do
    if let some u := nextMask t k then
      return 6 - (2*k + weight t - weight u)
  return 0

/-- The step 9 has order eight, so the eight tested steps are a full cycle.
Of the sixteen masks on 1,3,19,39 the total saving is twelve. -/
theorem sharp_example_saving : ((List.finRange 16).map saving).sum = 12 := by decide +kernel

end FonollosaResearch
