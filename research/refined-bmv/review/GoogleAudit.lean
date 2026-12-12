/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjectures.OpenQuantumProblems.«40»
import ProblemFortyCore

/-! Check against the original definitions in https://github.com/google-deepmind/formal-conjectures/blob/b1c0814cc18e4a2e62cbec6ff1b278384a8806c2/FormalConjectures/OpenQuantumProblems/40.lean
The imported file has conjecture placeholders. The new proof below does not
invoke them. The final diagnostic checks that both terms have the same type. -/

open scoped Matrix ComplexOrder
namespace OpenQuantumProblem40

theorem lower_verified :
    ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ), A.PosDef → B.PosDef → ∀ n m : ℕ,
      (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
        (wordTraceAverage A B n m).re := by
  intro d A B ha hb n m
  have hw : (wordTraceAverage A B n m).re =
      OMA.Physics.refined_bmv_general_lower_bound.averageTrace n m A B :=
    RefinedBMVShift.bool_mean A B n m
  rw [hw]
  exact RefinedBMVShift.positive_log_bound A B ha hb n m

#check lower_verified
#print axioms lower_verified
#check (fun {P : Prop} (_ _ : P) => True) lower_verified refined_bmv.parts.lower
end OpenQuantumProblem40
