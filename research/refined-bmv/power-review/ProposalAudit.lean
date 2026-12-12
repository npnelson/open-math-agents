import Quantitative

/-! Restatement of the proposed target by Interne52105110 in
https://github.com/lefttosolve2/open-math-agents/pull/217870 .
Fresh definitions here check definitional agreement with the word average.
Only the namespace, imports, comments and proof are adapted. -/
namespace ProposedStatementAudit

open scoped BigOperators

abbrev CMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Multiply in increasing order of position. The chosen sites carry A. -/
noncomputable def word {d len : ℕ} (A B : CMatrix d) (sites : Finset (Fin len)) :
    CMatrix d :=
  (List.ofFn (fun j : Fin len => if j ∈ sites then A else B)).prod

/-- Each n-element subset chooses one formal word of n copies of A and m of B. -/
noncomputable def averageTrace {d : ℕ} (n m : ℕ) (A B : CMatrix d) : ℝ :=
  (∑ s ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard n,
    ((word A B s).trace).re) / (Nat.choose (n + m) n : ℝ)

theorem main (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) := by
  exact RefinedBMVShift.lower_via_powers d n m hd hn hm H K hH hK

#check main
#print axioms main
end ProposedStatementAudit
