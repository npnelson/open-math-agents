import BinomialLaw
import BetaReduction

/-! The beta integral now has no unproved scalar hypothesis. -/
namespace RefinedBMVShift
open OMA.Physics.refined_bmv_general_lower_bound

theorem binomial_laws : BinomialLaws := by
  intro r hr _
  obtain ⟨ν,hν,h,_⟩ := bin_law_exists hr
  exact ⟨ν, inferInstance, h⟩

theorem general_of_slope (d n m : ℕ) (hd : 0 < d) (hn : 0 < n) (hm : 0 < m)
    (H K : CMatrix d) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (transfer : SlopeTransfers d) :
    ((NormedSpace.exp (n • H + m • K)).trace).re ≤
      averageTrace n m (NormedSpace.exp H) (NormedSpace.exp K) :=
  general_of_transfer d n m hd hn hm H K hH hK binomial_laws transfer

#check bin_law_exists
#print axioms binomial_laws
#check general_of_slope
#print axioms general_of_slope
end RefinedBMVShift
