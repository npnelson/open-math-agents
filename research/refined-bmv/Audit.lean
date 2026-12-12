import PlanarProjection
import ExactGap
import HingeInverse

/-! Read the types as well as the axiom lists. PlanarExistence is
an explicit hypothesis, not a kernel axiom. continuous_arc_identity
is a separate lemma toward the construction of the analytic input. -/

open RefinedBMVShift OMA.Physics.refined_bmv_general_lower_bound

#check commuting
#check small_count
#check exact_gap_exp
#check exponential_le_product
#check continuous_arc_identity
#check quantitative_of_inputs
#check general_of_planar

#print axioms commuting
#print axioms small_count
#print axioms exact_gap_exp
#print axioms alt_proved
#print axioms symmetric_product_limit
#print axioms exponential_le_product
#print axioms sharp_kernel
#print axioms segment_kernel
#print axioms quadratic_test
#print axioms continuous_arc_identity
#print axioms quantitative_of_inputs
#print axioms general_of_planar
