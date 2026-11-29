import CrossingBlocks
import RadixCrossingHost
import RadixIntegerMatching
import RadixMatchingGap
import RadixPathRecovery
import RadixRate
import RadixFiniteObstruction
import RadixCapacity
import RadixCollision
import RadixDisplacement
import RadixUniform
import RadixQuantile
import RadixEndpointOrder
import RadixDigitSum
import RadixPrediction
import RadixCausal
import RadixCarryBias
import RadixWaiting
import RadixForcedRuns
import RadixWindowSharpness
import RadixWindowOverlap
import RadixExcursionGap

/-! Axiom audit for the crossing counts, rotation criterion and examples. -/

open Erdos142.CrossingTriples Erdos142.CrossingRotation
open Erdos142.CrossingBlocks Erdos142.RadixCrossing
open Erdos142.RadixPaths

#print axioms crossing_bound
#print axioms sharp_crossing
#print axioms dense_bound
#print axioms dense_hit
#print axioms deleted_bound
#print axioms rotate_crossings
#print axioms carry_card_of_injective
#print axioms family_cover
#print axioms projected_variance
#print axioms outlier_bound
#print axioms projected_hit
#print axioms certificate_cover
#print axioms certificate_energy
#print axioms all_separated
#print axioms many_carries
#print axioms block_host
#print axioms block_crossing_cover
#print axioms chain_value
#print axioms chain_box
#print axioms chain_injective
#print axioms chain_admissible
#print axioms chain_second_moment
#print axioms projection_barrier
#print axioms residual_lower
#print axioms chain_host
#print axioms endpoint_decode
#print axioms middle_decode
#print axioms path_value
#print axioms actual_crossing
#print axioms recover_low
#print axioms window
#print axioms maximal_cover
#print axioms matching_bound
#print axioms type_matching
#print axioms five_four_three
#print axioms integer_matching
#print axioms rate_bound
#print axioms matching_gap
#print axioms eight_obstruction
#print axioms embed_words
#print axioms Collision.weighted_matching
#print axioms Collision.integer_weighted
#print axioms Capacity.supermultiplicative
#print axioms Capacity.compare
#print axioms Capacity.full_log_rate
#print axioms Displacement.moment
#print axioms Displacement.cross_moment
#print axioms Uniform.cantor_prefix
#print axioms Uniform.pack
#print axioms Uniform.block_cover
#print axioms Quantile.superadditive
#print axioms Quantile.half_shift
#print axioms EndpointOrder.compatible
#print axioms EndpointOrder.middle_bijection
#print axioms EndpointOrder.carry_independent
#print axioms EndpointOrder.reflection
#print axioms EndpointOrder.relabel_carry
#print axioms EndpointOrder.uniform_count
#print axioms EndpointOrder.sandwich
#print axioms DigitSum.middle_marginal
#print axioms DigitSum.endpoint_marginal
#print axioms DigitSum.displacement
#print axioms DigitSum.all_intervals
#print axioms Prediction.full_marginals
#print axioms Prediction.prediction_marginal
#print axioms Causal.adjacent
#print axioms CarryBias.bias
#print axioms Waiting.obstruction
#print axioms ForcedRuns.isolated_split
#print axioms ForcedRuns.all_placements
#print axioms FiveWindow.excursion_mass
#print axioms FiveWindow.code_injective
#print axioms FiveWindow.rank_four
#print axioms FiveWindow.rank_five_sharp
#print axioms FiveWindow.Overlap.mass
#print axioms FiveWindow.quiet_cover
