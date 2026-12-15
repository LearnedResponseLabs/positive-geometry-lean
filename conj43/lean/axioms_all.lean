/-
axioms_all.lean: the axiom report for all 136 names in the Comparator configurations.

Run from this directory, after the three `lake build` commands of the README:

    lake env lean axioms_all.lean

Every name must depend on no axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
import Conj43
import Conj43.ExtensionsCount
import Conj43.ExtensionsLipschitz
import Conj43.ExtensionsNonvacuous
import Conj43.ExtensionsSandwich
import Conj43.ExtensionsSharp
import Conj43.ExtensionsShift
import Conj43.ExtensionsUniversal
import Conj43.InterfaceChordsProofs
import Conj43.InterfaceCrossingProofs
import Conj43.InterfaceExponentProofs
import Conj43.InterfaceProofs
import Conj43.InterfaceRefinedProofs
import Conj43.NecklaceEmbedding
import Conj43.PartitionCountProofs
import Conj43.Reduction
import Conj43.ReductionSquareProof
import Conj43.VariationalPreimage
import Conj43.WindowLemmasProofs
import DimerRoute.Proofs.Crossing
import TPLoops

#print axioms Conj43.cot_cycle_inequality
#print axioms Conj43.rowdiff
#print axioms Conj43.crossEdges_subset_cover
#print axioms Conj43.winding_one_partition
#print axioms Conj43.not_crossEdge_of_coloop_fst
#print axioms Conj43.coloop_mem_necklace
#print axioms Conj43.Bmat_coloop_row
#print axioms Conj43.PDM_coloop_row
#print axioms Conj43.pairExponent_nonCross
#print axioms Conj43.full_pair_columns_zero
#print axioms Conj43.rowdiff_full_pairs
#print axioms Conj43.cycle_wrap_sum
#print axioms Conj43.delta_cycle_sum
#print axioms Conj43.hessian_psd
#print axioms Conj43.hessian_kernel_components
#print axioms Conj43.hessian_matrix_form
#print axioms Conj43.hessian_matrix_kernel
#print axioms Conj43.hinge_identity
#print axioms Conj43.logSinPrimitive_derivative
#print axioms Conj43.admissible_isOpen
#print axioms Conj43.potential_gradient
#print axioms Conj43.gradient_hessian
#print axioms Conj43.incidence_degree_balance
#print axioms Conj43.gradient_component_shifts
#print axioms Conj43.gradient_edge_constant
#print axioms Conj43.hessian_gauge_positive
#print axioms Conj43.potential_slice_strictConvex
#print axioms Conj43.gradient_slice_strictMonotone
#print axioms Conj43.gradient_slice_injective
#print axioms Conj43.gradient_slice_embedding
#print axioms Conj43.potential_variational_inverse
#print axioms Conj43.measurement_conditional_homeomorphism
#print axioms Conj43.gradient_incidence_openEmbedding
#print axioms Conj43.variational_image_minimizer
#print axioms Conj43.necklace_log_crossing
#print axioms Conj43.necklace_recovery_constant
#print axioms Conj43.necklace_log_hinge
#print axioms Conj43.necklace_log_gradient
#print axioms Conj43.gal512_gradient
#print axioms Conj43.gal512_recovery_incidence
#print axioms Conj43.gal512_measurement_homeomorphism
#print axioms Conj43.gauge_slice_nonempty
#print axioms Conj43.gal512_hypotheses_nonvacuous
#print axioms Conj43.galashin_isLooplessBAP
#print axioms Conj43.galashin_residues
#print axioms Conj43.galashin_injective
#print axioms Conj43.galashin_surjective
#print axioms Conj43.galashin_coloop
#print axioms Conj43.galashin_no_loops
#print axioms Conj43.galashin_rank_range
#print axioms Conj43.galashin_necklace
#print axioms Conj43.crossEdge_iff_affine
#print axioms Conj43.alignment_iff_affine
#print axioms Conj43.crossEdge_irrefl
#print axioms Conj43.chord_endpoints_distinct
#print axioms Conj43.crossEdge_iff_interleave
#print axioms Conj43.encode_clockwise4
#print axioms Conj43.halfopen_a
#print axioms Conj43.halfopen_b
#print axioms Conj43.halfopen_L1
#print axioms Conj43.halfopen_L2
#print axioms Conj43.halfopen_L3
#print axioms Conj43.necklace_iff_refinedArc
#print axioms Conj43.misUD_iff_galashin
#print axioms Conj43.misDU_iff_galashin
#print axioms Conj43.pairExponent_eq_galashin
#print axioms Conj43.winding_eq_wrapped
#print axioms Conj43.partition_card
#print axioms Conj43.partition_advance
#print axioms Conj43.crossEdges_advance
#print axioms Conj43.kappaStar_pos
#print axioms Conj43.kappaStar_lt_tan
#print axioms Conj43.sharp_cot_cycle
#print axioms Conj43.sharp_cot_extremizer
#print axioms Conj43.sharp_laplacian_sandwich
#print axioms Conj43.rank_sum
#print axioms Conj43.shift_bounds
#print axioms Conj43.shift_periodic
#print axioms Conj43.shift_bijective
#print axioms Conj43.shift_rank
#print axioms Conj43.shift_self_le_iff
#print axioms Conj43.elec_shift_eq_ising
#print axioms Conj43.sharp_strong_monotone
#print axioms Conj43.sharp_inverse_lipschitz
#print axioms Conj43.variational_gradient_preimage
#print axioms Conj43.WindowLemmas.walk_advance_multiple
#print axioms Conj43.WindowLemmas.walk_simple_of_advance
#print axioms Conj43.WindowLemmas.active_set_restriction
#print axioms Conj43.WindowLemmas.adjacent_active_ascent
#print axioms Conj43.WindowLemmas.adjacent_ascent_bounds
#print axioms Conj43.WindowLemmas.swap_measure_drop
#print axioms Conj43.WindowLemmas.local_transition_identity
#print axioms Conj43.WindowLemmas.local_transition
#print axioms Conj43.WindowLemmas.winding_arithmetic
#print axioms Conj43.WindowLemmas.control_two_laps
#print axioms Conj43.WindowLemmas.control_nonadjacent_swap
#print axioms Conj43.untwisted_recovery_ratio
#print axioms Conj43.untwisted_recovery_rescale
#print axioms Conj43.untwisted_measurement_homeomorphism
#print axioms Conj43.necklace_conditional_embedding
#print axioms Conj43.necklace_hypotheses_nonvacuous
#print axioms Conj43.necklace_log_needed
#print axioms Conj43.shift_hypotheses_nonvacuous
#print axioms Conj43.sandwich_hypotheses_nonvacuous
#print axioms Conj43.lipschitz_hypotheses_nonvacuous
#print axioms Conj43.kappaStar_lt_succ
#print axioms Conj43.kappaStar_three
#print axioms Conj43.tan_div_three_le_kappaStar
#print axioms Conj43.universal_laplacian_sandwich
#print axioms Conj43.universal_inverse_lipschitz
#print axioms Conj43.triangle_lam
#print axioms Conj43.triangle_sandwich_attained
#print axioms Conj43.triangle_inverse_lipschitz_exact
#print axioms Conj43.triangle_inverse_order_pair
#print axioms Conj43.triangle_not_uniformly_continuous
#print axioms Conj43.mem_component_iff
#print axioms Conj43.restrictEntry_bijective
#print axioms Conj43.restrictBAP_inv
#print axioms Conj43.restrict_crossEdge
#print axioms Conj43.restrict_connected
#print axioms Conj43.component_card_eq_one_iff
#print axioms Conj43.restrict_fixedPointFree
#print axioms Conj43.admissible_iff_components
#print axioms Conj43.slice_homeomorph_components
#print axioms Conj43.singleton_slice
#print axioms Conj43.component_not_sigma_stable
#print axioms Conj43.entryMapOn_not_bijective
#print axioms Conj43.restrict_coloop_fixed
#print axioms Conj43.fixture_two_components
#print axioms Conj43.reduction_homeomorphism_iff
#print axioms TP.deleteLoop_bdd
#print axioms TP.affRank_deleteLoop
#print axioms TP.affLength_deleteLoop
#print axioms TP.decCrossEdge_iff
#print axioms TP.decCrossEdges_eq
#print axioms TP.dec_winding_one_partition
