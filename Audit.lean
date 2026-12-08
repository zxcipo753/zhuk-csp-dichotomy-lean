import ZhukCSP
import Lean.Elab.Print

set_option format.width 240

open Lean in
macro "#print_private_axioms " mod:ident decl:ident : command =>
  let internal := mkIdent (mkPrivateNameCore mod.getId decl.getId)
  `(#print axioms $internal)

-- Absorption
#print axioms ZhukCSP.Term.eval_subst
#print axioms ZhukCSP.Term.eval_tensor
#print axioms ZhukCSP.term_closed
#print axioms ZhukCSP.term_idem
#print axioms ZhukCSP.compatible_term
#print axioms ZhukCSP.abs_of_term
#print axioms ZhukCSP.absorbing_trans
#print axioms ZhukCSP.absorbing_inter
#print axioms ZhukCSP.hom_term
#print axioms ZhukCSP.preimage_absorbs
#print axioms ZhukCSP.neighbor_absorbs
#print axioms ZhukCSP.image_absorbs
#print axioms ZhukCSP.quotient_hom
#print axioms ZhukCSP.exists_minimal_absorbing
#print axioms ZhukCSP.prod_absorbing
#print axioms ZhukCSP.fst_absorbs
#print axioms ZhukCSP.central_subuniverse

-- Affine
#print axioms ZhukCSP.heap_coset_iff
#print axioms ZhukCSP.prime_module_coset
#print axioms ZhukCSP.heap_hom_of_preserves
#print axioms ZhukCSP.affine_wnu_coefficients
#print axioms ZhukCSP.special_affine_is_sum
#print axioms ZhukCSP.heap_congruence_subgroup
#print axioms ZhukCSP.majority_fails_affine_parity
#print axioms ZhukCSP.weighted_preserves_equation
#print axioms ZhukCSP.affine_wnu_preserves_equations
#print axioms ZhukCSP.sum_term_coefficients
#print axioms ZhukCSP.prime_sum_absorber_full
#print axioms ZhukCSP.sum_heap_minor
#print axioms ZhukCSP.sum_invariant_iff_heap

-- AffineCSP
#print axioms ZhukCSP.Gaussian.scatter_dot
#print axioms ZhukCSP.Gaussian.compileTables_iff
#print axioms ZhukCSP.Gaussian.affineCSP_decision
#print axioms ZhukCSP.Gaussian.saturated_affine_lift
#print_private_axioms ZhukCSP.AffineCSP ZhukCSP.Gaussian.flatMap_bound
#print axioms ZhukCSP.Gaussian.vectors_bound
#print axioms ZhukCSP.Gaussian.tableEquations_bound
#print axioms ZhukCSP.Gaussian.affineCSP_field_bound
#print axioms ZhukCSP.Gaussian.sumCSP_decision

-- AffineTables
#print axioms ZhukCSP.Gaussian.dot_functionalRow
#print axioms ZhukCSP.Gaussian.mem_residues
#print axioms ZhukCSP.Gaussian.mem_vectors
#print axioms ZhukCSP.Gaussian.tableEquations_spec
#print axioms ZhukCSP.Gaussian.gaussian_examples

-- Basic
#print axioms ZhukCSP.Atom.eval_map
#print axioms ZhukCSP.Hom.ident
#print axioms ZhukCSP.Hom.comp
#print axioms ZhukCSP.Hom.map_solution
#print axioms ZhukCSP.preserves_proj
#print axioms ZhukCSP.preserves_comp
#print axioms ZhukCSP.poly_proj
#print axioms ZhukCSP.poly_comp
#print axioms ZhukCSP.Poly.solution
#print axioms ZhukCSP.Poly.pp

-- BooleanGadgets
#print_private_axioms ZhukCSP.BooleanGadgets ZhukCSP.exactOne_select
#print axioms ZhukCSP.clauseGadget_correct
#print axioms ZhukCSP.threeSAT_to_oneInThree
#print axioms ZhukCSP.majority_binary_projection
#print axioms ZhukCSP.majority_no_proper_binary_absorption
#print axioms ZhukCSP.majority_linked_proper
#print axioms ZhukCSP.majority_false_center

-- BooleanKey
#print_private_axioms ZhukCSP.BooleanKey ZhukCSP.poly_neg
#print_private_axioms ZhukCSP.BooleanKey ZhukCSP.poly_and
#print axioms ZhukCSP.pc_of_boolean_gates
#print axioms ZhukCSP.negation_of_nonmonotone
#print_private_axioms ZhukCSP.BooleanKey ZhukCSP.flip_poly
#print axioms ZhukCSP.binary_affine_or_pc
#print axioms ZhukCSP.fourTypes_boolean
#print axioms ZhukCSP.pc_wnu_witness

-- CenterEssential
#print axioms ZhukCSP.generated_contains
#print axioms ZhukCSP.generated_closed
#print axioms ZhukCSP.generated_le
#print axioms ZhukCSP.central_cross_excludes
#print axioms ZhukCSP.EssentialBlock.double
#print axioms ZhukCSP.center_no_essential_triple
#print axioms ZhukCSP.central_ternary_absorbs

-- Central
#print axioms ZhukCSP.map_spike
#print axioms ZhukCSP.special_wnu_image
#print axioms ZhukCSP.central_preimage
#print axioms ZhukCSP.central_absorbing
#print axioms ZhukCSP.special_wnu_pi
#print axioms ZhukCSP.binaryFree_pi
#print axioms ZhukCSP.central_projection
#print axioms ZhukCSP.special_wnu_prod
#print axioms ZhukCSP.binaryFree_prod
#print axioms ZhukCSP.central_inter
#print axioms ZhukCSP.central_product
#print axioms ZhukCSP.central_power

-- Consistency
#print axioms ZhukCSP.atomTable_correct
#print axioms ZhukCSP.solution_supported
#print axioms ZhukCSP.support_mono
#print axioms ZhukCSP.pruneStep_subset
#print axioms ZhukCSP.pruneStep_mono
#print axioms ZhukCSP.fixed_iff_oneConsistent
#print axioms ZhukCSP.enforce_spec
#print axioms ZhukCSP.enforce_idempotent
#print axioms ZhukCSP.pruneStep_solution_iff
#print axioms ZhukCSP.enforce_solution_iff
#print axioms ZhukCSP.enforce_csp_iff
#print axioms ZhukCSP.Walk.end_mem
#print axioms ZhukCSP.Walk.connects_append
#print axioms ZhukCSP.Walk.connects_reverse
#print axioms ZhukCSP.connectedValues_trans
#print axioms ZhukCSP.Walk.solution_connects

-- ConsistencyExamples
#print axioms ZhukCSP.pin_propagation
#print axioms ZhukCSP.triangle_one_consistent
#print axioms ZhukCSP.triangle_unsat
#print axioms ZhukCSP.repeated_scope_wipeout

-- CycleReduction
#print_private_axioms ZhukCSP.CycleReduction ZhukCSP.connects_cast
#print axioms ZhukCSP.EdgeSequence.lift
#print axioms ZhukCSP.cycle_value_extends
#print axioms ZhukCSP.safe_cycle_restriction

-- Examples
#print axioms ZhukCSP.majority_laws
#print axioms ZhukCSP.majority_wnu
#print axioms ZhukCSP.minority_malcev
#print axioms ZhukCSP.minority_wnu
#print axioms ZhukCSP.meet_laws
#print axioms ZhukCSP.meet_wnu
#print axioms ZhukCSP.majority_clause
#print axioms ZhukCSP.minority_parity
#print axioms ZhukCSP.meet_implication
#print_private_axioms ZhukCSP.Examples ZhukCSP.partition_count
#print_private_axioms ZhukCSP.Examples ZhukCSP.split_count
#print axioms ZhukCSP.oneInThree_no_wnu
#print axioms ZhukCSP.affine_malcev
#print axioms ZhukCSP.affine_linearEquation
#print axioms ZhukCSP.zmod_two_affine_wnu
#print axioms ZhukCSP.threeSATClause_nontrivial

-- Gaussian
#print_private_axioms ZhukCSP.Gaussian ZhukCSP.Gaussian.get_ofFn
#print axioms ZhukCSP.Gaussian.dot_cons
#print axioms ZhukCSP.Gaussian.eliminate_dot
#print_private_axioms ZhukCSP.Gaussian ZhukCSP.Gaussian.eliminate_iff
#print_private_axioms ZhukCSP.Gaussian ZhukCSP.Gaussian.tail_iff
#print axioms ZhukCSP.Gaussian.extend_solution
#print axioms ZhukCSP.Gaussian.solve_spec
#print axioms ZhukCSP.Gaussian.solve_isSome_iff
#print axioms ZhukCSP.Gaussian.solution_coset
#print axioms ZhukCSP.Gaussian.measuredFind_spec
#print axioms ZhukCSP.Gaussian.measuredSolve_result
#print axioms ZhukCSP.Gaussian.measuredSolve_bound

-- Interpretation
#print axioms ZhukCSP.PP.holds_rename
#print axioms ZhukCSP.PP.holds_single
#print axioms ZhukCSP.flatten_correct
#print axioms ZhukCSP.flatten_size
#print axioms ZhukCSP.flatten_size_bound
#print axioms ZhukCSP.pp_expansion_correct
#print axioms ZhukCSP.Interpretation.atomBlock_correct
#print axioms ZhukCSP.Interpretation.correct

-- KeyTheorem
#print axioms ZhukCSP.kernelEquiv_hom
#print axioms ZhukCSP.exists_simple_quotient
#print axioms ZhukCSP.fourTypes_lift
#print axioms ZhukCSP.fourTypes_reduce_to_simple
#print axioms ZhukCSP.fourTypes_of_pc
#print axioms ZhukCSP.fourTypes_of_cross
#print axioms ZhukCSP.fourTypes_of_order
#print axioms ZhukCSP.primeAffineFactor_of_parallelogram
#print axioms ZhukCSP.fourTypes_of_central_relation
#print axioms ZhukCSP.primeAffineFactor_arity

-- LinkedAbsorption
#print_private_axioms ZhukCSP.LinkedAbsorption ZhukCSP.pinned_tensor
#print axioms ZhukCSP.exists_transitive_term
#print_private_axioms ZhukCSP.LinkedAbsorption ZhukCSP.full_of_shared
#print_private_axioms ZhukCSP.LinkedAbsorption ZhukCSP.tower_symm
#print_private_axioms ZhukCSP.LinkedAbsorption ZhukCSP.tower_refl
#print_private_axioms ZhukCSP.LinkedAbsorption ZhukCSP.tower_mono
#print_private_axioms ZhukCSP.LinkedAbsorption ZhukCSP.shared_compatible
#print_private_axioms ZhukCSP.LinkedAbsorption ZhukCSP.tower_compatible
#print_private_axioms ZhukCSP.LinkedAbsorption ZhukCSP.tower_full
#print axioms ZhukCSP.linked_full_of_transitive_term
#print axioms ZhukCSP.linked_absorption

-- Main
#print axioms ZhukCSP.core_normalization

-- PCRectangles
#print_private_axioms ZhukCSP.PCRectangles ZhukCSP.full_of_row
#print_private_axioms ZhukCSP.PCRectangles ZhukCSP.triple_function_or_full
#print axioms ZhukCSP.pc_triple_full
#print axioms ZhukCSP.central_preimage_meets
#print axioms ZhukCSP.centerFree_pi
#print axioms ZhukCSP.pc_subdirect_decomposition

-- PCRestriction
#print_private_axioms ZhukCSP.PCRestriction ZhukCSP.realizes_comp
#print_private_axioms ZhukCSP.PCRestriction ZhukCSP.rigid_comp
#print axioms ZhukCSP.rigid_agree
#print_private_axioms ZhukCSP.PCRestriction ZhukCSP.rigid_edge
#print axioms ZhukCSP.permutation_repin
#print axioms ZhukCSP.pc_safe_restriction

-- PolyComplete
#print axioms ZhukCSP.power_term
#print axioms ZhukCSP.polynomial_preserves_reflexive_power
#print axioms ZhukCSP.pc_diagonal_power
#print axioms ZhukCSP.pc_congruence_simple
#print axioms ZhukCSP.pc_subdirect_fibers
#print axioms ZhukCSP.polynomial_proj
#print axioms ZhukCSP.polynomial_const
#print axioms ZhukCSP.polynomial_basic
#print axioms ZhukCSP.polynomial_comp
#print axioms ZhukCSP.pc_subdirect_function_or_full
#print axioms ZhukCSP.pc_binary_rectangularity
#print axioms ZhukCSP.pc_iff_diagonal_powers

-- Reductions
#print axioms ZhukCSP.induced_inclusion
#print axioms ZhukCSP.Hom.iterate
#print axioms ZhukCSP.core_inverse
#print axioms ZhukCSP.exists_core_retract
#print axioms ZhukCSP.retract_endomorphism
#print axioms ZhukCSP.retract_solvable
#print axioms ZhukCSP.pins_poly_iff
#print axioms ZhukCSP.removePins_correct
#print axioms ZhukCSP.removePins_size

-- SafeReduction
#print axioms ZhukCSP.projected_refl
#print axioms ZhukCSP.restrict_solution_iff
#print axioms ZhukCSP.safe_nonlinked_pin
#print axioms ZhukCSP.binary_absorbing_box
#print axioms ZhukCSP.safe_binary_subdirect
#print axioms ZhukCSP.linked_component_branches

-- SemilatticeReduction
#print_private_axioms ZhukCSP.SemilatticeReduction ZhukCSP.meet_term
#print axioms ZhukCSP.binary_meet_downward
#print axioms ZhukCSP.meet_domain_solution
#print axioms ZhukCSP.binary_absorbing_meet_reduction

-- SpecialWNU
#print axioms ZhukCSP.common_idempotent_iterate
#print_private_axioms ZhukCSP.SpecialWNU ZhukCSP.wnu_layers
#print axioms ZhukCSP.special_wnu_term
#print axioms ZhukCSP.special_wnu_polymorphism

-- TaylorAbsorption
#print_private_axioms ZhukCSP.TaylorAbsorption ZhukCSP.generator
#print_private_axioms ZhukCSP.TaylorAbsorption ZhukCSP.tensor_slice
#print_private_axioms ZhukCSP.TaylorAbsorption ZhukCSP.taylor_grow
#print axioms ZhukCSP.taylor_transitive_term
#print axioms ZhukCSP.barto_kozik_absorption

-- BinaryPropagation
#print axioms ZhukCSP.full_binary_block
#print axioms ZhukCSP.valid_rows_term
#print axioms ZhukCSP.binary_support_block
#print axioms ZhukCSP.minimal_binary_reduction
#print axioms ZhukCSP.extend_binary_block

-- BridgeCore
#print axioms ZhukCSP.bridge_has_another_edge
#print axioms ZhukCSP.minimal_bridge_full

-- BridgeDifference
#print axioms ZhukCSP.difference_label_of_bridge

-- BridgeExamples
#print axioms ZhukCSP.prime_equality_star
#print axioms ZhukCSP.prime_bridge_diagonal
#print axioms ZhukCSP.parity_bridge_recovery

-- BridgeLatin
#print axioms ZhukCSP.latin_of_minimal_bridge
#print axioms ZhukCSP.minimal_bridge_prime

-- BridgeSupport
#print axioms ZhukCSP.exists_minimal_subset
#print axioms ZhukCSP.exists_minimal_reflexive
#print axioms ZhukCSP.special_wnu_subOp
#print axioms ZhukCSP.exists_prime_bridge_core

-- Bridges
#print axioms ZhukCSP.Bridge.left_extension
#print axioms ZhukCSP.Bridge.comp_diagonal

-- ComponentReduction
#print axioms ZhukCSP.subdirect_cycle_consistent
#print axioms ZhukCSP.subdirect_irreducible
#print axioms ZhukCSP.row_in_component
#print axioms ZhukCSP.component_intersection_one
#print axioms ZhukCSP.component_subdirect
#print axioms ZhukCSP.Walk.supports_forward
#print axioms ZhukCSP.Walk.connects_mono
#print axioms ZhukCSP.component_meets_reduction
#print axioms ZhukCSP.component_card_lt

-- ConstraintBridges
#print axioms ZhukCSP.kernel_of_rectangular
#print axioms ZhukCSP.bridge_of_rectangular_corner
#print axioms ZhukCSP.critical_constraint_bridge

-- Coverings
#print axioms ZhukCSP.ExpandedCover.solution
#print axioms ZhukCSP.ExpandedCover.oneConsistent
#print axioms ZhukCSP.Walk.connects_reindex
#print axioms ZhukCSP.ExpandedCover.parent_walk
#print axioms ZhukCSP.ExpandedCover.cycleConsistent

-- CrucialConstraints
#print axioms ZhukCSP.exists_crucial_family
#print axioms ZhukCSP.scoped_crucial_weakening
#print axioms ZhukCSP.critical_of_crucial_table

-- DomainRank
#print axioms ZhukCSP.domainShapes_cover_subset
#print axioms ZhukCSP.shapeRank_cover_le
#print axioms ZhukCSP.shapeRank_cover_eq
#print axioms ZhukCSP.shapeRank_drop

-- EssentialQuasigroup
#print axioms ZhukCSP.latin_of_pairwise_full
#print axioms ZhukCSP.slice_essential_triple
#print axioms ZhukCSP.pc_or_latin

-- FourTypes
#print axioms ZhukCSP.simple_pc_or_prime
#print axioms ZhukCSP.fourTypes_simple
#print axioms ZhukCSP.fourTypes_finite
#print axioms ZhukCSP.fourTypes_quotient
#print axioms ZhukCSP.fourTypes_of_wnu_template
#print axioms ZhukCSP.totally_reflexive_full

-- IncidenceBridges
#print axioms ZhukCSP.BridgeRoute.adjacent
#print axioms ZhukCSP.BridgeRoute.row
#print axioms ZhukCSP.BridgeRoute.trans
#print axioms ZhukCSP.BridgeRoute.reflexive
#print axioms ZhukCSP.anchor_row_bridges

-- LatinAffine
#print axioms ZhukCSP.LatinWitness.loop
#print axioms ZhukCSP.medial_of_special_loop
#print axioms ZhukCSP.primeAffineFactor_of_latin

-- LinkedBridges
#print axioms ZhukCSP.full_diagonal_of_pair_bridges
#print axioms ZhukCSP.tracks_append
#print axioms ZhukCSP.bridge_tracks_walk
#print axioms ZhukCSP.full_bridge_of_linked

-- LinkedQuotients
#print axioms ZhukCSP.overlap_refl
#print axioms ZhukCSP.overlap_symm
#print axioms ZhukCSP.overlap_mono
#print axioms ZhukCSP.overlap_compatible
#print axioms ZhukCSP.shared_full_of_no_centers
#print axioms ZhukCSP.simple_fiber_dichotomy

-- PrimeBridgeRestriction
#print axioms ZhukCSP.PrimeBridgeLabel.zero_fiber
#print axioms ZhukCSP.split_zero_iff
#print axioms ZhukCSP.split_projection_iff
#print axioms ZhukCSP.safe_restriction_prime_bridge
#print axioms ZhukCSP.absorbing_of_binary_or_central

-- PrimeFibers
#print axioms ZhukCSP.absorbing_coordinate_box
#print axioms ZhukCSP.prime_sum_subuniverse_full
#print axioms ZhukCSP.prime_zero_lifts_absorbing_box

-- RectangularCoordinates
#print axioms ZhukCSP.star_strict
#print axioms ZhukCSP.critical_rectangular_irreducible
#print axioms ZhukCSP.rectangular_star_weakening

-- SafeRestriction
#print axioms ZhukCSP.safeRestriction_linked_rectangular
#print axioms ZhukCSP.safeRestriction_nonlinked_binary

-- SelfBridgeLabel
#print axioms ZhukCSP.prime_label_of_self_bridge

-- SplitTables
#print axioms ZhukCSP.Table.splitRow_iff
#print axioms ZhukCSP.Table.compatible_splitRow
#print axioms ZhukCSP.splitRow_left_total
#print axioms ZhukCSP.table_external_closed

-- WalkAlgebra
#print axioms ZhukCSP.universal_walk
#print axioms ZhukCSP.Walk.closed_on
#print axioms ZhukCSP.component_subuniverse
#print axioms ZhukCSP.component_inherits_reduction

-- Algebraic and covering constructions
#print axioms ZhukCSP.linkedCongruence
#print axioms ZhukCSP.rectangularCongruence
#print axioms ZhukCSP.Bridge.comp
#print axioms ZhukCSP.ExpandedCover.comp
#print axioms ZhukCSP.valueCongruence
#print axioms ZhukCSP.primeDifferenceBridge

-- Phase 4

-- AffineDecision
#print axioms ZhukCSP.FieldChart.affineTest_iff
#print axioms ZhukCSP.FieldChart.imageTable_solution
#print axioms ZhukCSP.FieldChart.unary_iff
#print axioms ZhukCSP.FieldChart.quotient_solvable_iff
#print axioms ZhukCSP.FieldChart.attempt_correct

-- Algorithm
#print axioms ZhukCSP.Algorithm.check_both_safe
#print axioms ZhukCSP.Algorithm.tryCharts_correct
#print axioms ZhukCSP.Algorithm.prepare_leaf
#print axioms ZhukCSP.Algorithm.run_correct
#print axioms ZhukCSP.Algorithm.solve_iff
#print axioms ZhukCSP.Algorithm.sound
#print axioms ZhukCSP.Algorithm.complete

-- AlgorithmBounds
#print axioms ZhukCSP.Algorithm.one_bounded
#print axioms ZhukCSP.Algorithm.two_bounded
#print axioms ZhukCSP.Algorithm.passLimit_mono
#print axioms ZhukCSP.Algorithm.run_bounded
#print axioms ZhukCSP.Algorithm.search_size_bound

-- AlgorithmEntry
#print axioms ZhukCSP.Algorithm.decideInstance_iff
#print axioms ZhukCSP.FieldChart.gaussian_bound

-- AlgorithmExamples
#print axioms ZhukCSP.AlgorithmExamples.parity_satisfied
#print axioms ZhukCSP.AlgorithmExamples.parity_conflict
#print axioms ZhukCSP.AlgorithmExamples.parity_feasible

-- CentralBox
#print axioms ZhukCSP.ternary_box_of_pairs
#print axioms ZhukCSP.central_copies_hit

-- CoverAncestry
#print axioms ZhukCSP.CoverHistory.past_old
#print axioms ZhukCSP.CoverHistory.past_new
#print axioms ZhukCSP.CoverHistory.past_depth
#print axioms ZhukCSP.CoverHistory.new_depth
#print axioms ZhukCSP.CoverHistory.past_before_birth
#print axioms ZhukCSP.CoverHistory.past_friend
#print axioms ZhukCSP.CoverHistory.Chain.join
#print axioms ZhukCSP.CoverHistory.Chain.reverse
#print axioms ZhukCSP.CoverHistory.Chain.ancestor

-- CoverDescent
#print axioms ZhukCSP.CoverHistory.neighbors_finite
#print axioms ZhukCSP.CoverHistory.mem_neighbors
#print axioms ZhukCSP.CoverHistory.reachable_children_finite
#print axioms ZhukCSP.CoverHistory.component_finite
#print axioms ZhukCSP.CoverHistory.disconnected_stage

-- CoverFriendship
#print axioms ZhukCSP.NeighborHistory.roll_back
#print axioms ZhukCSP.NeighborHistory.finite_neighbors_after_stability
#print axioms ZhukCSP.finite_connected_cover_history

-- CoverIrreducibility
#print axioms ZhukCSP.ExpandedCover.fragmented_of_trace
#print axioms ZhukCSP.ExpandedCover.lift_trace_walk
#print axioms ZhukCSP.ExpandedCover.parent_occurs_of_trace
#print axioms ZhukCSP.ExpandedCover.subdirect_of_trace
#print axioms ZhukCSP.ExpandedCover.trace_subdirect_of_inactive
#print axioms ZhukCSP.ExpandedCover.trichotomy
#print axioms ZhukCSP.ExpandedCover.irreducible
#print axioms ZhukCSP.ExpandedCover.inherits_of_solution

-- CoverProjection
#print axioms ZhukCSP.Table.valid_projectOn
#print axioms ZhukCSP.projected_is_cover
#print axioms ZhukCSP.walk_of_not_fragmented
#print axioms ZhukCSP.ExpandedCover.trace_projected
#print axioms ZhukCSP.ExpandedCover.trace_row
#print axioms ZhukCSP.ExpandedCover.diagonal_of_no_origin
#print axioms ZhukCSP.ExpandedCover.trace_solution
#print axioms ZhukCSP.ExpandedCover.same_parent_connects

-- CycleAlgebra
#print axioms ZhukCSP.Table.valid_closed
#print axioms ZhukCSP.pairSeed_closed
#print axioms ZhukCSP.pairStep_closed
#print axioms ZhukCSP.pairClose_closed
#print axioms ZhukCSP.cyclePass_closed
#print axioms ZhukCSP.cyclePrune_closed

-- CycleClosure
#print axioms ZhukCSP.cyclePass_subset
#print axioms ZhukCSP.cyclePass_solution_iff
#print axioms ZhukCSP.cyclePrune_solution_iff
#print axioms ZhukCSP.cyclePass_fixed_consistent
#print axioms ZhukCSP.cyclePrune_consistent
#print axioms ZhukCSP.cyclePrune_idempotent
#print axioms ZhukCSP.cyclePrune_pass_bound
#print axioms ZhukCSP.cyclePrune_size_bound

-- Dispatch
#print axioms ZhukCSP.proper_fibre
#print axioms ZhukCSP.fourTypes_cut
#print axioms ZhukCSP.exists_dispatch_table

-- EquationRecovery
#print axioms ZhukCSP.Gaussian.axisCoefficient_eq
#print axioms ZhukCSP.Gaussian.recoverEquation_correct
#print axioms ZhukCSP.Gaussian.axis_query_count
#print axioms ZhukCSP.Gaussian.recover_zero_fibre

-- FiniteDescent
#print axioms ZhukCSP.FiniteDescent.fixed
#print axioms ZhukCSP.FiniteDescent.subset
#print axioms ZhukCSP.FiniteDescent.invariant
#print axioms ZhukCSP.FiniteDescent.cost_le

-- LabelledRestriction
#print axioms ZhukCSP.LabelledRelaxation.restrict_pc
#print axioms ZhukCSP.LabelledRelaxation.parameters
#print axioms ZhukCSP.labelled_rectangular_weakening

-- LinearLifting
#print axioms ZhukCSP.prime_graph_or_full
#print axioms ZhukCSP.prime_zero_hyperplane
#print axioms ZhukCSP.affine_parameter_lifting

-- NetworkLifting
#print axioms ZhukCSP.linked_network_label
#print axioms ZhukCSP.pc_network_restriction

-- PCLabelLifting
#print axioms ZhukCSP.prime_zero_lifts_pc_box
#print axioms ZhukCSP.prime_fiber_meets_pc

-- PCLinearSeparation
#print axioms ZhukCSP.pc_maltsev_subsingleton
#print axioms ZhukCSP.pc_image_of_sum_subsingleton
#print axioms ZhukCSP.special_sum_of_idempotent
#print axioms ZhukCSP.pc_prime_pair_full

-- PairClosure
#print axioms ZhukCSP.pairClose_spec
#print axioms ZhukCSP.pairClose_keeps
#print axioms ZhukCSP.pairSeed_solution
#print axioms ZhukCSP.pairSeed_card
#print axioms ZhukCSP.pair_fixed_connects

-- RestrictionPolicy
#print axioms ZhukCSP.Algorithm.guard_of_zhuk_laws
#print axioms ZhukCSP.Algorithm.guard_nonlinked
#print axioms ZhukCSP.Algorithm.solveWith_iff

-- SearchCuts
#print axioms ZhukCSP.Search.side_solution_iff
#print axioms ZhukCSP.Search.split_sat
#print axioms ZhukCSP.Search.side_card_lt
#print axioms ZhukCSP.Search.select_none
#print axioms ZhukCSP.Search.local_of_solution
#print axioms ZhukCSP.Search.singleton_leaf

-- SupportTrees
#print axioms ZhukCSP.SupportTree.root_mem
#print axioms ZhukCSP.SupportTree.supported
#print axioms ZhukCSP.SupportTree.conjoin
#print axioms ZhukCSP.treeDomains_prune
#print axioms ZhukCSP.enforce_tree_domains
#print axioms ZhukCSP.tree_obstruction_iff

-- ThreeCopy
#print axioms ZhukCSP.threeCopy_contains
#print axioms ZhukCSP.threeCopy_compatible
#print axioms ZhukCSP.threeCopy_strict_iff
#print axioms ZhukCSP.critical_threeCopy
#print axioms ZhukCSP.map_heapMinor
#print axioms ZhukCSP.threeCopy_lifts_linear

-- ParameterFibres
#print axioms ZhukCSP.LabelledRelaxation.fibre_parameters

-- Constructions and executable entry points
#print axioms ZhukCSP.ExpandedCover.trace
#print axioms ZhukCSP.primeKernel
#print axioms ZhukCSP.cyclePrune
#print axioms ZhukCSP.FieldChart.attempt
#print axioms ZhukCSP.Gaussian.recoverEquation
#print axioms ZhukCSP.Algorithm.run
#print axioms ZhukCSP.Algorithm.solve
#print axioms ZhukCSP.Algorithm.decideInstance

-- Phase 5

-- ActiveComponents
#print axioms ZhukCSP.active_component_one
#print axioms ZhukCSP.active_component_live
#print axioms ZhukCSP.active_component_subdirect
#print axioms ZhukCSP.active_component_proper

-- CentralFamilies
#print axioms ZhukCSP.central_univ
#print axioms ZhukCSP.central_finite_inter
#print axioms ZhukCSP.central_image_onto
#print axioms ZhukCSP.common_central_term
#print axioms ZhukCSP.central_family_hit

-- CentralStrategies
#print axioms ZhukCSP.SupportTree.central_box_projection
#print axioms ZhukCSP.central_refine_at
#print axioms ZhukCSP.extend_central_block
#print axioms ZhukCSP.minimal_central_strategy

-- ComponentIncidences
#print axioms ZhukCSP.Table.pairImage_flip
#print axioms ZhukCSP.connected_of_pairImage
#print axioms ZhukCSP.pairImage_incidence
#print axioms ZhukCSP.pairImage_rectangular

-- ComponentShadowPaths
#print axioms ZhukCSP.component_least_successor
#print axioms ZhukCSP.component_shadow_path

-- ComponentStrategies
#print axioms ZhukCSP.restrictDomains_subset
#print axioms ZhukCSP.component_pc_strategy
#print axioms ZhukCSP.nonlinked_pc_component

-- CongruenceTransport
#print axioms ZhukCSP.congruenceSuccessor_least
#print axioms ZhukCSP.transport_on_rows
#print axioms ZhukCSP.transport_strict
#print axioms ZhukCSP.least_congruence_correspondence

-- ConstraintCovers
#print axioms ZhukCSP.relationCover_closed
#print axioms ZhukCSP.subset_relationCover
#print axioms ZhukCSP.critical_relation_cover
#print axioms ZhukCSP.Table.view_onto
#print axioms ZhukCSP.Table.mem_onScope
#print axioms ZhukCSP.Table.valid_onScope
#print axioms ZhukCSP.Table.compatible_onScope
#print axioms ZhukCSP.Table.valid_cover

-- CoverDisagreement
#print axioms ZhukCSP.ExpandedCover.detects_change
#print axioms ZhukCSP.CopyRow.satisfied_diagonal

-- CrucialCoverHistory
#print axioms ZhukCSP.CrucialIn.not_fragmented
#print axioms ZhukCSP.ExpandedCover.parents_neighbors
#print axioms ZhukCSP.finite_crucial_cover_history

-- CrucialCoverOrigins
#print axioms ZhukCSP.ExpandedCover.Origin.contains_rows
#print axioms ZhukCSP.ExpandedCover.Origin.pulled_closed
#print axioms ZhukCSP.ExpandedCover.Origin.pulled_satisfied
#print axioms ZhukCSP.ExpandedCover.retains_crucial_rows
#print axioms ZhukCSP.ExpandedCover.Origin.hits_essential

-- CrucialCoverTransformations
#print axioms ZhukCSP.t3Delta_agrees
#print axioms ZhukCSP.t2_expanded
#print axioms ZhukCSP.t3_expanded

-- Crucialization
#print axioms ZhukCSP.exists_crucial_network
#print axioms ZhukCSP.CrucialIn.least_cover

-- IncidenceAdjacency
#print axioms ZhukCSP.adjacent_of_equal_intersection
#print axioms ZhukCSP.nonadjacent_split_obstruction
#print axioms ZhukCSP.nonadjacent_linear_split

-- IncidenceComponents
#print axioms ZhukCSP.rowAdjacent_symm
#print axioms ZhukCSP.incidenceComponent_closed
#print axioms ZhukCSP.incidenceComponent_not_fragmented
#print axioms ZhukCSP.minimal_incidence_below

-- InducedDomains
#print axioms ZhukCSP.domainIncl_injective
#print axioms ZhukCSP.domainIncl_hom
#print axioms ZhukCSP.special_wnu_of_injective
#print axioms ZhukCSP.Table.compatible_induced
#print axioms ZhukCSP.component_as_class
#print axioms ZhukCSP.component_fiber_closed

-- MinimalNonlinearProjection
#print axioms ZhukCSP.minimal_binary_solutions_subdirect
#print axioms ZhukCSP.minimal_nonlinear_solutions_subdirect

-- MinimalProjections
#print axioms ZhukCSP.tableSolutions_closed
#print axioms ZhukCSP.solution_eval_onto
#print axioms ZhukCSP.subdirect_of_minimal_projections
#print axioms ZhukCSP.minimal_center_solutions_subdirect
#print axioms ZhukCSP.minimal_pc_solutions_subdirect

-- MinimalStrategies
#print axioms ZhukCSP.pc_refine_at
#print axioms ZhukCSP.extend_pc_block
#print axioms ZhukCSP.minimal_pc_strategy
#print axioms ZhukCSP.minimal_strategy_in_center
#print axioms ZhukCSP.minimal_strategy_in_pc_block

-- MinimalStrongDescent
#print axioms ZhukCSP.MinimalStrongStep.strong
#print axioms ZhukCSP.strict_of_proper_pin
#print axioms ZhukCSP.choose_minimal_strong
#print axioms ZhukCSP.MinimalNonlinearStrategyTo.mono

-- NonlinearStrategy
#print axioms ZhukCSP.strategy_to_pc_trace
#print axioms ZhukCSP.nonlinked_pc_minimal_strategy

-- OptimalBridges
#print axioms ZhukCSP.ReflexiveBridge.comp
#print axioms ZhukCSP.exists_optimal_bridge
#print axioms ZhukCSP.optimalDiagonal_le_of_adjacent
#print axioms ZhukCSP.optimal_eq_of_adjacent

-- PCClassIntersection
#print axioms ZhukCSP.centerFree_image
#print axioms ZhukCSP.pc_class_constant_or_onto
#print axioms ZhukCSP.pc_trace_on_class

-- PCStrategyFactors
#print axioms ZhukCSP.pc_univ
#print axioms ZhukCSP.pc_finite_inter
#print axioms ZhukCSP.polynomiallyComplete_of_equiv
#print axioms ZhukCSP.pc_hom_fiber
#print axioms ZhukCSP.pc_neighbor_fiber

-- PCStrategyPairs
#print axioms ZhukCSP.realize_pc_pairs
#print axioms ZhukCSP.pc_pins_with_root
#print axioms ZhukCSP.pc_factor_box_projection

-- PCStrategyProjection
#print axioms ZhukCSP.pc_block_box_projection
#print axioms ZhukCSP.SupportTree.pc_box_projection

-- PCStrategyTraces
#print axioms ZhukCSP.PCTrace.of_reduction
#print axioms ZhukCSP.SupportTree.realizes_inside_iff
#print axioms ZhukCSP.PCTrace.descend
#print axioms ZhukCSP.PCTrace.finish

-- PCStrongImages
#print axioms ZhukCSP.AbsorberOrCenter.closed
#print axioms ZhukCSP.AbsorberOrCenter.onto
#print axioms ZhukCSP.centerFree_prod
#print axioms ZhukCSP.strong_preserves_pc_pair

-- PCStrongIntersection
#print axioms ZhukCSP.strong_meets_pc_pins
#print axioms ZhukCSP.pc_trace_on_strong

-- RectangularIncidences
#print axioms ZhukCSP.Table.split_local
#print axioms ZhukCSP.RectangularIncidences.replace_one
#print axioms ZhukCSP.RectangularIncidences.saturated

-- RectangularShadow
#print axioms ZhukCSP.Table.pairImage_compatible
#print axioms ZhukCSP.pairImage_subdirect
#print axioms ZhukCSP.Table.shadow_pair
#print axioms ZhukCSP.Table.shadow_transports

-- RetainedCopies
#print axioms ZhukCSP.retained_copy_variable
#print axioms ZhukCSP.retained_copy_tag

-- SharedCoverVariables
#print axioms ZhukCSP.t2_shared_variable
#print axioms ZhukCSP.t3_shared_variable

-- SolutionScope
#print axioms ZhukCSP.solutionTable_compatible
#print axioms ZhukCSP.solutionTable_of_solution
#print axioms ZhukCSP.solutionTable_subdirect
#print axioms ZhukCSP.subdirect_minimal_center

-- StrategyBoxes
#print axioms ZhukCSP.mem_boxDomains
#print axioms ZhukCSP.refineAt_same
#print axioms ZhukCSP.refineAt_other
#print axioms ZhukCSP.SupportTree.box_root_image
#print axioms ZhukCSP.SupportTree.realizes_mono
#print axioms ZhukCSP.SupportTree.extend_inside
#print axioms ZhukCSP.SupportTree.refineAt_pairs

-- StrategyRefinement
#print axioms ZhukCSP.StrategyReduction.full
#print axioms ZhukCSP.StrategyReduction.fiber_nonempty
#print axioms ZhukCSP.enforce_box_reduction
#print axioms ZhukCSP.enforce_refineAt_subset
#print axioms ZhukCSP.minimal_strategy_of_refinements

-- SubdirectBinaryStrategy
#print axioms ZhukCSP.subdirect_minimal_binary

-- T2Obstructions
#print axioms ZhukCSP.t2_glue_parent
#print axioms ZhukCSP.t2_missing_pair
#print axioms ZhukCSP.t2_absence_of_star_intersection

-- T3Assignments
#print axioms ZhukCSP.sideValues_mem
#print axioms ZhukCSP.link_sideValues
#print axioms ZhukCSP.t3_inside
#print axioms ZhukCSP.t3_outside
#print axioms ZhukCSP.t3_shadow
#print axioms ZhukCSP.t3_star
#print axioms ZhukCSP.t3_optimal

-- T3Gluing
#print axioms ZhukCSP.glue_constraint_cut
#print axioms ZhukCSP.crucial_multiple_boundary
#print axioms ZhukCSP.t3_single_boundary
#print axioms ZhukCSP.t3_single_boundary_central
#print axioms ZhukCSP.t3_single_boundary_pc

-- T3IncidenceGluing
#print axioms ZhukCSP.t3_allowed_of_solution
#print axioms ZhukCSP.t3_glue_by_incidences
#print axioms ZhukCSP.t3_absence_of_incidence_tests

-- T3RectangularPaths
#print axioms ZhukCSP.t3_absence_rectangular_paths

-- T3UniformComponent
#print axioms ZhukCSP.t3_absence_uniform_component

-- TaggedCoverRows
#print axioms ZhukCSP.copyParent_side
#print axioms ZhukCSP.copySide_of_parent
#print axioms ZhukCSP.copySide_agree
#print axioms ZhukCSP.mem_copyDomains
#print axioms ZhukCSP.Table.valid_renameSide
#print axioms ZhukCSP.CopyRow.link_iff
#print axioms ZhukCSP.CopyRow.expanded_parent

-- Theorem913Uniform
#print axioms ZhukCSP.uniform_outside_strict
#print axioms ZhukCSP.zhuk_9_13_uniform_nonlinear

-- Theorem94
#print axioms ZhukCSP.zhuk_9_4

-- TreeAlgebra
#print axioms ZhukCSP.SupportTree.OpValue.unique
#print axioms ZhukCSP.SupportTree.OpValue.mem
#print axioms ZhukCSP.SupportTree.OpValue.agree
#print axioms ZhukCSP.SupportTree.realizes_pointwise
#print axioms ZhukCSP.SupportTree.relation_closed
#print axioms ZhukCSP.SupportTree.coord_hom
#print axioms ZhukCSP.SupportTree.coord_onto
#print axioms ZhukCSP.SupportTree.realization_special

-- TreeGluing
#print axioms ZhukCSP.SupportTree.fill_root
#print axioms ZhukCSP.SupportTree.root_mem_realization
#print axioms ZhukCSP.SupportTree.glue_row_one
#print axioms ZhukCSP.SupportTree.glue_row_two
#print axioms ZhukCSP.SupportTree.path_to_root
#print axioms ZhukCSP.SupportTree.path_from_root

-- TreeOccurrences
#print axioms ZhukCSP.SupportTree.label_root
#print axioms ZhukCSP.SupportTree.mem_of_realizes
#print axioms ZhukCSP.SupportTree.holds_iff_realizes
#print axioms ZhukCSP.SupportTree.realizes_restrict

-- TreePaths
#print axioms ZhukCSP.SupportTree.meet_pair_cross
#print axioms ZhukCSP.SupportTree.row_pair_cross
#print axioms ZhukCSP.SupportTree.occurrence_pair_extension
#print axioms ZhukCSP.SupportTree.equal_parent_pair

-- TreePins
#print axioms ZhukCSP.cycle_loops_meet
#print axioms ZhukCSP.SupportTree.pinned_pair
#print axioms ZhukCSP.SupportTree.holds_pin_iff
#print axioms ZhukCSP.SupportTree.pinned_root_image

-- UniformStrongSteps
#print axioms ZhukCSP.StrongStep.at_domain
#print axioms ZhukCSP.binary_term_box
#print axioms ZhukCSP.binary_term_image
#print axioms ZhukCSP.SupportTree.strong_box

-- OneCoordinateShadow
#print axioms ZhukCSP.RectangularIncidences.shadow_one_coordinate
#print axioms ZhukCSP.connected_along_scope_walk

-- T3LinkObstruction
#print axioms ZhukCSP.crucial_nonuniform_crossing

-- Phase 5 constructions
#print axioms ZhukCSP.SupportTree.Pos
#print axioms ZhukCSP.SupportTree.Realizes
#print axioms ZhukCSP.MinimalNonlinearStrategyTo
#print axioms ZhukCSP.StrategyReduction
#print axioms ZhukCSP.MinimalNonlinearReduction
#print axioms ZhukCSP.RectangularIncidences.ofTables
#print axioms ZhukCSP.optimalCongruence
#print axioms ZhukCSP.t2Rows
#print axioms ZhukCSP.t3Rows
#print axioms ZhukCSP.congruenceSuccessor
#print axioms ZhukCSP.incidenceComponent

-- Phase 6
-- AffineCornerCompletion
#print axioms ZhukCSP.cornerExtension_lifts_primeKernel
#print axioms ZhukCSP.cornerExtension_meets_linear_box
#print axioms ZhukCSP.CopyFormula.defines_closed
#print axioms ZhukCSP.boundaryRelation_closed
#print axioms ZhukCSP.copy_subnetwork_rectangular_of_linear_boundary
-- AffineSeparation
#print axioms ZhukCSP.separating_rectangular_subnetworks
#print axioms ZhukCSP.threeCopy_network_extension_iff
#print axioms ZhukCSP.threeCopy_network_extension_of_saturated_exterior
-- AffineStrategyFibers
#print axioms ZhukCSP.SumFiber.preimage
#print axioms ZhukCSP.SumFiber.inter_family
#print axioms ZhukCSP.sum_label_heap
#print axioms ZhukCSP.normalize_sum_label
#print axioms ZhukCSP.SumFiber.onto_presentation
-- BinaryStrategyRefinement
#print axioms ZhukCSP.SupportTree.binary_box_projection
#print axioms ZhukCSP.minimal_binary_domain_box
-- BoundaryStrategyStages
#print axioms ZhukCSP.StrategyStage.boundaryAt_subdirect
#print axioms ZhukCSP.StrategyStage.boundaryAt_closed
#print axioms ZhukCSP.StrategyStage.NonlinearPrefix.markInside
#print axioms ZhukCSP.StrategyStage.projected_linear_extension
-- CaseTwoLifting
#print axioms ZhukCSP.StrategyStage.nonlinear_prefix_boundary_corner
#print axioms ZhukCSP.StrategyStage.case_two_nonlinear_history
-- CopyFormulas
#print axioms ZhukCSP.CopyFormula.defines_atom
#print axioms ZhukCSP.CopyFormula.contains
#print axioms ZhukCSP.CopyFormula.read_subst
#print axioms ZhukCSP.CopyFormula.defines_subst
-- CornerStrategyStages
#print axioms ZhukCSP.cornerRows_diagonal
#print axioms ZhukCSP.cornerRows_subdirect
#print axioms ZhukCSP.cornerRows_closed
#print axioms ZhukCSP.cornerRows_of_corners
#print axioms ZhukCSP.cornerRows_typed
-- CrucialSeparation
#print axioms ZhukCSP.exists_key_copy_separators
#print axioms ZhukCSP.separating_tuple_in_threeCopy
-- ExposedTrace
#print axioms ZhukCSP.StrategyStage.initial_fullPin
#print axioms ZhukCSP.StrategyStage.Prefix.trace_fullPin
-- ExposedWitnesses
#print axioms ZhukCSP.StrategyStage.exposed_closed
#print axioms ZhukCSP.StrategyStage.exposed_special
#print axioms ZhukCSP.StrategyStage.exposedCoord_hom
#print axioms ZhukCSP.StrategyStage.exposedCoord_onto
#print axioms ZhukCSP.StrategyStage.exposedIncl_hom
#print axioms ZhukCSP.StrategyStage.exposedIncl_range
#print axioms ZhukCSP.StrategyStage.exposed_edge_range
-- KeyTupleCovers
#print axioms ZhukCSP.orbitFormula_defines
#print axioms ZhukCSP.copyRelations_subst
#print axioms ZhukCSP.keyTuple_of_maximal_copy
-- LinearBoxProjection
#print axioms ZhukCSP.saturated_label_presentation
#print axioms ZhukCSP.linear_box_projection
-- LinearFiberSizes
#print axioms ZhukCSP.sum_fiber_translate
#print axioms ZhukCSP.fiberCount_le_output
#print axioms ZhukCSP.linear_fiberCount_eq
#print axioms ZhukCSP.linear_fibers_rectangular
-- LinearHiddenDomains
#print axioms ZhukCSP.linear_hidden_domain_extension
#print axioms ZhukCSP.linear_hidden_domains_of_corner
-- LinearIncidenceFactors
#print axioms ZhukCSP.Congruence.sum_heap
#print axioms ZhukCSP.Congruence.sum_quotient_eq
#print axioms ZhukCSP.linear_incidence_saturation
-- LinearStrategyBlocks
#print axioms ZhukCSP.primeCoordinates_kernel
#print axioms ZhukCSP.primeCoordinates_hom
#print axioms ZhukCSP.primeCoordinates_idem
#print axioms ZhukCSP.LinearStrategyBlock.sumFiber
-- MinimalLinearProjections
#print axioms ZhukCSP.minimal_linear_iff_class
#print axioms ZhukCSP.minimal_linear_solutions_subdirect
#print axioms ZhukCSP.zhuk_8_5
-- MixedBlockIntersections
#print axioms ZhukCSP.binary_meets_center
#print axioms ZhukCSP.pc_image_block
#print axioms ZhukCSP.nonlinear_meets_sumFiber
#print axioms ZhukCSP.strong_meets_pc_block
-- MixedMinimalStrategies
#print axioms ZhukCSP.mixed_central_refine
#print axioms ZhukCSP.mixed_pc_refine
#print axioms ZhukCSP.mixed_minimal_center
#print axioms ZhukCSP.mixed_minimal_pc
-- MixedStrategyIntersection
#print axioms ZhukCSP.binary_pins_in_closed
#print axioms ZhukCSP.mixed_block_intersection
-- MixedStrategyPrefixes
#print axioms ZhukCSP.StrategyStage.Inside.refl
#print axioms ZhukCSP.StrategyStage.Inside.trans
#print axioms ZhukCSP.StrategyStage.domainBlock_typed
#print axioms ZhukCSP.StrategyStage.Prefix.first
#print axioms ZhukCSP.StrategyStage.Prefix.last
#print axioms ZhukCSP.StrategyStage.Prefix.inside
#print axioms ZhukCSP.StrategyStage.fits_mono
-- MixedTreePins
#print axioms ZhukCSP.SupportTree.realizes_pattern
#print axioms ZhukCSP.SupportTree.pattern_subdirect
#print axioms ZhukCSP.SupportTree.pattern_closed
#print axioms ZhukCSP.SupportTree.mixed_pin_pair
-- MixedWalkPins
#print axioms ZhukCSP.Walk.readBy_step
#print axioms ZhukCSP.Walk.exists_readBy
#print axioms ZhukCSP.mixed_loops_meet
#print axioms ZhukCSP.expanded_tree_mixed_pins
-- PrimeCharacterSeparation
#print axioms ZhukCSP.separating_prime_character
#print axioms ZhukCSP.strategyExponent_squarefree
#print axioms ZhukCSP.primeCoordinates_killed
-- ProjectedStrategyDescent
#print axioms ZhukCSP.StrategyStage.HiddenProjections.fits
#print axioms ZhukCSP.StrategyStage.ProjectedPrefix.toPrefix
#print axioms ZhukCSP.StrategyStage.ProjectedPrefix.pinned_final
-- SeparatingNetworks
#print axioms ZhukCSP.separating_key_subnetworks
-- StrategyBlockBoxes
#print axioms ZhukCSP.StrategyKind.trace
#print axioms ZhukCSP.StrategyKind.inter_family
#print axioms ZhukCSP.StrategyKind.box
#print axioms ZhukCSP.pc_family_hit
#print axioms ZhukCSP.hit_with_one_more
-- StrategyBlockTraces
#print axioms ZhukCSP.StrategyKind.closed
#print axioms ZhukCSP.pc_block_singleton_or_full
#print axioms ZhukCSP.StrategyKind.pc_coordinate
#print axioms ZhukCSP.StrategyKind.pc_trace
-- SubconstraintCopies
#print axioms ZhukCSP.boundaryRelation_iff
#print axioms ZhukCSP.CopyFormula.parent_site
#print axioms ZhukCSP.CopyFormula.mem_domains
#print axioms ZhukCSP.CopyFormula.defines_network
-- SumAbsorption
#print axioms ZhukCSP.sum_term_add
#print axioms ZhukCSP.sum_absorber_full
#print axioms ZhukCSP.sum_centerFree
#print axioms ZhukCSP.sum_binaryFree
#print axioms ZhukCSP.sum_pc_block_full
-- Theorem826
#print axioms ZhukCSP.StrategyStage.zhuk_8_26
#print axioms ZhukCSP.StrategyStage.zhuk_8_26_all_arities
#print axioms ZhukCSP.StrategyStage.Prefix.pinned_final
-- Theorems92and93
#print axioms ZhukCSP.zhuk_9_3
#print axioms ZhukCSP.zhuk_9_2
-- ThreeCopyPartitions
#print axioms ZhukCSP.cornerExtension_contains
#print axioms ZhukCSP.cornerFormula_defines
#print axioms ZhukCSP.cornerExtension_iff_threeCopy
-- ThreeCopyStrategy
#print axioms ZhukCSP.StrategyStage.projected_threeCopy_meets_linear
#print axioms ZhukCSP.StrategyStage.NonlinearPrefix.projected
#print axioms ZhukCSP.StrategyStage.zhuk_8_28_nonlinear_prefix
-- Strategy predicates and covering construction
#print axioms ZhukCSP.StrategyKind.Block
#print axioms ZhukCSP.StrategyStage.Edge
#print axioms ZhukCSP.StrategyStage.Prefix
#print axioms ZhukCSP.StrategyStage.ProjectedPrefix
#print axioms ZhukCSP.LinearStrategyBlock
#print axioms ZhukCSP.KeyTuple
#print axioms ZhukCSP.CopyFormula.covering
-- Local constraints and coverings on the initial domains
#print axioms ZhukCSP.zhuk_8_5_relation
#print axioms ZhukCSP.Table.reduced_rows_subdirect
#print axioms ZhukCSP.ExpandedCover.mem_restrictedDomains
#print axioms ZhukCSP.ExpandedCover.onRestriction
#print axioms ZhukCSP.zhuk_8_26_1

-- Phase 7

-- AbsorbingDiagonal
#print axioms ZhukCSP.absorbing_diagonal

-- AffineJointStep
#print axioms ZhukCSP.StrategyStage.case_two_joint_step

-- AffineStrategyDomains
#print axioms ZhukCSP.OneConsistent.of_same_columns
#print axioms ZhukCSP.StrategyStage.exterior_linear_box

-- CornerWeakening
#print axioms ZhukCSP.Table.corner_closed
#print axioms ZhukCSP.Table.corner_valid
#print axioms ZhukCSP.Table.corner_witness

-- CrucialRectangularity
#print axioms ZhukCSP.StrategyStage.crucial_row_rectangular_of_ranked_safety
#print axioms ZhukCSP.StrategyStage.zhuk_9_8_of_ranked_safety

-- CrucialRowDescent
#print axioms ZhukCSP.StrategyStage.Prefix.snoc
#print axioms ZhukCSP.StrategyStage.MinimalHistory.snoc
#print axioms ZhukCSP.StrategyStage.crucial_row_linear

-- CutRowSpans
#print axioms ZhukCSP.StrategyStage.cutJoin_closed
#print axioms ZhukCSP.StrategyStage.cutJoin_subdirect
#print axioms ZhukCSP.StrategyStage.splice_fits
#print axioms ZhukCSP.StrategyStage.cutJoin_corner

-- ExposedTowers
#print axioms ZhukCSP.StrategyStage.Prefix.exposedTower
#print axioms ZhukCSP.StrategyStage.Prefix.exposedFlag

-- ForkFiberRepair
#print axioms ZhukCSP.StrategyCarrier.Span.pulled_cross_closed
#print axioms ZhukCSP.StrategyCarrier.Span.affine_repair
#print axioms ZhukCSP.StrategyCarrier.Span.nonlinear_repair

-- InhabitedMinimalReductions
#print axioms ZhukCSP.StrategyStage.MinimalDomainStep.one_of_rows
#print axioms ZhukCSP.StrategyStage.MinimalDomainStep.oneConsistent
#print axioms ZhukCSP.StrategyStage.MinimalDomainStep.cycleConsistent
#print axioms ZhukCSP.StrategyStage.MinimalDomainStep.irreducible
#print axioms ZhukCSP.StrategyStage.zhuk_8_6_nonpc

-- MinimalBoxProjection
#print axioms ZhukCSP.minimal_box_output
#print axioms ZhukCSP.zhuk_8_3

-- MinimalCoverStages
#print axioms ZhukCSP.ExpandedCover.stage_inducedBy
#print axioms ZhukCSP.ExpandedCover.restricted_rank_lt

-- MinimalHistory
#print axioms ZhukCSP.StrategyStage.MinimalHistory.inside
#print axioms ZhukCSP.StrategyStage.Inside.table_closed
#print axioms ZhukCSP.StrategyStage.MinimalHistory.inherits
#print axioms ZhukCSP.StrategyStage.MinimalHistory.toPrefix

-- MinimalPathProjection
#print axioms ZhukCSP.StrategyStage.PathFormula.reduced_diagonal
#print axioms ZhukCSP.StrategyStage.PathFormula.reduced_full

-- MinimalShapeDrop
#print axioms ZhukCSP.StrategyStage.domainBlock_preimage_onto
#print axioms ZhukCSP.StrategyStage.MinimalDomainStep.strict_rank

-- MixedCaseTwoLifting
#print axioms ZhukCSP.StrategyStage.Prefix.markInside
#print axioms ZhukCSP.StrategyStage.mixed_prefix_boundary_corner
#print axioms ZhukCSP.StrategyStage.case_two_exact_box
#print axioms ZhukCSP.StrategyStage.case_two_mixed_history

-- NetworkFormulas
#print axioms ZhukCSP.StrategyStage.NetworkFormulas.direct_model
#print axioms ZhukCSP.StrategyStage.NetworkFormulas.edge_connects
#print axioms ZhukCSP.StrategyStage.NetworkFormulas.path_correct
#print axioms ZhukCSP.StrategyStage.NetworkFormulas.reduced_cycles

-- NonlinearCaseDescent
#print axioms ZhukCSP.StrategyStage.case_one_joint_step
#print axioms ZhukCSP.StrategyStage.singleton_boundary_extension

-- OccurrenceFormulas
#print axioms ZhukCSP.StrategyStage.OccurrenceFormula.full_reduced
#print axioms ZhukCSP.StrategyStage.OccurrenceFormula.op_value_eq
#print axioms ZhukCSP.StrategyStage.OccurrenceFormula.atom_holds

-- PCDiagonalFibers
#print axioms ZhukCSP.pc_full_diagonal

-- PCDiagonalQuotient
#print axioms ZhukCSP.pc_triple_corners
#print axioms ZhukCSP.pc_quotient_diagonal

-- PCDiagonalSurjection
#print axioms ZhukCSP.pc_diagonal_minimal
#print axioms ZhukCSP.zhuk_7_19

-- PCEqualizerTrace
#print axioms ZhukCSP.pc_equalizer_trace

-- PCFormulaRows
#print axioms ZhukCSP.StrategyStage.OccurrenceFormula.special_pi_all
#print axioms ZhukCSP.StrategyStage.OccurrenceFormula.coord_hom'
#print axioms ZhukCSP.StrategyStage.OccurrenceFormula.pc_of_subdirect
#print axioms ZhukCSP.StrategyStage.OccurrenceFormula.reduced_coord

-- PCFullFiberTerm
#print axioms ZhukCSP.pc_full_fiber_term
#print axioms ZhukCSP.term_full_fiber

-- PCIdentifications
#print axioms ZhukCSP.pc_color_after_joins
#print axioms ZhukCSP.pc_trace_after_joins

-- PCNetworkGluing
#print axioms ZhukCSP.StrategyStage.NetworkFormulas.separate_covered
#print axioms ZhukCSP.StrategyStage.NetworkFormulas.pc_allRows

-- PCPathProjection
#print axioms ZhukCSP.StrategyStage.PathFormula.pc_full
#print axioms ZhukCSP.StrategyStage.PathFormula.pc_diagonal

-- PCProductFactors
#print axioms ZhukCSP.pc_product_factor
#print axioms ZhukCSP.pc_product_splice

-- PathFormulas
#print axioms ZhukCSP.StrategyStage.PathFormula.point_connects
#print axioms ZhukCSP.StrategyStage.PathFormula.join_connects
#print axioms ZhukCSP.StrategyStage.PathFormula.equalEnds_output

-- PathRowCoverage
#print axioms ZhukCSP.StrategyStage.OccurrenceFormula.atom_covered
#print axioms ZhukCSP.StrategyStage.PathFormula.join_covered
#print axioms ZhukCSP.StrategyStage.NetworkFormulas.path_covered
#print axioms ZhukCSP.StrategyStage.OccurrenceFormula.Covered.box_pc
#print axioms ZhukCSP.StrategyStage.NetworkFormulas.pc_cycles

-- ProjectedParents
#print axioms ZhukCSP.ProjectedColumns.domain_iff
#print axioms ZhukCSP.ProjectedColumns.valid_tables
#print axioms ZhukCSP.ProjectedColumns.is_projected
#print axioms ZhukCSP.ProjectedColumns.rows_iff
#print axioms ZhukCSP.ProjectedColumns.solution_rows

-- ProjectedPathDescent
#print axioms ZhukCSP.ProjectedColumns.forgetPath_correct
#print axioms ZhukCSP.ProjectedColumns.reduced_linked

-- ProjectionFormulas
#print axioms ZhukCSP.StrategyStage.NetworkFormulas.assignment_iff
#print axioms ZhukCSP.StrategyStage.NetworkFormulas.allRows_subdirect

-- RankedCornerDescent
#print axioms ZhukCSP.StrategyStage.crucial_row_nonlinear
#print axioms ZhukCSP.StrategyStage.single_table_corner_descent

-- RankedKeySubnetworks
#print axioms ZhukCSP.ExpandedCover.solutions_subdirect
#print axioms ZhukCSP.CopyFormula.restricted_eq
#print axioms ZhukCSP.separating_key_subnetworks_below

-- RankedSafeRestriction
#print axioms ZhukCSP.StrategyStage.Inside.inducedBy
#print axioms ZhukCSP.StrategyStage.MinimalDomainStep.solutions_subdirect
#print axioms ZhukCSP.StrategyStage.MinimalDomainStep.stage_inside

-- StrategyAlternatives
#print axioms ZhukCSP.StrategyStage.exclusions_of_no_choice
#print axioms ZhukCSP.StrategyStage.proper_class_of_no_choice

-- StrategyCarriers
#print axioms ZhukCSP.StrategyCarrier.hom_comp
#print axioms ZhukCSP.StrategyCarrier.Admissible.hom
#print axioms ZhukCSP.StrategyCarrier.admissible_id
#print axioms ZhukCSP.StrategyCarrier.sub_val_admissible
#print axioms ZhukCSP.StrategyCarrier.restrictMap_hom
#print axioms ZhukCSP.StrategyCarrier.restrictMap_range

-- StrategyFlagIntersection
#print axioms ZhukCSP.SumFiber.inter
#print axioms ZhukCSP.StrategyCarrier.AffineFlag.meet
#print axioms ZhukCSP.StrategyCarrier.AffineFlag.pairPull
#print axioms ZhukCSP.StrategyCarrier.AffineFlag.at_zero
#print axioms ZhukCSP.StrategyCarrier.AffineFlag.split

-- StrategyPullbacks
#print axioms ZhukCSP.StrategyCarrier.Admissible.restrict
#print axioms ZhukCSP.StrategyCarrier.fromRange_spec
#print axioms ZhukCSP.StrategyCarrier.fromRange_admissible
#print axioms ZhukCSP.StrategyCarrier.pullback_step

-- StrategyRankDescent
#print axioms ZhukCSP.mem_rawDomain
#print axioms ZhukCSP.shapeRank_strict_of_shared_drop

-- StrategySpans
#print axioms ZhukCSP.StrategyCarrier.Span.edge_closed
#print axioms ZhukCSP.StrategyCarrier.Span.ofRelation_edge
#print axioms ZhukCSP.StrategyCarrier.Span.joined_closed
#print axioms ZhukCSP.StrategyCarrier.Span.lo_good
#print axioms ZhukCSP.StrategyCarrier.Span.li_good
#print axioms ZhukCSP.StrategyCarrier.Span.ro_good
#print axioms ZhukCSP.StrategyCarrier.Span.ri_good
#print axioms ZhukCSP.StrategyCarrier.Span.fork_of_three
#print axioms ZhukCSP.StrategyCarrier.Span.swap_corners

-- StrategyTowers
#print axioms ZhukCSP.StrategyCarrier.Tower.good
#print axioms ZhukCSP.StrategyCarrier.Tower.injective
#print axioms ZhukCSP.StrategyCarrier.Tower.append
#print axioms ZhukCSP.StrategyCarrier.Tower.pull
#print axioms ZhukCSP.StrategyCarrier.AffineFlag.chosen_before
#print axioms ZhukCSP.StrategyCarrier.AffineFlag.pull

-- Theorem828
#print axioms ZhukCSP.StrategyStage.zhuk_8_28

-- Theorem86
#print axioms ZhukCSP.ProjectedColumns.pc_linked
#print axioms ZhukCSP.StrategyStage.MinimalDomainStep.pc_irreducible
#print axioms ZhukCSP.StrategyStage.zhuk_8_6

-- ThreeRowShift
#print axioms ZhukCSP.StrategyCarrier.Hom.map_heap
#print axioms ZhukCSP.StrategyCarrier.heap_same
#print axioms ZhukCSP.StrategyCarrier.Span.cross_refl
#print axioms ZhukCSP.StrategyCarrier.Span.cross_closed
#print axioms ZhukCSP.StrategyCarrier.Span.cross_fork
#print axioms ZhukCSP.StrategyCarrier.Span.shift_left
#print axioms ZhukCSP.StrategyCarrier.Span.shift_right
#print axioms ZhukCSP.StrategyCarrier.Span.shift_cross
#print axioms ZhukCSP.StrategyCarrier.Span.shift_left_mem
#print axioms ZhukCSP.StrategyCarrier.Span.shift_right_mem

-- TwoSideHead
#print axioms ZhukCSP.StrategyCarrier.Span.move_inner
#print axioms ZhukCSP.StrategyCarrier.Span.restrict_left

-- TwoSideStrategyDescent
#print axioms ZhukCSP.StrategyCarrier.Span.descend_left
#print axioms ZhukCSP.StrategyCarrier.two_sided_descent
#print axioms ZhukCSP.StrategyCarrier.zhuk_8_27
#print axioms ZhukCSP.SafeRestrictionAt
#print axioms ZhukCSP.SafeRestrictionBelow
#print axioms ZhukCSP.StrategyStage.MinimalDomainStep
#print axioms ZhukCSP.StrategyStage.MinimalHistory
#print axioms ZhukCSP.StrategyStage.InducedBy
#print axioms ZhukCSP.StrategyStage.NonlinearChoice
#print axioms ZhukCSP.ExpandedCover.minimalStep

-- Subnetwork restriction, incidence traces, and the Case 2 auxiliary formula
#print axioms ZhukCSP.shared_restrict_absorbing
#print axioms ZhukCSP.absorbing_central_incidence_network
#print axioms ZhukCSP.LinearShared.absorption_shared_edge
#print axioms ZhukCSP.RectangularIncidences.shadow_anchor
#print axioms ZhukCSP.RectangularIncidences.shadow_anchor_in_box
#print axioms ZhukCSP.CopiedComponentData
#print axioms ZhukCSP.CopiedComponentFormula
#print axioms ZhukCSP.markedCopyRows
#print axioms ZhukCSP.CopiedComponentFormula.restore
#print axioms ZhukCSP.copiedComponent_of_t3
#print axioms ZhukCSP.CopyFamily.liftedCut
#print axioms ZhukCSP.CopyFamily.public_splice
#print axioms ZhukCSP.CopyFamily.lift_corner
#print axioms ZhukCSP.CopyFamily.extract_family
#print axioms ZhukCSP.CopyFamily.publicTuple
#print axioms ZhukCSP.CopyFamily.chosen_boundary
#print axioms ZhukCSP.CopyFamily.others_satisfied
#print axioms ZhukCSP.CopyFamily.realize_others
#print axioms ZhukCSP.CopyFormula.Aux
#print axioms ZhukCSP.CopyFormula.auxParent
#print axioms ZhukCSP.CopyFormula.atRow
#print axioms ZhukCSP.CopyFormula.atRow_parent
#print axioms ZhukCSP.CopyFormula.defines_iff_aux
#print axioms ZhukCSP.scopeNetwork
#print axioms ZhukCSP.scopeCover
#print axioms ZhukCSP.scope_solution_iff
#print axioms ZhukCSP.StrategyStage.scope_compatible
#print axioms ZhukCSP.StrategyStage.exterior_class_domains
#print axioms ZhukCSP.StrategyStage.exterior_class_step
#print axioms ZhukCSP.CopyFamily.repair_family_cut
#print axioms ZhukCSP.CopiedComponentFormula.restoreRow
#print axioms ZhukCSP.first_copied_weakening
#print axioms ZhukCSP.CornerNetwork.replaced_of_corners
#print axioms ZhukCSP.CornerNetwork.replaced_of_corner
#print axioms ZhukCSP.StrategyStage.PairHits
#print axioms ZhukCSP.StrategyStage.solution_pairHits
#print axioms ZhukCSP.StrategyStage.subdirect_binary_hit
#print axioms ZhukCSP.StrategyStage.subdirect_nonlinear_hit
#print axioms ZhukCSP.variableRank
#print axioms ZhukCSP.shapeRank_le_variableRank
#print axioms ZhukCSP.variableRank_mono
#print axioms ZhukCSP.variableRank_eq_shapeRank
#print axioms ZhukCSP.StrategyStage.interior_pairs_of_variable_rank
#print axioms ZhukCSP.StrategyStage.interior_pairs_of_distinct
#print axioms ZhukCSP.StrategyStage.InteriorPairCondition
#print axioms ZhukCSP.StrategyStage.joint_corner_descent
#print axioms ZhukCSP.StrategyStage.ProjectedPrefix.snoc
#print axioms ZhukCSP.StrategyStage.MinimalHistory.rank_le
#print axioms ZhukCSP.StrategyStage.JointHistory
#print axioms ZhukCSP.StrategyStage.JointHistory.start
#print axioms ZhukCSP.StrategyStage.JointHistory.snoc
#print axioms ZhukCSP.StrategyStage.JointHistory.exterior_rank
#print axioms ZhukCSP.StrategyStage.JointHistory.glue
#print axioms ZhukCSP.KeyTuple.repairs_at
#print axioms ZhukCSP.kernel_of_omitted_star
#print axioms ZhukCSP.kernel_of_reduced_star
#print axioms ZhukCSP.adjacent_of_return_bridges
#print axioms ZhukCSP.KeyBoundary.SortAt
#print axioms ZhukCSP.KeyBoundary.tuple
#print axioms ZhukCSP.KeyBoundary.rows
#print axioms ZhukCSP.KeyBoundary.repaired_corner
#print axioms ZhukCSP.bridge_of_key_incidence_traces
#print axioms ZhukCSP.zhuk_8_14
#print axioms ZhukCSP.linear_incidence_network
#print axioms ZhukCSP.LinearShared.mix
#print axioms ZhukCSP.LinearShared.mix_mem
#print axioms ZhukCSP.LinearShared.heap_diag
#print axioms ZhukCSP.LinearShared.kernel_mix_right
#print axioms ZhukCSP.LinearShared.kernel_mix_left
#print axioms ZhukCSP.LinearShared.projection
#print axioms ZhukCSP.LinearShared.tagged
#print axioms ZhukCSP.LinearShared.shared_tagged_iff
#print axioms ZhukCSP.CornerNetwork.readSite
#print axioms ZhukCSP.CornerNetwork.read_original
#print axioms ZhukCSP.CornerNetwork.parent_read
#print axioms ZhukCSP.CornerNetwork.exteriorCut
#print axioms ZhukCSP.CornerNetwork.read_exterior
#print axioms ZhukCSP.CornerNetwork.exterior_corner
#print axioms ZhukCSP.CornerNetwork.Var
#print axioms ZhukCSP.CornerNetwork.parent
#print axioms ZhukCSP.CornerNetwork.original
#print axioms ZhukCSP.CornerNetwork.side
#print axioms ZhukCSP.CornerNetwork.copySite
#print axioms ZhukCSP.CornerNetwork.parent_original
#print axioms ZhukCSP.CornerNetwork.parent_copy
#print axioms ZhukCSP.CornerNetwork.exterior
#print axioms ZhukCSP.CornerNetwork.interior
#print axioms ZhukCSP.CornerNetwork.base
#print axioms ZhukCSP.CornerNetwork.old
#print axioms ZhukCSP.CornerNetwork.replaced
#print axioms ZhukCSP.CornerNetwork.oldRows
#print axioms ZhukCSP.CornerNetwork.replacedRows
#print axioms ZhukCSP.CornerNetwork.jointRows
#print axioms ZhukCSP.CornerNetwork.exterior_columns
#print axioms ZhukCSP.CornerNetwork.interior_columns
#print axioms ZhukCSP.CornerNetwork.restore
#print axioms ZhukCSP.corner_eq_of_boundary_term
#print axioms ZhukCSP.rectangular_key_family_of_boundary_term
#print axioms ZhukCSP.nonsingletonSubdomains
#print axioms ZhukCSP.replacementRank
#print axioms ZhukCSP.replacementRank_le_all
#print axioms ZhukCSP.replacementRank_eq_of_at_most_two
#print axioms ZhukCSP.subdomainShapes_onVars
#print axioms ZhukCSP.replacementRank_onVars
#print axioms ZhukCSP.StrategyStage.interior_pairs_of_nonsingleton_budget
#print axioms ZhukCSP.CornerNetwork.replacement_of_rank_budget
#print axioms ZhukCSP.Bridge.anchorBridge
#print axioms ZhukCSP.Bridge.anchor_diagonal
#print axioms ZhukCSP.Bridge.anchor_identical
#print axioms ZhukCSP.Bridge.exists_optimal_anchor
#print axioms ZhukCSP.first_coordinate_switch
#print axioms ZhukCSP.RectangularKeyFamily.outside_switch
#print axioms ZhukCSP.PrimeBridgeLabel.anchor_representative
#print axioms ZhukCSP.split_copied_delete_of_absorption
#print axioms ZhukCSP.PrivateAffineProjection.Plane
#print axioms ZhukCSP.PrivateAffineProjection.Site
#print axioms ZhukCSP.PrivateAffineProjection.rows
#print axioms ZhukCSP.PrivateAffineProjection.rows_heap_closed
#print axioms ZhukCSP.PrivateAffineProjection.row
#print axioms ZhukCSP.PrivateAffineProjection.pinned
#print axioms ZhukCSP.PrivateAffineProjection.line
#print axioms ZhukCSP.PrivateAffineProjection.pinned_mem
#print axioms ZhukCSP.PrivateAffineProjection.raw_pinned
#print axioms ZhukCSP.PrivateAffineProjection.line_nontrivial_proper
#print_private_axioms ZhukCSP.PrivateAffineProjection ZhukCSP.PrivateAffineProjection.shape_membership
#print axioms ZhukCSP.PrivateAffineProjection.nonsingleton_projection_rank_grows
#print axioms ZhukCSP.CornerNetwork.ranked_replacement_at_most_two
#print axioms ZhukCSP.StrategyStage.MinimalDomainStep.smaller_of_common_shape
#print axioms ZhukCSP.ranked_rectangular_key_family
#print axioms ZhukCSP.RectangularKeyFamily
#print axioms ZhukCSP.rectangular_key_family_of_subdomain_safety
#print axioms ZhukCSP.rectangular_key_family_below_lost_domain
#print axioms ZhukCSP.RenamedRows
#print axioms ZhukCSP.RenamedRows.covering
#print axioms ZhukCSP.RenamedRows.compatible
#print axioms ZhukCSP.RenamedRows.oneOn
#print axioms ZhukCSP.RenamedRows.liftPrefix
#print axioms ZhukCSP.subdomainShapes
#print axioms ZhukCSP.shapeRank_mono
#print axioms ZhukCSP.mem_subdomainShapes
#print axioms ZhukCSP.shapeRank_le_subdomains
#print axioms ZhukCSP.subdomainShapes_below_lost
#print axioms ZhukCSP.CornerNetwork.replacement_of_subdomain_safety
#print axioms ZhukCSP.CornerNetwork.replacement_of_distinct_domains
#print axioms ZhukCSP.shapeRank_le_of_larger_lost
#print axioms ZhukCSP.StrategyStage.RepresentsRetained
#print axioms ZhukCSP.StrategyStage.retained_presentation
#print axioms ZhukCSP.StrategyStage.interior_pairs_of_retained
#print axioms ZhukCSP.StrategyStage.sum_reduction_left
#print axioms ZhukCSP.StrategyStage.sum_reduction_right
#print axioms ZhukCSP.StrategyStage.interior_ranked_hit
#print axioms ZhukCSP.StrategyStage.joint_nonlinear_scoped
#print axioms ZhukCSP.StrategyStage.onVars_pcStage
#print axioms ZhukCSP.StrategyStage.scope_reduction
#print axioms ZhukCSP.StrategyStage.scope_safe_restrict
#print axioms ZhukCSP.CopyFamily.Outer
#print axioms ZhukCSP.CopyFamily.All
#print axioms ZhukCSP.CopyFamily.outerParent
#print axioms ZhukCSP.CopyFamily.parent
#print axioms ZhukCSP.CopyFamily.publicName
#print axioms ZhukCSP.CopyFamily.auxSite
#print axioms ZhukCSP.CopyFamily.chosenSite
#print axioms ZhukCSP.CopyFamily.outer_aux
#print axioms ZhukCSP.CopyFamily.parent_chosen
#print axioms ZhukCSP.CopyFamily.others
#print axioms ZhukCSP.CopyFamily.chosen
#print axioms ZhukCSP.CopyFamily.familyRows
#print axioms ZhukCSP.CopyFamily.chosenRows
#print axioms ZhukCSP.StrategyStage.singletonSurjections
#print axioms ZhukCSP.StrategyStage.subdirect_hit_of_nonsingleton_shapes
#print axioms ZhukCSP.SplitCopiedAnchor
#print axioms ZhukCSP.split_copied_joined_iff
#print axioms ZhukCSP.split_copied_after_delete
#print axioms ZhukCSP.variableDomains
#print axioms ZhukCSP.mem_variableDomains
#print axioms ZhukCSP.StrategyStage.variableCover
#print axioms ZhukCSP.StrategyStage.onVars
#print axioms ZhukCSP.StrategyStage.onVars_induced
#print axioms ZhukCSP.StrategyStage.Inside.onVars
#print axioms ZhukCSP.StrategyStage.MinimalDomainStep.onVars
#print axioms ZhukCSP.StrategyStage.MinimalHistory.onVars
#print axioms ZhukCSP.StrategyStage.onVars_rank_le
#print axioms ZhukCSP.StrategyStage.MinimalDomainStep.rank_le
#print axioms ZhukCSP.CornerNetwork.copy_solution
#print axioms ZhukCSP.CornerNetwork.replacement_of_interior_pairs
#print axioms ZhukCSP.StrategyStage.DomainSurjections.box
#print axioms ZhukCSP.StrategyStage.DomainSurjections.mem_box
#print axioms ZhukCSP.StrategyStage.DomainSurjections.oneConsistent
#print axioms ZhukCSP.StrategyStage.DomainSurjections.reduction
#print axioms ZhukCSP.StrategyStage.DomainSurjections.ranked_hit
#print axioms ZhukCSP.StrategyStage.DomainSurjections
#print axioms ZhukCSP.StrategyStage.DomainSurjections.section_through
#print axioms ZhukCSP.StrategyStage.DomainSurjections.table
#print axioms ZhukCSP.StrategyStage.DomainSurjections.mem_table
#print axioms ZhukCSP.StrategyStage.DomainSurjections.compatible
#print axioms ZhukCSP.StrategyStage.DomainSurjections.subdirect

-- AbsorbingDividingSteps
#print axioms ZhukCSP.Simplified.quotient_star_iff
#print axioms ZhukCSP.Simplified.typed_dividing_extension
#print axioms ZhukCSP.Simplified.next_at_absorbing_parent
#print axioms ZhukCSP.Simplified.next_after_local_history

-- AffineRowSeparation
#print axioms ZhukCSP.Simplified.affine_coset_separator
#print axioms ZhukCSP.Simplified.row_image_heap
#print axioms ZhukCSP.Simplified.critical_row_equation

-- AlgebraicTreeReductions
#print axioms ZhukCSP.Simplified.enforce_closed_box
#print axioms ZhukCSP.Simplified.maximal_algebraic_tree_reduction

-- BinaryProjectionExample
#print axioms ZhukCSP.Simplified.BinaryProjectionExample.w
#print axioms ZhukCSP.Simplified.BinaryProjectionExample.special
#print axioms ZhukCSP.Simplified.BinaryProjectionExample.meetTerm
#print axioms ZhukCSP.Simplified.BinaryProjectionExample.joinTerm
#print axioms ZhukCSP.Simplified.BinaryProjectionExample.point_absorbs
#print axioms ZhukCSP.Simplified.BinaryProjectionExample.corners
#print axioms ZhukCSP.Simplified.BinaryProjectionExample.corners_not_binary
#print axioms ZhukCSP.Simplified.BinaryProjectionExample.row
#print axioms ZhukCSP.Simplified.BinaryProjectionExample.row_closed
#print axioms ZhukCSP.Simplified.BinaryProjectionExample.row_subdirect
#print axioms ZhukCSP.Simplified.BinaryProjectionExample.independent_binary_projection

-- BooleanIncidenceLabel
#print axioms ZhukCSP.Simplified.BooleanIncidence.w
#print axioms ZhukCSP.Simplified.BooleanIncidence.special
#print axioms ZhukCSP.Simplified.BooleanIncidence.eqCon
#print axioms ZhukCSP.Simplified.BooleanIncidence.equality_star
#print axioms ZhukCSP.Simplified.BooleanIncidence.equality_irreducible
#print axioms ZhukCSP.Simplified.BooleanIncidence.no_prime_label
#print axioms ZhukCSP.Simplified.BooleanIncidence.label_of_equiv

-- CentralBoxes
#print axioms ZhukCSP.Simplified.central_box
#print axioms ZhukCSP.Simplified.central_projection
#print axioms ZhukCSP.Simplified.common_binary_projection
#print axioms ZhukCSP.Simplified.absorbing_projection
#print axioms ZhukCSP.Simplified.binary_meets_central

-- CentralImages
#print axioms ZhukCSP.Simplified.image_closed
#print axioms ZhukCSP.Simplified.cross_avoids_subalgebra
#print axioms ZhukCSP.Simplified.central_image

-- CentralObstructions
#print axioms ZhukCSP.Simplified.geometric_common_ternary
#print axioms ZhukCSP.Simplified.geometric_pairwise_intersection
#print axioms ZhukCSP.Simplified.minimal_central_pair
#print axioms ZhukCSP.Simplified.mixed_pins_intersect

-- CompatibleFactorImages
#print axioms ZhukCSP.Simplified.Factor.descend
#print axioms ZhukCSP.Simplified.Factor.descend_map
#print axioms ZhukCSP.Simplified.factor_step_image
#print axioms ZhukCSP.Simplified.step_image_of_kernel
#print axioms ZhukCSP.Simplified.Subalg.saturate
#print axioms ZhukCSP.Simplified.saturation_step

-- ComponentPinRestriction
#print axioms ZhukCSP.Simplified.reachableVars
#print axioms ZhukCSP.Simplified.componentRows
#print axioms ZhukCSP.Simplified.row_reachable
#print axioms ZhukCSP.Simplified.component_unfragmented
#print axioms ZhukCSP.Simplified.restore_component
#print axioms ZhukCSP.Simplified.nonlinked_component_safe

-- ConnectedIncidencePaths
#print axioms ZhukCSP.Simplified.ConnectedIncidences
#print axioms ZhukCSP.Simplified.InternalBridges
#print axioms ZhukCSP.Simplified.incidence_route
#print axioms ZhukCSP.Simplified.common_variable_adjacent
#print axioms ZhukCSP.Simplified.incidence_tracks_path
#print axioms ZhukCSP.Simplified.perfect_of_internal_bridges

-- ConnectedParameterLifting
#print axioms ZhukCSP.Simplified.parameter_fibre_crucial
#print axioms ZhukCSP.Simplified.connected_parameter_hyperplane
#print axioms ZhukCSP.Simplified.difference_label

-- ConnectedRowExample
#print axioms ZhukCSP.Simplified.BooleanIncidence.V
#print axioms ZhukCSP.Simplified.BooleanIncidence.side
#print axioms ZhukCSP.Simplified.BooleanIncidence.mate
#print axioms ZhukCSP.Simplified.BooleanIncidence.across
#print axioms ZhukCSP.Simplified.BooleanIncidence.mate_laws
#print axioms ZhukCSP.Simplified.BooleanIncidence.row
#print axioms ZhukCSP.Simplified.BooleanIncidence.net
#print axioms ZhukCSP.Simplified.BooleanIncidence.dom
#print axioms ZhukCSP.Simplified.BooleanIncidence.bit
#print axioms ZhukCSP.Simplified.BooleanIncidence.op
#print axioms ZhukCSP.Simplified.BooleanIncidence.op_hom
#print axioms ZhukCSP.Simplified.BooleanIncidence.op_special
#print axioms ZhukCSP.Simplified.BooleanIncidence.row_iff
#print axioms ZhukCSP.Simplified.BooleanIncidence.compatible
#print axioms ZhukCSP.Simplified.BooleanIncidence.subdirect
#print axioms ZhukCSP.Simplified.BooleanIncidence.linked
#print axioms ZhukCSP.Simplified.BooleanIncidence.fill_here
#print axioms ZhukCSP.Simplified.BooleanIncidence.fill_other
#print axioms ZhukCSP.Simplified.BooleanIncidence.shared_iff
#print axioms ZhukCSP.Simplified.BooleanIncidence.incidences
#print axioms ZhukCSP.Simplified.BooleanIncidence.connected
#print axioms ZhukCSP.Simplified.BooleanIncidence.absent_labels
#print axioms ZhukCSP.Simplified.BooleanIncidence.connected_linked_without_label

-- CopiedPCClassLifting
#print axioms ZhukCSP.Simplified.zero_lift_shared_pc_class

-- CoverClassSpectra
#print axioms ZhukCSP.Simplified.CompatibleCover
#print axioms ZhukCSP.Simplified.CompatibleCover.identity
#print axioms ZhukCSP.Simplified.CompatibleCover.spectrum
#print axioms ZhukCSP.Simplified.CompatibleCover.identity_spectrum
#print axioms ZhukCSP.Simplified.CompatibleCover.spectrum_mono
#print axioms ZhukCSP.Simplified.CompatibleCover.maximal_spectrum

-- CoverPrimeRestriction
#print axioms ZhukCSP.Simplified.CrucialRows
#print axioms ZhukCSP.Simplified.row_witness_of_crucial
#print axioms ZhukCSP.Simplified.all_weaker_of_cover
#print axioms ZhukCSP.Simplified.crucial_cover_excludes_linked_subinstance

-- CriticalCoordinateRepairs
#print axioms ZhukCSP.Simplified.incidence_of_equal_tail
#print axioms ZhukCSP.Simplified.update_incidence
#print axioms ZhukCSP.Simplified.forgetColumn
#print axioms ZhukCSP.Simplified.forgetColumn_closed
#print axioms ZhukCSP.Simplified.forgetColumn_strict
#print axioms ZhukCSP.Simplified.critical_punctures
#print axioms ZhukCSP.Simplified.crucial_incidence_irreducible

-- CriticalPCFactorPairs
#print axioms ZhukCSP.Simplified.missing_pc_factor_pair
#print axioms ZhukCSP.Simplified.critical_pc_row_graph

-- CriticalRowBridges
#print axioms ZhukCSP.Simplified.rowPairs
#print axioms ZhukCSP.Simplified.pairs_detect
#print axioms ZhukCSP.Simplified.pairs_flip
#print axioms ZhukCSP.Simplified.pairs_stable
#print axioms ZhukCSP.Simplified.pairs_domain
#print axioms ZhukCSP.Simplified.bridge_from_punctures
#print axioms ZhukCSP.Simplified.internal_of_critical

-- DividingCongruences
#print axioms ZhukCSP.Simplified.algebra
#print axioms ZhukCSP.Simplified.Factor
#print axioms ZhukCSP.Simplified.Factor.kernel
#print axioms ZhukCSP.Simplified.factorOfCongruence
#print axioms ZhukCSP.Simplified.factor_kernel_iff
#print axioms ZhukCSP.Simplified.Factor.precomp
#print axioms ZhukCSP.Simplified.LinearEquality
#print axioms ZhukCSP.Simplified.DividingType
#print axioms ZhukCSP.Simplified.DividingType.matches
#print axioms ZhukCSP.Simplified.dividing_classification
#print axioms ZhukCSP.Simplified.PerfectLinear

-- EmptyRowHyperplane
#print axioms ZhukCSP.Simplified.prime_character_onto
#print axioms ZhukCSP.Simplified.parameters_of_local_equation
#print axioms ZhukCSP.Simplified.empty_row_hyperplane

-- FullStarFactors
#print axioms ZhukCSP.Simplified.simple_of_full_star
#print axioms ZhukCSP.Simplified.full_star_pc_iff
#print axioms ZhukCSP.Simplified.full_star_linear_iff
#print axioms ZhukCSP.Simplified.root_factor_data
#print axioms ZhukCSP.Simplified.root_pc_factor

-- GeometricCenters
#print axioms ZhukCSP.Simplified.arms
#print axioms ZhukCSP.Simplified.Central
#print axioms ZhukCSP.Simplified.central_of_relational
#print axioms ZhukCSP.Simplified.central_universe
#print axioms ZhukCSP.Simplified.generated_map
#print axioms ZhukCSP.Simplified.central_preimage
#print axioms ZhukCSP.Simplified.central_intersection

-- GeometricEssential
#print axioms ZhukCSP.Simplified.geometric_double
#print axioms ZhukCSP.Simplified.geometric_no_essential_triple

-- GeometricTernary
#print axioms ZhukCSP.Simplified.geometric_ternary_absorbs

-- GlobalCongruenceStars
#print axioms ZhukCSP.Simplified.extension_image
#print axioms ZhukCSP.Simplified.extension_preimage
#print axioms ZhukCSP.Simplified.star_pull_iff
#print axioms ZhukCSP.Simplified.irreducible_pull_iff
#print axioms ZhukCSP.Simplified.Factor.star_iff
#print axioms ZhukCSP.Simplified.Factor.irreducible_iff

-- LinearFactorTypes
#print axioms ZhukCSP.Simplified.linear_of_prime_presentation
#print axioms ZhukCSP.Simplified.linear_not_polynomially_complete

-- LinkedFreeRelations
#print axioms ZhukCSP.Simplified.BACFree.relational
#print axioms ZhukCSP.Simplified.linked_full_of_free
#print axioms ZhukCSP.Simplified.linked_not_both_free
#print axioms ZhukCSP.Simplified.reflexive_image_full

-- LocalDividingParents
#print axioms ZhukCSP.Simplified.LocalHistory
#print axioms ZhukCSP.Simplified.LocalHistory.strong
#print axioms ZhukCSP.Simplified.local_absorbing_part
#print axioms ZhukCSP.Simplified.absorbing_trace_inside
#print axioms ZhukCSP.Simplified.local_absorbing_envelope
#print axioms ZhukCSP.Simplified.LocalHistory.absorbs_of_sfree
#print axioms ZhukCSP.Simplified.next_after_local_steps

-- LocalStrongBoxes
#print axioms ZhukCSP.Simplified.Subalg.box
#print axioms ZhukCSP.Simplified.local_box_chain
#print axioms ZhukCSP.Simplified.local_box_image

-- LocalStrongTraces
#print axioms ZhukCSP.Simplified.AbsorptionChain
#print axioms ZhukCSP.Simplified.AbsorptionChain.strong
#print axioms ZhukCSP.Simplified.AbsorptionChain.trans
#print axioms ZhukCSP.Simplified.AbsorptionChain.map
#print axioms ZhukCSP.Simplified.Subalg.trace
#print axioms ZhukCSP.Simplified.local_trace_step
#print axioms ZhukCSP.Simplified.absorption_trace

-- LocalTreeHistories
#print axioms ZhukCSP.Simplified.AbsorptionChain.clip
#print axioms ZhukCSP.Simplified.domainAlg
#print axioms ZhukCSP.Simplified.tree_closure_local_history

-- MinimalDividingClasses
#print axioms ZhukCSP.Simplified.parallel_factor_block
#print axioms ZhukCSP.Simplified.DividesParent
#print axioms ZhukCSP.Simplified.common_class
#print axioms ZhukCSP.Simplified.minimal_multi_iff_class

-- MinimalTableReductions
#print axioms ZhukCSP.Simplified.MinimalMulti
#print axioms ZhukCSP.Simplified.singleton_of_separating
#print axioms ZhukCSP.Simplified.supportedValues
#print axioms ZhukCSP.Simplified.minimal_table_projection
#print axioms ZhukCSP.Simplified.separating_table_reduction

-- PCPinExtensions
#print axioms ZhukCSP.Simplified.root_pc_tree_pins
#print axioms ZhukCSP.Simplified.root_pc_feasible_reduction
#print axioms ZhukCSP.Simplified.root_pc_strategy

-- PrimeCoordinateRows
#print axioms ZhukCSP.Simplified.ColumnLabels
#print axioms ZhukCSP.Simplified.readColumns
#print axioms ZhukCSP.Simplified.readRowColumns
#print axioms ZhukCSP.Simplified.restrictColumns
#print axioms ZhukCSP.Simplified.row_labels_hom
#print axioms ZhukCSP.Simplified.row_labels_idem
#print axioms ZhukCSP.Simplified.row_labels_killed
#print axioms ZhukCSP.Simplified.prime_coordinate_empty_row

-- PrimeOccurrenceRelaxation
#print axioms ZhukCSP.Simplified.incidence_canonical
#print axioms ZhukCSP.Simplified.prime_occurrence
#print axioms ZhukCSP.Simplified.critical_prime_incidence

-- RectangularEndpointBridge
#print axioms ZhukCSP.Simplified.EndpointRelation
#print axioms ZhukCSP.Simplified.EndpointRelation.leftCon
#print axioms ZhukCSP.Simplified.EndpointRelation.rightCon
#print axioms ZhukCSP.Simplified.EndpointRelation.change_left
#print axioms ZhukCSP.Simplified.EndpointRelation.change_right
#print axioms ZhukCSP.Simplified.EndpointRelation.zhuk_33

-- ReflexiveAbsorptionPaths
#print axioms ZhukCSP.Simplified.map_eqv_path
#print axioms ZhukCSP.Simplified.path_inside_absorber
#print axioms ZhukCSP.Simplified.ambient_absorption
#print axioms ZhukCSP.Simplified.AbsorptionChain.absorbs
#print axioms ZhukCSP.Simplified.eqv_iff_overlap

-- RelativeDividingFactors
#print axioms ZhukCSP.Simplified.SeparatesParent
#print axioms ZhukCSP.Simplified.maximal_separating_congruence
#print axioms ZhukCSP.Simplified.free_larger_quotient
#print axioms ZhukCSP.Simplified.dividing_above

-- RootPCIntersections
#print axioms ZhukCSP.Simplified.root_pc_subuniverse
#print axioms ZhukCSP.Simplified.root_multi_pc_subuniverse
#print axioms ZhukCSP.Simplified.root_pc_pairs

-- SaturatedStrongSteps
#print axioms ZhukCSP.Simplified.image_preimage_subalg
#print axioms ZhukCSP.Simplified.local_preimage_iff
#print axioms ZhukCSP.Simplified.factor_saturate_strict
#print axioms ZhukCSP.Simplified.local_quotient_step
#print axioms ZhukCSP.Simplified.local_saturation_can_collapse

-- SimultaneousTraces
#print axioms ZhukCSP.Simplified.BothIn
#print axioms ZhukCSP.Simplified.BothIn.restrict
#print axioms ZhukCSP.Simplified.step_meets_both
#print axioms ZhukCSP.Simplified.strong_meets_both
#print axioms ZhukCSP.Simplified.sfree_inside_both

-- SinglePinSeparation
#print axioms ZhukCSP.Simplified.maximal_feasible_pins
#print axioms ZhukCSP.Simplified.pickedBox
#print axioms ZhukCSP.Simplified.linear_row_noncrucial_of_single_pin

-- StrongFactorSteps
#print axioms ZhukCSP.Simplified.BACFree.image
#print axioms ZhukCSP.Simplified.BACFree.image_subalg
#print axioms ZhukCSP.Simplified.Factor.fibre
#print axioms ZhukCSP.Simplified.Factor.fibre_step
#print axioms ZhukCSP.Simplified.pc_full_star
#print axioms ZhukCSP.Simplified.full_star_factor

-- StrongHomomorphisms
#print axioms ZhukCSP.Simplified.LocalType.pull
#print axioms ZhukCSP.Simplified.LocalType.map
#print axioms ZhukCSP.Simplified.Factor.image_pull
#print axioms ZhukCSP.Simplified.stepAt_pull
#print axioms ZhukCSP.Simplified.strong_pull
#print axioms ZhukCSP.Simplified.multi_pull
#print axioms ZhukCSP.Simplified.local_step_image

-- StrongStepExistence
#print axioms ZhukCSP.Simplified.NextBlock
#print axioms ZhukCSP.Simplified.local_block_lift
#print axioms ZhukCSP.Simplified.next_of_not_free
#print axioms ZhukCSP.Simplified.next_of_dividing_factor
#print axioms ZhukCSP.Simplified.next_at_root

-- StrongSubalgebras
#print axioms ZhukCSP.Simplified.Subalg
#print axioms ZhukCSP.Simplified.Subalg.alg
#print axioms ZhukCSP.Simplified.Subalg.full
#print axioms ZhukCSP.Simplified.Subalg.image
#print axioms ZhukCSP.Simplified.Subalg.preimage
#print axioms ZhukCSP.Simplified.Subalg.ext
#print axioms ZhukCSP.Simplified.LocalType
#print axioms ZhukCSP.Simplified.LocalType.block
#print axioms ZhukCSP.Simplified.SFree
#print axioms ZhukCSP.Simplified.BACFree
#print axioms ZhukCSP.Simplified.BACFree.sFree
#print axioms ZhukCSP.Simplified.StrongType
#print axioms ZhukCSP.Simplified.universalCongruence
#print axioms ZhukCSP.Simplified.StepAt
#print axioms ZhukCSP.Simplified.Step
#print axioms ZhukCSP.Simplified.Strong
#print axioms ZhukCSP.Simplified.Strong.subset
#print axioms ZhukCSP.Simplified.Strong.trans
#print axioms ZhukCSP.Simplified.MultiStep
#print axioms ZhukCSP.Simplified.MultiStep.refl

-- Theorem41PrimeBranch
#print axioms ZhukCSP.Simplified.relative_zero_lift
#print axioms ZhukCSP.Simplified.safe_at_prime_incidence

-- Theorem42PrimeBranch
#print axioms ZhukCSP.Simplified.zero_lift_pc_class
#print axioms ZhukCSP.Simplified.pc_linear_pair

-- Theorem44PrimeIncidence
#print axioms ZhukCSP.Simplified.cover_implies_split
#print axioms ZhukCSP.Simplified.parameter_set_at_prime
#print axioms ZhukCSP.Simplified.parameter_set_of_connected_critical

-- TreeReductionSteps
#print axioms ZhukCSP.Simplified.maximal_tree_reduction
#print axioms ZhukCSP.Simplified.binary_pin_extension
#print axioms ZhukCSP.Simplified.geometric_tree_projection
#print axioms ZhukCSP.Simplified.central_pin_extension

-- WeakeningMeasure
#print axioms ZhukCSP.Simplified.reductionMass
#print axioms ZhukCSP.Simplified.reductionMass_eq_card
#print axioms ZhukCSP.Simplified.weakening_mass_lt
#print axioms ZhukCSP.Simplified.proper_reduction_mass_lt
#print axioms ZhukCSP.Simplified.dropped_variable_mass_lt
#print axioms ZhukCSP.Simplified.two_part_induction

-- FullStarLinearity
#print axioms ZhukCSP.Simplified.sum_of_invariant_difference
#print axioms ZhukCSP.Simplified.full_star_linear_prime

-- FullLinearQuotients
#print axioms ZhukCSP.Simplified.FullStarLinear
#print axioms ZhukCSP.Simplified.full_linear_coordinate
#print axioms ZhukCSP.Simplified.full_linear_of_coordinate
#print axioms ZhukCSP.Simplified.full_linear_intersection
#print axioms ZhukCSP.Simplified.finite_full_linear_coordinates

-- LinearQuotientCoordinates
#print axioms ZhukCSP.Simplified.basedCoordinate
#print axioms ZhukCSP.Simplified.LinearQuotientChart
#print axioms ZhukCSP.Simplified.linearQuotientChart
#print axioms ZhukCSP.Simplified.LinearQuotientChart.Labels
#print axioms ZhukCSP.Simplified.LinearQuotientChart.read
#print axioms ZhukCSP.Simplified.LinearQuotientChart.read_kernel
#print axioms ZhukCSP.Simplified.LinearQuotientChart.read_heap
#print axioms ZhukCSP.Simplified.LinearQuotientChart.group
#print axioms ZhukCSP.Simplified.LinearQuotientChart.classOf
#print axioms ZhukCSP.Simplified.LinearQuotientChart.quotientEquiv

-- FullLinearParameterFibres
#print axioms ZhukCSP.Simplified.readClasses
#print axioms ZhukCSP.Simplified.includeClasses
#print axioms ZhukCSP.Simplified.readClasses_iff
#print axioms ZhukCSP.Simplified.class_fibre_parameters
#print axioms ZhukCSP.Simplified.quotient_empty_row_hyperplane
#print axioms ZhukCSP.Simplified.quotient_connected_hyperplane

-- DividingIntersections
#print axioms ZhukCSP.Simplified.no_local_step_of_free
#print axioms ZhukCSP.Simplified.local_chain_eq_of_free
#print axioms ZhukCSP.Simplified.intersection_local_history
#print axioms ZhukCSP.Simplified.dividing_meets_local_history
#print axioms ZhukCSP.Simplified.simultaneous_meets_local_history
#print axioms ZhukCSP.Simplified.full_linear_intersection_classes

-- SimpleFactorTraces
#print axioms ZhukCSP.Simplified.dividing_image_simple
#print axioms ZhukCSP.Simplified.strong_image_simple
#print axioms ZhukCSP.Simplified.root_dividing_classes

-- TranslatedParameterFibres
#print axioms ZhukCSP.Simplified.based_chart_value
#print axioms ZhukCSP.Simplified.affine_quotient_empty_row
#print axioms ZhukCSP.Simplified.sum_hom_affine_part
#print axioms ZhukCSP.Simplified.class_sum_idem
#print axioms ZhukCSP.Simplified.sum_hom_quotient_empty_row
#print axioms ZhukCSP.Simplified.classes_hom
#print axioms ZhukCSP.Simplified.sum_hom_quotient_connected

-- AdjacentDividingTypes
#print axioms ZhukCSP.Simplified.Factor.rigid_of_nonlinear
#print axioms ZhukCSP.Simplified.adjacent_factor_linearity
#print axioms ZhukCSP.Simplified.DividingType.transfer
#print axioms ZhukCSP.Simplified.Factor.step_matches
#print axioms ZhukCSP.Simplified.retag_dividing_step

-- AffineBridgeDifferences
#print axioms ZhukCSP.Simplified.HeapClosedBridgeRows
#print axioms ZhukCSP.Simplified.bridge_difference_origin
#print axioms ZhukCSP.Simplified.affine_bridge_difference_equiv
#print axioms ZhukCSP.Simplified.symmetric_bridge_difference_involutive
#print axioms ZhukCSP.Simplified.affine_bridge_square_difference

-- BinaryRectangularHull
#print axioms ZhukCSP.Simplified.RectHull
#print axioms ZhukCSP.Simplified.rectHull_of_row
#print axioms ZhukCSP.Simplified.rectHull_rectangular
#print axioms ZhukCSP.Simplified.rectHull_flip
#print axioms ZhukCSP.Simplified.rectHull_link
#print axioms ZhukCSP.Simplified.rectHull_iff_link
#print axioms ZhukCSP.Simplified.rectHull_compatible

-- BridgeBinaryTranslations
#print axioms ZhukCSP.Simplified.full_bridge_binary_translations

-- BridgeEdgeCancellation
#print axioms ZhukCSP.Simplified.bridge_slice_test
#print axioms ZhukCSP.Simplified.bridge_cancel_edge
#print axioms ZhukCSP.Simplified.bridge_exception
#print axioms ZhukCSP.Simplified.bridge_support_transitive

-- CentralPairDescent
#print axioms ZhukCSP.Simplified.central_three_pins
#print axioms ZhukCSP.Simplified.central_pair_in_strong_parent

-- ClassLiftRestrictions
#print axioms ZhukCSP.Simplified.LabelRow
#print axioms ZhukCSP.Simplified.labelRow_closed
#print axioms ZhukCSP.Simplified.ClassLift.local_pin
#print axioms ZhukCSP.Simplified.ClassAlternative
#print axioms ZhukCSP.Simplified.support
#print axioms ZhukCSP.Simplified.ClassLift.factor_pin

-- CommonClassLifts
#print axioms ZhukCSP.Simplified.ClassLift
#print axioms ZhukCSP.Simplified.ClassLift.mono
#print axioms ZhukCSP.Simplified.common_neighbor_of_pairs
#print axioms ZhukCSP.Simplified.ambient_class_lift

-- CrossingDividingPins
#print axioms ZhukCSP.Simplified.crossing_dividing_type

-- CrucialClassFamilies
#print axioms ZhukCSP.Simplified.classSpectrum
#print axioms ZhukCSP.Simplified.crucial_class_family

-- CrucialColumnTypes
#print axioms ZhukCSP.Simplified.star_below_larger
#print axioms ZhukCSP.Simplified.crucial_column_type

-- DisjointStrongPins
#print axioms ZhukCSP.Simplified.strong_pin_meets_step
#print axioms ZhukCSP.Simplified.local_pin_meets_factor
#print axioms ZhukCSP.Simplified.binary_pin_meets_center
#print axioms ZhukCSP.Simplified.PinAlternatives
#print axioms ZhukCSP.Simplified.disjoint_pin_types
#print axioms ZhukCSP.Simplified.factor_pin_stable
#print axioms ZhukCSP.Simplified.disjoint_factor_containment
#print axioms ZhukCSP.Simplified.disjoint_factor_agreement

-- DividingBridgeRigidity
#print axioms ZhukCSP.Simplified.RigidDiagonal
#print axioms ZhukCSP.Simplified.adjacent_le_rigid
#print axioms ZhukCSP.Simplified.Factor.quotientBridge
#print axioms ZhukCSP.Simplified.Factor.rigid_pull

-- DividingCongruenceJoins
#print axioms ZhukCSP.Simplified.congruenceComposite
#print axioms ZhukCSP.Simplified.composite_closed
#print axioms ZhukCSP.Simplified.composite_refl
#print axioms ZhukCSP.Simplified.joinCongruence
#print axioms ZhukCSP.Simplified.join_left
#print axioms ZhukCSP.Simplified.join_right
#print axioms ZhukCSP.Simplified.join_least
#print axioms ZhukCSP.Simplified.parent_kernel_bound
#print axioms ZhukCSP.Simplified.dividing_join_on_tags

-- DividingHistoryFibres
#print axioms ZhukCSP.Simplified.Subalg.saturatedBy
#print axioms ZhukCSP.Simplified.mem_saturatedBy
#print axioms ZhukCSP.Simplified.subset_saturatedBy
#print axioms ZhukCSP.Simplified.history_fibre_data
#print axioms ZhukCSP.Simplified.restore_two_history_fibres

-- DividingPinCorners
#print axioms ZhukCSP.Simplified.same_dividing_pin
#print axioms ZhukCSP.Simplified.dividing_pin_fourth_corner

-- DividingSaturations
#print axioms ZhukCSP.Simplified.SaturationAlternative
#print axioms ZhukCSP.Simplified.saturation_from_parent
#print axioms ZhukCSP.Simplified.TaggedHistory.prepared
#print axioms ZhukCSP.Simplified.prefix_class_lift
#print axioms ZhukCSP.Simplified.TaggedHistory.prepare
#print axioms ZhukCSP.Simplified.TaggedHistory.parent_lift
#print axioms ZhukCSP.Simplified.dividing_saturation

-- DividingTableConsistency
#print axioms ZhukCSP.Simplified.subdirect_dividing_projection
#print axioms ZhukCSP.Simplified.minimal_dividing_consistency

-- DividingTypeIsomorphisms
#print axioms ZhukCSP.Simplified.congruence_ext_rel
#print axioms ZhukCSP.Simplified.linear_of_isomorphism
#print axioms ZhukCSP.Simplified.Factor.iso_of_kernel
#print axioms ZhukCSP.Simplified.Factor.linear_iff_of_kernel
#print axioms ZhukCSP.Simplified.rigid_disjoint_factors

-- FiniteStrongBoxes
#print axioms ZhukCSP.Simplified.Subalg.familyMeet
#print axioms ZhukCSP.Simplified.strong_family_meet
#print axioms ZhukCSP.Simplified.subdirectBox
#print axioms ZhukCSP.Simplified.subdirect_box_segment
#print axioms ZhukCSP.Simplified.subdirect_box_projection

-- FirstDisjointSteps
#print axioms ZhukCSP.Simplified.TaggedHistory.first_disjoint
#print axioms ZhukCSP.Simplified.FactorPath.first_disjoint
#print axioms ZhukCSP.Simplified.crossing_multi_type

-- ForwardDividingSteps
#print axioms ZhukCSP.Simplified.linked_fibre_image
#print axioms ZhukCSP.Simplified.nonlinked_fibre_image

-- FreeLabelPowers
#print axioms ZhukCSP.Simplified.labelPower
#print axioms ZhukCSP.Simplified.free_label_power
#print axioms ZhukCSP.Simplified.free_box_onto
#print axioms ZhukCSP.Simplified.full_of_column

-- JointDividingLifts
#print axioms ZhukCSP.Simplified.Factor.parentLabel
#print axioms ZhukCSP.Simplified.Factor.parentLabel_compatible
#print axioms ZhukCSP.Simplified.Factor.parentLabel_support
#print axioms ZhukCSP.Simplified.JointLift
#print axioms ZhukCSP.Simplified.JointAlternative
#print axioms ZhukCSP.Simplified.joint_alternative_of_lift
#print axioms ZhukCSP.Simplified.joint_lift_next
#print axioms ZhukCSP.Simplified.joint_meeting_next

-- LinearAndPCBridgeTests
#print axioms ZhukCSP.Simplified.pc_rigid_diagonal
#print axioms ZhukCSP.Simplified.linear_star_bridge
#print axioms ZhukCSP.Simplified.linear_not_rigid

-- LinearStarSubalgebras
#print axioms ZhukCSP.Simplified.bridge_chart_absorption
#print axioms ZhukCSP.Simplified.linear_star_subalgebra_free

-- LocalStarGroupCharts
#print axioms ZhukCSP.Simplified.StarGroupData
#print axioms ZhukCSP.Simplified.nonrigid_star_group_data

-- MaximalSeparatingTags
#print axioms ZhukCSP.Simplified.parentTagKernel
#print axioms ZhukCSP.Simplified.pull_parent_star_tag
#print axioms ZhukCSP.Simplified.MaximalSeparator
#print axioms ZhukCSP.Simplified.maximal_separator_tag
#print axioms ZhukCSP.Simplified.maximal_separator_finite_meet

-- MixedStrongIntersection
#print axioms ZhukCSP.Simplified.mixed_strong_intersection
#print axioms ZhukCSP.Simplified.dividing_mixed_intersection
#print axioms ZhukCSP.Simplified.singleton_trace_kernel
#print axioms ZhukCSP.Simplified.simultaneous_mixed_intersection

-- MultiFactorImages
#print axioms ZhukCSP.Simplified.no_s_step_of_sfree
#print axioms ZhukCSP.Simplified.FibreTransport
#print axioms ZhukCSP.Simplified.dividing_fibre_transport
#print axioms ZhukCSP.Simplified.finite_fibre_transport
#print axioms ZhukCSP.Simplified.multi_image_of_transport
#print axioms ZhukCSP.Simplified.dividing_multi_image

-- MultiPinSeparators
#print axioms ZhukCSP.Simplified.multi_separator_local_tags
#print axioms ZhukCSP.Simplified.irreducible_multi_separator_type

-- MultiStrongBoxes
#print axioms ZhukCSP.Simplified.multi_of_weak_family
#print axioms ZhukCSP.Simplified.MultiStep.strong_root
#print axioms ZhukCSP.Simplified.multi_step_on_meet
#print axioms ZhukCSP.Simplified.multi_family
#print axioms ZhukCSP.Simplified.subdirect_multi_box

-- NormalizedBridgeGroups
#print axioms ZhukCSP.Simplified.BridgeGroupChart
#print axioms ZhukCSP.Simplified.normalized_bridge_group

-- NormalizedStarBlocks
#print axioms ZhukCSP.Simplified.star_reverse
#print axioms ZhukCSP.Simplified.congruenceBlock
#print axioms ZhukCSP.Simplified.star_le_optimal
#print axioms ZhukCSP.Simplified.restrict_diagonal_bridge
#print axioms ZhukCSP.Simplified.nonrigid_star_congruence

-- RectangularDividingPins
#print axioms ZhukCSP.Simplified.rectangular_pin_saturation
#print axioms ZhukCSP.Simplified.rectangular_dividing_pins

-- RectangularMultiRestrictions
#print axioms ZhukCSP.Simplified.rectangular_factor_path
#print axioms ZhukCSP.Simplified.rectangular_multi_box
#print axioms ZhukCSP.Simplified.crucial_rectangular_cut

-- RectangularStrongParents
#print axioms ZhukCSP.Simplified.rectangular_pin_parent
#print axioms ZhukCSP.Simplified.FactorPath
#print axioms ZhukCSP.Simplified.FactorPath.strong
#print axioms ZhukCSP.Simplified.multi_factor_path

-- RelativeCentralTreePins
#print axioms ZhukCSP.Simplified.relative_central_tree_pair
#print axioms ZhukCSP.Simplified.relative_central_loop

-- RelativeCrucialPCGraphs
#print axioms ZhukCSP.Simplified.relative_crucial_pc_graph
#print axioms ZhukCSP.Simplified.graph_shared_tail
#print axioms ZhukCSP.Simplified.graph_two_essential_columns

-- RelativeCrucialRectangles
#print axioms ZhukCSP.Simplified.corner_meets_relative_multi
#print axioms ZhukCSP.Simplified.crucial_row_all_cuts

-- RelativeFourObstructions
#print axioms ZhukCSP.Simplified.relative_four_obstructions

-- RelativeLocalExtensions
#print axioms ZhukCSP.Simplified.relative_local_pin_extension

-- RelativeObstructionBridges
#print axioms ZhukCSP.Simplified.CoordinateBridge
#print axioms ZhukCSP.Simplified.obstruction_coordinate_pair
#print axioms ZhukCSP.Simplified.obstruction_central_card
#print axioms ZhukCSP.Simplified.relative_obstruction_types

-- RelativePCFactorPairs
#print axioms ZhukCSP.Simplified.relative_pc_factor_pair

-- RelativePCObstructions
#print axioms ZhukCSP.Simplified.rigid_obstruction_kernels
#print axioms ZhukCSP.Simplified.common_kernel_obstruction_card
#print axioms ZhukCSP.Simplified.rigid_obstruction_graph

-- RelativePCPinFamilies
#print axioms ZhukCSP.Simplified.pc_pair_inside_parent
#print axioms ZhukCSP.Simplified.pc_family_inside_parent

-- RelativePCReductions
#print axioms ZhukCSP.Simplified.relative_pc_pin_extension

-- RelativePCTreePins
#print axioms ZhukCSP.Simplified.relative_pc_tree_pins

-- RelativePinObstructions
#print axioms ZhukCSP.Simplified.strict_pin_trace
#print axioms ZhukCSP.Simplified.pair_of_obstructed_pins
#print axioms ZhukCSP.Simplified.obstructed_pin_pair

-- RelativeRowBoxes
#print axioms ZhukCSP.Simplified.rowAlgebra
#print axioms ZhukCSP.Simplified.row_side_box
#print axioms ZhukCSP.Simplified.splice_relation_subdirect

-- RelativeStrongTraces
#print axioms ZhukCSP.Simplified.Subalg.meet
#print axioms ZhukCSP.Simplified.local_step_on_meet
#print axioms ZhukCSP.Simplified.factor_step_on_meet

-- ReplacementDividingFactors
#print axioms ZhukCSP.Simplified.free_of_parent_refinement
#print axioms ZhukCSP.Simplified.replacement_divisor

-- ReversedDifferenceBridge
#print axioms ZhukCSP.Simplified.ReversedDifference.K
#print axioms ZhukCSP.Simplified.ReversedDifference.w
#print axioms ZhukCSP.Simplified.ReversedDifference.theta
#print axioms ZhukCSP.Simplified.ReversedDifference.special
#print axioms ZhukCSP.Simplified.ReversedDifference.full_star
#print axioms ZhukCSP.Simplified.ReversedDifference.irreducible
#print axioms ZhukCSP.Simplified.ReversedDifference.bridge
#print axioms ZhukCSP.Simplified.ReversedDifference.symmetric
#print axioms ZhukCSP.Simplified.ReversedDifference.full_projections
#print axioms ZhukCSP.Simplified.ReversedDifference.no_difference_chart
#print axioms ZhukCSP.Simplified.ReversedDifference.square_is_difference

-- RigidDividingFactors
#print axioms ZhukCSP.Simplified.rigid_adjacent_agree
#print axioms ZhukCSP.Simplified.dividing_tag_star
#print axioms ZhukCSP.Simplified.rigid_pin_forward
#print axioms ZhukCSP.Simplified.polynomial_factor_forward

-- RowColumnKernels
#print axioms ZhukCSP.Simplified.rowSection
#print axioms ZhukCSP.Simplified.rowSection_compatible
#print axioms ZhukCSP.Simplified.rowSection_onto
#print axioms ZhukCSP.Simplified.rowSection_rectangular
#print axioms ZhukCSP.Simplified.rowColumnKernel
#print axioms ZhukCSP.Simplified.column_kernel_update
#print axioms ZhukCSP.Simplified.same_tail_column_kernel

-- RowPairWeakenings
#print axioms ZhukCSP.Simplified.rowPairWeakening
#print axioms ZhukCSP.Simplified.row_pair_weakening_closed
#print axioms ZhukCSP.Simplified.row_pair_weakening_strict
#print axioms ZhukCSP.Simplified.crucial_column_star_pair

-- SameCarrierObstructions
#print axioms ZhukCSP.Simplified.same_carrier_four_obstructions

-- SaturatedPinTraces
#print axioms ZhukCSP.Simplified.local_factor_inside
#print axioms ZhukCSP.Simplified.restore_fixed_pin_history

-- SinglePinSeparators
#print axioms ZhukCSP.Simplified.local_s_meets_parent
#print axioms ZhukCSP.Simplified.separated_single_pin_image
#print axioms ZhukCSP.Simplified.tag_of_irreducible_separator
#print axioms ZhukCSP.Simplified.irreducible_maximal_separator

-- SpanCongruenceBridges
#print axioms ZhukCSP.Simplified.span_kernel_bridge
#print axioms ZhukCSP.Simplified.common_witness_square

-- StarBlockPinLifting
#print axioms ZhukCSP.Simplified.local_pin_star_image
#print axioms ZhukCSP.Simplified.finite_local_star_lifting

-- StarDifferencePowers
#print axioms ZhukCSP.Simplified.StarGroupData.multiple
#print axioms ZhukCSP.Simplified.StarGroupData.multiple_closed
#print axioms ZhukCSP.Simplified.StarGroupData.multiple_chart
#print axioms ZhukCSP.Simplified.StarGroupData.multiple_refl
#print axioms ZhukCSP.Simplified.StarGroupData.uniform_multiple

-- StarTagSaturations
#print axioms ZhukCSP.Simplified.ParentStarTag
#print axioms ZhukCSP.Simplified.StarTagAgreement
#print axioms ZhukCSP.Simplified.step_parent_star_tag
#print axioms ZhukCSP.Simplified.single_multi_step
#print axioms ZhukCSP.Simplified.saturated_multi_comparison

-- StrongCommonNeighbors
#print axioms ZhukCSP.Simplified.strong_common_neighbor
#print axioms ZhukCSP.Simplified.LabelPairs
#print axioms ZhukCSP.Simplified.common_neighbor_of_label_pairs
#print axioms ZhukCSP.Simplified.halve_strong_overlap

-- StrongForwardImages
#print axioms ZhukCSP.Simplified.forward_dividing
#print axioms ZhukCSP.Simplified.forward_strong_segment
#print axioms ZhukCSP.Simplified.quotient_strong_segment
#print axioms ZhukCSP.Simplified.full_image_subalg
#print axioms ZhukCSP.Simplified.forward_strong_root
#print axioms ZhukCSP.Simplified.quotient_strong_iff

-- StrongMeetTheorem
#print axioms ZhukCSP.Simplified.strong_meet_step
#print axioms ZhukCSP.Simplified.strong_meet_segment
#print axioms ZhukCSP.Simplified.strong_meet_left
#print axioms ZhukCSP.Simplified.strong_meet_root
#print axioms ZhukCSP.Simplified.strong_of_included

-- StrongParentDivisors
#print axioms ZhukCSP.Simplified.strong_dividing_above
#print axioms ZhukCSP.Simplified.strong_typed_divisor
#print axioms ZhukCSP.Simplified.next_at_strong_parent

-- StrongParentLinks
#print axioms ZhukCSP.Simplified.uniform_label_overlap
#print axioms ZhukCSP.Simplified.strong_link_neighbor
#print axioms ZhukCSP.Simplified.strong_parent_links
#print axioms ZhukCSP.Simplified.strong_reflexive_label_pairs

-- StrongParentSeparation
#print axioms ZhukCSP.Simplified.multi_separated_by_star_tags
#print axioms ZhukCSP.Simplified.distinguishing_parent_tag

-- StrongTreeClosure
#print axioms ZhukCSP.Simplified.enforce_strong_fibre
#print axioms ZhukCSP.Simplified.maximal_strong_tree_reduction

-- SubdirectStrongSupports
#print axioms ZhukCSP.Simplified.relationCarrier
#print axioms ZhukCSP.Simplified.neighbors
#print axioms ZhukCSP.Simplified.subdirect_strong_supports
#print axioms ZhukCSP.Simplified.quotientIncidence
#print axioms ZhukCSP.Simplified.quotientIncidence_compatible
#print axioms ZhukCSP.Simplified.quotientIncidence_support

-- SupportedStrongSteps
#print axioms ZhukCSP.Simplified.MeetsBoth
#print axioms ZhukCSP.Simplified.ClassLift.local_step
#print axioms ZhukCSP.Simplified.anchored_projection

-- TaggedStrongHistories
#print axioms ZhukCSP.Simplified.TaggedHistory
#print axioms ZhukCSP.Simplified.TaggedHistory.length
#print axioms ZhukCSP.Simplified.TaggedHistory.kernel
#print axioms ZhukCSP.Simplified.TaggedHistory.strong
#print axioms ZhukCSP.Simplified.Strong.tagged
#print axioms ZhukCSP.Simplified.TaggedHistory.fixed
#print axioms ZhukCSP.Simplified.Factor.label
#print axioms ZhukCSP.Simplified.Factor.label_compatible
#print axioms ZhukCSP.Simplified.saturation
#print axioms ZhukCSP.Simplified.Factor.support_label
#print axioms ZhukCSP.Simplified.ParentLift

-- Theorem41ClassWeakenings
#print axioms ZhukCSP.Simplified.table_class_weakenings

-- TypedFactorImages
#print axioms ZhukCSP.Simplified.typed_dividing_image
#print axioms ZhukCSP.Simplified.typed_forward_step
#print axioms ZhukCSP.Simplified.typed_fibre_transport
#print axioms ZhukCSP.Simplified.typed_multi_image

-- TypedQuotientRestrictions
#print axioms ZhukCSP.Simplified.quotient_step_alternatives
#print axioms ZhukCSP.Simplified.quotient_multi_restriction
#print axioms ZhukCSP.Simplified.dividing_preimage_iff

-- UniformStarPrime
#print axioms ZhukCSP.Simplified.StarGroupData.prime_annihilator
#print axioms ZhukCSP.Simplified.elementary_group_chart
#print axioms ZhukCSP.Simplified.StarGroupData.linear
#print axioms ZhukCSP.Simplified.linear_iff_nonrigid

-- UniversalColumnAbsorption
#print axioms ZhukCSP.Simplified.fullColumns
#print axioms ZhukCSP.Simplified.fullColumns_central
#print axioms ZhukCSP.Simplified.fullColumns_binary
#print axioms ZhukCSP.Simplified.linked_fullColumns

-- Structural lemmas and safe restrictions in the simplified proof

-- AffineBinaryTerms
#print axioms ZhukCSP.Simplified.binaryRecovery
#print axioms ZhukCSP.Simplified.hom_binaryRecovery
#print axioms ZhukCSP.Simplified.sum_binaryRecovery
#print axioms ZhukCSP.Simplified.binaryFree_of_recovery
#print axioms ZhukCSP.Simplified.linear_block_recovery

-- AttachedPCBranches
#print axioms ZhukCSP.Simplified.CrucialAttachment.connected_pc_impossible
#print axioms ZhukCSP.Simplified.CrucialAttachment.covered_pc_impossible

-- AttachedPCWitnesses
#print axioms ZhukCSP.Simplified.CrucialAttachment
#print axioms ZhukCSP.Simplified.CrucialAttachment.cover
#print axioms ZhukCSP.Simplified.CrucialAttachment.spectrum_inclusion
#print axioms ZhukCSP.Simplified.CrucialAttachment.misses_class
#print axioms ZhukCSP.Simplified.CrucialAttachment.weakened_at_class
#print axioms ZhukCSP.Simplified.CrucialAttachment.root_incidence

-- CanonicalCrucialIncidences
#print axioms ZhukCSP.Simplified.split_rectangle_of_cut
#print axioms ZhukCSP.Simplified.canonical_crucial_incidences
#print axioms ZhukCSP.ExpandedCover.Origin.copy_rectangle

-- ClassSynchronizedCover
#print axioms ZhukCSP.Simplified.Synchronized.Var
#print axioms ZhukCSP.Simplified.Synchronized.port
#print axioms ZhukCSP.Simplified.Synchronized.parent
#print axioms ZhukCSP.Simplified.Synchronized.Tags
#print axioms ZhukCSP.Simplified.Synchronized.Row
#print axioms ZhukCSP.Simplified.Synchronized.domains
#print axioms ZhukCSP.Simplified.Synchronized.mem_domains
#print axioms ZhukCSP.Simplified.Synchronized.table
#print axioms ZhukCSP.Simplified.Synchronized.tag_mem
#print axioms ZhukCSP.Simplified.Synchronized.tag_satisfied
#print axioms ZhukCSP.Simplified.Synchronized.map
#print axioms ZhukCSP.Simplified.Synchronized.cover

-- ClassSynchronizedSolutions
#print axioms ZhukCSP.Simplified.Synchronized.feasibleClass
#print axioms ZhukCSP.Simplified.Synchronized.solution_iff
#print axioms ZhukCSP.Simplified.Synchronized.weakened_component

-- CommonClassOrigins
#print axioms ZhukCSP.Simplified.retained_common_class_row

-- Corollary40
#print axioms ZhukCSP.Simplified.zhuk_40

-- CoverRootCopies
#print axioms ZhukCSP.CoverRow.relocate
#print axioms ZhukCSP.Table.cover_on_root_copy

-- CoverRowEnlargement
#print axioms ZhukCSP.Simplified.CompatibleCover.weakenedTables
#print axioms ZhukCSP.Simplified.CompatibleCover.weakened_here
#print axioms ZhukCSP.Simplified.CompatibleCover.weakened_else
#print axioms ZhukCSP.Simplified.CompatibleCover.weakeningMap
#print axioms ZhukCSP.Simplified.CompatibleCover.enlargeRow
#print axioms ZhukCSP.Simplified.CompatibleCover.enlarged_solution
#print axioms ZhukCSP.Simplified.CompatibleCover.spectrum_enlarge

-- CoveredLocalPins
#print axioms ZhukCSP.Simplified.incidence_of_missing_solution
#print axioms ZhukCSP.Simplified.cover_forbids_parent_solution
#print axioms ZhukCSP.Simplified.covered_absorbing_pin_contradiction

-- CoveredPCClassBoxes
#print axioms ZhukCSP.Simplified.CompatibleCover.follow
#print axioms ZhukCSP.Simplified.full_box_domains
#print axioms ZhukCSP.Simplified.cover_pc_class_box
#print axioms ZhukCSP.Simplified.parallel_pc_fibre

-- CoveredParameterHyperplane
#print axioms ZhukCSP.Simplified.covered_parameter_hyperplane

-- CrucialColumnStars
#print axioms ZhukCSP.Simplified.crucial_column_original_parent

-- CrucialCoverAlternative
#print axioms ZhukCSP.Simplified.CrucialCoverAlternative
#print axioms ZhukCSP.Simplified.CompatibleCover.onRows
#print axioms ZhukCSP.Simplified.exists_crucial_incidence

-- CrucialMarkedCover
#print axioms ZhukCSP.Simplified.crucialize_marked_cover

-- CrucialOverlapConnectivity
#print axioms ZhukCSP.Simplified.crucial_unfragmented
#print axioms ZhukCSP.Simplified.crucial_nonempty_scope
#print axioms ZhukCSP.Simplified.overlap_connects
#print axioms ZhukCSP.Simplified.connects_of_reversed
#print axioms ZhukCSP.Simplified.adjacency_of_anchor_paths

-- CrucialStructuralBase
#print axioms ZhukCSP.Simplified.free_of_no_local_step
#print axioms ZhukCSP.Simplified.nontrivial_crucial_coordinate

-- CrucialStructureRank
#print axioms ZhukCSP.Simplified.CrucialStructureBelow
#print axioms ZhukCSP.Simplified.strict_box_mass
#print axioms ZhukCSP.Simplified.cover_one_on_same_variables

-- DividingAnchorAlternative
#print axioms ZhukCSP.Simplified.alternative_of_dividing_routes

-- DividingRowDescent
#print axioms ZhukCSP.Simplified.strict_minimal_dividing_class
#print axioms ZhukCSP.Simplified.ranked_dividing_rectangles

-- EmptyClassAlternative
#print axioms ZhukCSP.Simplified.alternative_of_no_linear_class

-- EssentialCrucialRows
#print axioms ZhukCSP.Table.essential_view_onto
#print axioms ZhukCSP.Table.essential_closed
#print axioms ZhukCSP.Table.essential_preserves_cover
#print axioms ZhukCSP.Simplified.essential_network_cover
#print axioms ZhukCSP.Simplified.crucial_essential_rows

-- EssentialScopes
#print axioms ZhukCSP.Table.essentialColumn
#print axioms ZhukCSP.Table.agree_essential
#print axioms ZhukCSP.Table.essentialEnumeration
#print axioms ZhukCSP.Table.essentialTable
#print axioms ZhukCSP.Table.essentialView
#print axioms ZhukCSP.Table.essential_rows
#print axioms ZhukCSP.Table.essential_scope_injective
#print axioms ZhukCSP.Table.essential_columns

-- FirstLostCoordinate
#print axioms ZhukCSP.Simplified.Strong.first_pin
#print axioms ZhukCSP.Simplified.first_lost_coordinate

-- ForestBridgePaths
#print axioms ZhukCSP.Simplified.CompatibleCover.extend_prescribed_tree
#print axioms ZhukCSP.Simplified.CompatibleCover.forest_diagonal_tracks_path

-- JoinedPinLoss
#print axioms ZhukCSP.Simplified.OccurrenceSplit.compare_joined_pins

-- LinearMaximalSeparators
#print axioms ZhukCSP.Simplified.linear_tag_recovery
#print axioms ZhukCSP.Simplified.linear_separator_binaryFree
#print axioms ZhukCSP.Simplified.linear_maximal_separator_tag
#print axioms ZhukCSP.Simplified.linear_maximal_separator_meet

-- LiteralSupportTrees
#print axioms ZhukCSP.Simplified.literal_support_tree

-- LocalCrucialSafety
#print axioms ZhukCSP.Simplified.local_crucial_alternative_impossible

-- LocalStructureDescent
#print axioms ZhukCSP.Simplified.lift_absorbing_alternative
#print axioms ZhukCSP.Simplified.ranked_local_structure

-- LocalWeakeningDescent
#print axioms ZhukCSP.Simplified.local_descent_crucial

-- MarkedComponentReindex
#print axioms ZhukCSP.Simplified.push_row_walk
#print axioms ZhukCSP.Simplified.reindex_marked_component

-- MarkedCrucialRows
#print axioms ZhukCSP.Simplified.ScopedSelection.literal
#print axioms ZhukCSP.Simplified.ScopedSelection.literal_closed
#print axioms ZhukCSP.Simplified.ScopedSelection.literalCover
#print axioms ZhukCSP.Simplified.ScopedSelection.literal_semantics
#print axioms ZhukCSP.Simplified.ScopedSelection.literal_crucial
#print axioms ZhukCSP.Simplified.ScopedSelection.retains_marked

-- MaximalPCStarLift
#print axioms ZhukCSP.Simplified.CompatibleCover.copyValue
#print axioms ZhukCSP.Simplified.CompatibleCover.copyValue_hom
#print axioms ZhukCSP.Simplified.CompatibleCover.lift_at_maximal_spectrum

-- MaximalPCStructuralAlternative
#print axioms ZhukCSP.Simplified.UniformFreeParentStep
#print axioms ZhukCSP.Simplified.pc_attachment_alternative

-- MinimalDividingOccurrences
#print axioms ZhukCSP.Simplified.minimal_dividing_occurrences

-- MinimalParameterClasses
#print axioms ZhukCSP.Simplified.minimal_class_through
#print axioms ZhukCSP.Simplified.full_linear_divides_iff
#print axioms ZhukCSP.Simplified.LinearQuotientChart.minimal_class

-- MinimalSeparatorPins
#print axioms ZhukCSP.Simplified.minimal_missing_pins
#print axioms ZhukCSP.Simplified.minimal_separating_family_linear

-- NoSurvivingClass
#print axioms ZhukCSP.Simplified.commonClassBox
#print axioms ZhukCSP.Simplified.no_surviving_class_tree

-- NonlinearRowTypes
#print axioms ZhukCSP.Simplified.linear_row_excludes_nonlinear_pins

-- NullaryCrucialStructure
#print axioms ZhukCSP.Simplified.nullary_crucial_structure

-- OccurrenceSplitAlgebra
#print axioms ZhukCSP.Simplified.OccurrenceSplit
#print axioms ZhukCSP.Simplified.OccurrenceSplit.coord_onto
#print axioms ZhukCSP.Simplified.OccurrenceSplit.spare_onto
#print axioms ZhukCSP.Simplified.OccurrenceSplit.inside
#print axioms ZhukCSP.Simplified.OccurrenceSplit.aligned
#print axioms ZhukCSP.Simplified.OccurrenceSplit.joined
#print axioms ZhukCSP.Simplified.OccurrenceSplit.left
#print axioms ZhukCSP.Simplified.OccurrenceSplit.right
#print axioms ZhukCSP.Simplified.OccurrenceSplit.left_onto
#print axioms ZhukCSP.Simplified.OccurrenceSplit.copy
#print axioms ZhukCSP.Simplified.OccurrenceSplit.right_onto

-- OriginalParentStar
#print axioms ZhukCSP.Simplified.original_parent_separator_tag
#print axioms ZhukCSP.Simplified.maximal_separator_parent_meet
#print axioms ZhukCSP.Simplified.irreducible_separator_original_parent

-- PCClassTreeReduction
#print axioms ZhukCSP.Simplified.pc_class_tree_reduction

-- ParameterClassConsistency
#print axioms ZhukCSP.Simplified.sfree_full
#print axioms ZhukCSP.Simplified.parameter_class_consistency

-- ParameterImageReduction
#print axioms ZhukCSP.Simplified.sum_hom_additive_translation
#print axioms ZhukCSP.Simplified.classify_on_parameter_image

-- PrunedClassSpectra
#print axioms ZhukCSP.Simplified.Synchronized.anchorBox
#print axioms ZhukCSP.Simplified.Synchronized.mem_anchorBox
#print axioms ZhukCSP.Simplified.Synchronized.attached_class_iff
#print axioms ZhukCSP.Simplified.Synchronized.synchronized_pruned_solution

-- RankedLocalSafety
#print axioms ZhukCSP.Simplified.select_essential_crucial
#print axioms ZhukCSP.Simplified.ranked_local_safety

-- RankedRowRectangles
#print axioms ZhukCSP.Simplified.rectangle_of_essential
#print axioms ZhukCSP.Simplified.ranked_retained_rectangle

-- RelativeDividingCopies
#print axioms ZhukCSP.Simplified.CompatibleCover.valueAt
#print axioms ZhukCSP.Simplified.CompatibleCover.valueAt_val
#print axioms ZhukCSP.Simplified.CompatibleCover.valueAt_hom
#print axioms ZhukCSP.Simplified.CompatibleCover.relative_class_incidence

-- RelativeLocalPinBoxes
#print axioms ZhukCSP.Simplified.relative_local_pin_box
#print axioms ZhukCSP.Simplified.ranked_local_pin

-- RenamedBridgeRoutes
#print axioms ZhukCSP.Bridge.rename_equiv

-- RetainedCoverTails
#print axioms ZhukCSP.ExpandedCover.Origin.columnEquiv
#print axioms ZhukCSP.ExpandedCover.Origin.columnHom
#print axioms ZhukCSP.ExpandedCover.Origin.tailProjection
#print axioms ZhukCSP.ExpandedCover.Origin.tailProjection_onto
#print axioms ZhukCSP.ExpandedCover.Origin.split_iff

-- RetainedDividingRoutes
#print axioms ZhukCSP.Simplified.hom_of_inverse_equiv
#print axioms ZhukCSP.Simplified.retained_incidence_type
#print axioms ZhukCSP.Simplified.retained_cover_route

-- RetainedPrimeIncidence
#print axioms ZhukCSP.ExpandedCover.Origin.retained_rectangle
#print axioms ZhukCSP.ExpandedCover.Origin.retained_shared
#print axioms ZhukCSP.ExpandedCover.Origin.retained_prime

-- RootIncidenceTransport
#print axioms ZhukCSP.Simplified.fill_root_value
#print axioms ZhukCSP.Simplified.fill_tail_value
#print axioms ZhukCSP.Simplified.root_incidence_transport

-- ScopedCrucialSelection
#print axioms ZhukCSP.Simplified.ScopedSelection
#print axioms ZhukCSP.Simplified.ScopedSelection.table
#print axioms ZhukCSP.Simplified.ScopedSelection.cover
#print axioms ZhukCSP.Simplified.ScopedSelection.compatible
#print axioms ZhukCSP.Simplified.ScopedSelection.retains
#print axioms ZhukCSP.Simplified.select_scoped_crucial

-- SeparatingSubboxes
#print axioms ZhukCSP.Simplified.specify_dividing_pin
#print axioms ZhukCSP.Simplified.maximal_separator_subbox

-- SeparatorJoins
#print axioms ZhukCSP.Simplified.rectHull_composite_iff
#print axioms ZhukCSP.Simplified.maximal_separator_contains
#print axioms ZhukCSP.Simplified.parent_tags_refine_separator

-- SimultaneousClassTrees
#print axioms ZhukCSP.Simplified.uniform_class_tree
#print axioms ZhukCSP.Simplified.class_cover_sequence

-- SingleTreeCover
#print axioms ZhukCSP.Simplified.occurrenceDomains
#print axioms ZhukCSP.Simplified.mem_occurrenceDomains
#print axioms ZhukCSP.Simplified.occurrenceAtoms
#print axioms ZhukCSP.Simplified.singleTreeCover
#print axioms ZhukCSP.Simplified.single_tree_solution

-- SplitAnchorTypes
#print axioms ZhukCSP.Simplified.fixed_anchor_local_lift
#print axioms ZhukCSP.Simplified.fixed_anchor_factor_bridge

-- SplitLossAnchor
#print axioms ZhukCSP.Simplified.OccurrenceSplit.alignedPin
#print axioms ZhukCSP.Simplified.OccurrenceSplit.aligned_update
#print axioms ZhukCSP.Simplified.OccurrenceSplit.compare_loss

-- SplitOccurrenceTheorem
#print axioms ZhukCSP.Simplified.OccurrenceSplit.pin_incidence

-- SplitPinComparison
#print axioms ZhukCSP.Simplified.split_pin_comparison

-- StrongAnchorClasses
#print axioms ZhukCSP.Simplified.strong_singleton_below
#print axioms ZhukCSP.Simplified.strong_common_anchor

-- StructuralCoverInduction
#print axioms ZhukCSP.Simplified.FreeParentCoverStep
#print axioms ZhukCSP.Simplified.structure_below_of_free_parent

-- SurvivingClassAlternative
#print axioms ZhukCSP.Simplified.structure_or_surviving_class

-- SurvivingDividingClass
#print axioms ZhukCSP.Simplified.anchorCode
#print axioms ZhukCSP.Simplified.anchorCode_eq
#print axioms ZhukCSP.Simplified.survivingClass
#print axioms ZhukCSP.Simplified.pc_class_survives

-- TableOccurrenceSplit
#print axioms ZhukCSP.Simplified.splitStarRows
#print axioms ZhukCSP.Simplified.splitStarRows_closed
#print axioms ZhukCSP.Simplified.tableOccurrenceSplit
#print axioms ZhukCSP.Simplified.splitStarRows_of_weakening

-- Theorem39
#print axioms ZhukCSP.Simplified.one_of_solution_subdirect
#print axioms ZhukCSP.Simplified.table_pin_incidence
#print axioms ZhukCSP.Simplified.zhuk_39

-- Theorem41FromFreeParent
#print axioms ZhukCSP.Simplified.theorem41_from_free_parent

-- Theorem42From41
#print axioms ZhukCSP.Simplified.theorem42_from_free_parent

-- Theorem43From41
#print axioms ZhukCSP.Simplified.local_root_pin_of_free_parent
#print axioms ZhukCSP.Simplified.theorem43_from_free_parent

-- Theorem44From41
#print axioms ZhukCSP.Simplified.theorem44_from_crucial_alternative

-- Theorem44FromFreeParent
#print axioms ZhukCSP.Simplified.theorem44_from_free_parent

-- TreeAttachmentLifting
#print axioms ZhukCSP.Simplified.CompatibleCover.forest_extension
#print axioms ZhukCSP.Simplified.CompatibleCover.forest_solution
#print axioms ZhukCSP.Simplified.CompatibleCover.forest_weakened_solution
#print axioms ZhukCSP.Simplified.CompatibleCover.forest_subdirect

-- TreeAugmentedCover
#print axioms ZhukCSP.Simplified.CompatibleCover.ForestVar
#print axioms ZhukCSP.Simplified.CompatibleCover.forestParent
#print axioms ZhukCSP.Simplified.CompatibleCover.forestRoot
#print axioms ZhukCSP.Simplified.CompatibleCover.forestRoot_name
#print axioms ZhukCSP.Simplified.CompatibleCover.forestAtoms
#print axioms ZhukCSP.Simplified.CompatibleCover.forestAtoms_spec
#print axioms ZhukCSP.Simplified.CompatibleCover.ForestRow
#print axioms ZhukCSP.Simplified.CompatibleCover.forestTable
#print axioms ZhukCSP.Simplified.CompatibleCover.forestDomains
#print axioms ZhukCSP.Simplified.CompatibleCover.mem_forestDomains
#print axioms ZhukCSP.Simplified.CompatibleCover.forestRoot_domain
#print axioms ZhukCSP.Simplified.CompatibleCover.forestMap
#print axioms ZhukCSP.Simplified.CompatibleCover.forestRoot_op
#print axioms ZhukCSP.Simplified.CompatibleCover.attachTrees

-- TreeCoverAtoms
#print axioms ZhukCSP.Simplified.TreeAtom
#print axioms ZhukCSP.Simplified.TreeAtom.Holds
#print axioms ZhukCSP.Simplified.TreeAtom.table
#print axioms ZhukCSP.Simplified.TreeAtom.satisfied
#print axioms ZhukCSP.Simplified.TreeAtom.evidence
#print axioms ZhukCSP.Simplified.TreeAtom.expanded
#print axioms ZhukCSP.Simplified.TreeAtom.op_values_congr
#print axioms ZhukCSP.Simplified.TreeAtom.closed

-- UniformCoverScopes
#print axioms ZhukCSP.Table.nameEnumeration
#print axioms ZhukCSP.Table.nameIndex
#print axioms ZhukCSP.Table.namePort
#print axioms ZhukCSP.Table.name_at
#print axioms ZhukCSP.Table.index_name
#print axioms ZhukCSP.Table.uniqueTable
#print axioms ZhukCSP.Table.unique_injective
#print axioms ZhukCSP.Table.unique_mem
#print axioms ZhukCSP.Table.unique_solution
#print axioms ZhukCSP.Table.unique_closed
#print axioms ZhukCSP.Simplified.CompatibleCover.uniqueScopes
#print axioms ZhukCSP.Simplified.CompatibleCover.unique_spectrum

-- WeakenedCoverOrigins
#print axioms ZhukCSP.ExpandedCover.renamed_compatible
#print axioms ZhukCSP.ExpandedCover.retained_of_weakened_subdirect

-- BooleanCenterComparison
#print axioms ZhukCSP.Simplified.CenterComparison.w
#print axioms ZhukCSP.Simplified.CenterComparison.special
#print axioms ZhukCSP.Simplified.CenterComparison.polynomially_complete
#print axioms ZhukCSP.Simplified.CenterComparison.preserves_unequal
#print axioms ZhukCSP.Simplified.CenterComparison.singleton_of_miss
#print axioms ZhukCSP.Simplified.CenterComparison.binary_free
#print axioms ZhukCSP.Simplified.CenterComparison.relational_free
#print axioms ZhukCSP.Simplified.CenterComparison.singleton_geometric
#print axioms ZhukCSP.Simplified.CenterComparison.different_center_tests

-- ClassForestWitnesses
#print axioms ZhukCSP.Simplified.DividingClassProblem.in_top
#print axioms ZhukCSP.Simplified.DividingClassProblem.forest_core_weak
#print axioms ZhukCSP.Simplified.DividingClassProblem.pin_unused_roots

-- ClassMemberIncidences
#print axioms ZhukCSP.Simplified.ScopedSelection.coreOrigin
#print axioms ZhukCSP.Simplified.ScopedSelection.core_pull
#print axioms ZhukCSP.Simplified.ScopedSelection.coreIncidence
#print axioms ZhukCSP.Simplified.ScopedSelection.parent_route
#print axioms ZhukCSP.Simplified.retained_at_failed_row

-- ClassWeakeningNetworks
#print axioms ZhukCSP.Simplified.ScopedSelection.core
#print axioms ZhukCSP.Simplified.ScopedSelection.coreCover
#print axioms ZhukCSP.Simplified.ScopedSelection.core_solution
#print axioms ZhukCSP.Simplified.ranked_class_member

-- CoherentListWeakenings
#print axioms ZhukCSP.Table.RawStrict
#print axioms ZhukCSP.Table.hitsRaw
#print axioms ZhukCSP.Table.coreTable
#print axioms ZhukCSP.Table.core_assignment
#print axioms ZhukCSP.Table.raw_to_unique
#print axioms ZhukCSP.Table.raw_to_core

-- CoordinateBridgeLabel
#print axioms ZhukCSP.Simplified.coordinate_bridge_label
#print axioms ZhukCSP.Simplified.coordinate_parent_step

-- DividingClassForest
#print axioms ZhukCSP.Simplified.DividingClassProblem.top
#print axioms ZhukCSP.Simplified.DividingClassProblem.trees
#print axioms ZhukCSP.Simplified.DividingClassProblem.tree_test
#print axioms ZhukCSP.Simplified.DividingClassProblem.member
#print axioms ZhukCSP.Simplified.DividingClassProblem.forest
#print axioms ZhukCSP.Simplified.DividingClassProblem.forest_normal
#print axioms ZhukCSP.Simplified.DividingClassProblem.rootCopy
#print axioms ZhukCSP.Simplified.DividingClassProblem.forest_sd
#print axioms ZhukCSP.Simplified.DividingClassProblem.branch_path
#print axioms ZhukCSP.Simplified.DividingClassProblem.forest_to_bottom

-- DummyLinkedProjection
#print axioms ZhukCSP.Simplified.DummyProjection.V
#print axioms ZhukCSP.Simplified.DummyProjection.A
#print axioms ZhukCSP.Simplified.DummyProjection.dom
#print axioms ZhukCSP.Simplified.DummyProjection.row
#print axioms ZhukCSP.Simplified.DummyProjection.net
#print axioms ZhukCSP.Simplified.DummyProjection.core
#print axioms ZhukCSP.Simplified.DummyProjection.row_mem
#print axioms ZhukCSP.Simplified.DummyProjection.constant_solution
#print axioms ZhukCSP.Simplified.DummyProjection.original_linked
#print axioms ZhukCSP.Simplified.DummyProjection.no_dummy
#print axioms ZhukCSP.Simplified.DummyProjection.zero_essential
#print axioms ZhukCSP.Simplified.DummyProjection.core_constant
#print axioms ZhukCSP.Simplified.DummyProjection.walk_constant
#print axioms ZhukCSP.Simplified.DummyProjection.core_unlinked
#print axioms ZhukCSP.Simplified.DummyProjection.linkedness_lost

-- EmbeddedIncidences
#print axioms ZhukCSP.Simplified.VariableCopy
#print axioms ZhukCSP.Simplified.VariableCopy.value
#print axioms ZhukCSP.Simplified.VariableCopy.hom
#print axioms ZhukCSP.Simplified.VariableCopy.liftCongruences
#print axioms ZhukCSP.Simplified.VariableCopy.lift_at
#print axioms ZhukCSP.Simplified.VariableCopy.tail
#print axioms ZhukCSP.Simplified.VariableCopy.split
#print axioms ZhukCSP.Simplified.VariableCopy.incidences
#print axioms ZhukCSP.Simplified.VariableCopy.connected

-- EmbeddedMarkedComponent
#print axioms ZhukCSP.Simplified.VariableCopy.copy_walk
#print axioms ZhukCSP.Simplified.VariableCopy.linked
#print axioms ZhukCSP.Simplified.VariableCopy.missing
#print axioms ZhukCSP.Simplified.VariableCopy.mark_range

-- EssentialParameterFibres
#print axioms ZhukCSP.Simplified.essential_parameter_fibres

-- FailedClassMember
#print axioms ZhukCSP.Simplified.ConnectedLinear
#print axioms ZhukCSP.Simplified.DividingClassProblem.failed_member

-- FreeParentCoverStep
#print axioms ZhukCSP.Simplified.DividingClassProblem.alternative
#print axioms ZhukCSP.Simplified.free_parent_cover_step

-- InfeasibleLinearMember
#print axioms ZhukCSP.Simplified.DividingClassProblem.infeasible_linear_member

-- LastClassOccurrence
#print axioms ZhukCSP.Simplified.DividingClassProblem.pinned
#print axioms ZhukCSP.Simplified.DividingClassProblem.inParent
#print axioms ZhukCSP.Simplified.DividingClassProblem.LastPin
#print axioms ZhukCSP.Simplified.DividingClassProblem.last_occurrence

-- LastPinBridgeRoute
#print axioms ZhukCSP.Simplified.DividingClassProblem.LastPin.route

-- LinearMemberAnchor
#print axioms ZhukCSP.Simplified.DividingClassProblem.linear_member_anchor

-- ListParameterReduction
#print axioms ZhukCSP.Simplified.raw_parameter_fibres

-- ListScalarCharts
#print axioms ZhukCSP.Simplified.chartOfReads
#print axioms ZhukCSP.Simplified.raw_scalar_fibres

-- LivePrunedClass
#print axioms ZhukCSP.Simplified.isolated_survives
#print axioms ZhukCSP.Simplified.live_pruned_class

-- MissingScalarIncidence
#print axioms ZhukCSP.Simplified.missing_scalar_incidence

-- OriginalClassIncidences
#print axioms ZhukCSP.Simplified.DividingClassProblem.original_class_incidence

-- PartialParameterPins
#print axioms ZhukCSP.Simplified.LinearQuotientChart.partialBox
#print axioms ZhukCSP.Simplified.LinearQuotientChart.partialBox_root

-- PolynomialCutFactors
#print axioms ZhukCSP.Simplified.polynomial_factor_pin
#print axioms ZhukCSP.Algorithm.PCPointPins
#print axioms ZhukCSP.Algorithm.driver_pc_factor
#print axioms ZhukCSP.Algorithm.pc_cut_at_factor
#print axioms ZhukCSP.Algorithm.pc_cut_of_point_pins
#print axioms ZhukCSP.Algorithm.restriction_laws_of_point_pins
#print axioms ZhukCSP.Algorithm.restriction_laws_two_values

-- PrunedDividingParents
#print axioms ZhukCSP.Simplified.pruned_dividing_parents

-- RawListScopes
#print axioms ZhukCSP.Simplified.hits_of_alternatives
#print axioms ZhukCSP.Simplified.raw_all_of_flatMap
#print axioms ZhukCSP.Simplified.raw_single_of_splice

-- RepeatedScopeLinkage
#print axioms ZhukCSP.linked_core_of_essential_names

-- RestrictionStage
#print axioms ZhukCSP.Algorithm.cutStage
#print axioms ZhukCSP.Algorithm.fibreRead
#print axioms ZhukCSP.Algorithm.cutStage_rows
#print axioms ZhukCSP.Algorithm.cut_fibre_bounds
#print axioms ZhukCSP.Algorithm.cut_side_of_step
#print axioms ZhukCSP.Algorithm.local_cut_side
#print axioms ZhukCSP.Algorithm.binary_cut_side
#print axioms ZhukCSP.Algorithm.central_cut_side

-- ScopedClassFamily
#print axioms ZhukCSP.Simplified.scoped_class_family
#print axioms ZhukCSP.Simplified.crucial_at_common_weakenings

-- ScopedForestCover
#print axioms ZhukCSP.Simplified.CompatibleCover.branch
#print axioms ZhukCSP.Simplified.CompatibleCover.LocalRow
#print axioms ZhukCSP.Simplified.CompatibleCover.branchPort
#print axioms ZhukCSP.Simplified.CompatibleCover.branchPort_injective
#print axioms ZhukCSP.Simplified.CompatibleCover.localTable
#print axioms ZhukCSP.Simplified.CompatibleCover.localForest
#print axioms ZhukCSP.Simplified.CompatibleCover.local_normal
#print axioms ZhukCSP.Simplified.CompatibleCover.branch_solution
#print axioms ZhukCSP.Simplified.CompatibleCover.local_solution

-- SelectedForestBranch
#print axioms ZhukCSP.Simplified.DividingClassProblem.selectedForest
#print axioms ZhukCSP.Simplified.DividingClassProblem.repair_one_tree

-- SelectedTreeIncidence
#print axioms ZhukCSP.Simplified.DividingClassProblem.tree_incidence

-- SurvivingClassFamily
#print axioms ZhukCSP.Simplified.DividingClassProblem
#print axioms ZhukCSP.Simplified.DividingClassProblem.Q
#print axioms ZhukCSP.Simplified.DividingClassProblem.key
#print axioms ZhukCSP.Simplified.DividingClassProblem.parent
#print axioms ZhukCSP.Simplified.DividingClassProblem.bottom
#print axioms ZhukCSP.Simplified.DividingClassProblem.box
#print axioms ZhukCSP.Simplified.DividingClassProblem.classes
#print axioms ZhukCSP.Simplified.DividingClassProblem.anchor_hom
#print axioms ZhukCSP.Simplified.DividingClassProblem.ambient
#print axioms ZhukCSP.Simplified.DividingClassProblem.box_live
#print axioms ZhukCSP.Simplified.DividingClassProblem.family

-- SurvivingCoverSequence
#print axioms ZhukCSP.Simplified.MarkedCover
#print axioms ZhukCSP.Simplified.descend_marked_covers

-- SynchronizedMarkedAssembly
#print axioms ZhukCSP.Simplified.Synchronized.bottomFeasible
#print axioms ZhukCSP.Simplified.Synchronized.assemble_marked

-- Theorem41
#print axioms ZhukCSP.Simplified.zhuk_41

-- Theorem42
#print axioms ZhukCSP.Simplified.zhuk_42

-- Theorem43
#print axioms ZhukCSP.Simplified.zhuk_43

-- Theorem44
#print axioms ZhukCSP.Simplified.zhuk_44

-- TwoPointCentralPins
#print axioms ZhukCSP.Simplified.two_point_swap
#print axioms ZhukCSP.Simplified.two_point_central_pin

-- MixedCenterPCCuts
#print axioms ZhukCSP.Algorithm.MixedCenterPCCuts
#print axioms ZhukCSP.Algorithm.restriction_laws_iff_mixed_pc

-- ThreeValuePCFactor
#print axioms ZhukCSP.Simplified.ThreeValueFactor.A
#print axioms ZhukCSP.Simplified.ThreeValueFactor.countAt
#print axioms ZhukCSP.Simplified.ThreeValueFactor.w
#print axioms ZhukCSP.Simplified.ThreeValueFactor.special
#print axioms ZhukCSP.Simplified.ThreeValueFactor.polynomially_complete
#print axioms ZhukCSP.Simplified.ThreeValueFactor.exchange
#print axioms ZhukCSP.Simplified.ThreeValueFactor.exchange_closed
#print axioms ZhukCSP.Simplified.ThreeValueFactor.binary_free

-- ThreeValuePCCenters
#print axioms ZhukCSP.Simplified.ThreeValueFactor.side
#print axioms ZhukCSP.Simplified.ThreeValueFactor.rowTag
#print axioms ZhukCSP.Simplified.ThreeValueFactor.tag_property
#print axioms ZhukCSP.Simplified.ThreeValueFactor.relational_free
#print axioms ZhukCSP.Simplified.ThreeValueFactor.two_central
#print axioms ZhukCSP.Simplified.ThreeValueFactor.zero_not_central
#print axioms ZhukCSP.Simplified.ThreeValueFactor.carrier
#print axioms ZhukCSP.Simplified.ThreeValueFactor.zero_pin
#print axioms ZhukCSP.Simplified.ThreeValueFactor.identity_pc_cut
#print axioms ZhukCSP.Simplified.ThreeValueFactor.no_root_pc
#print axioms ZhukCSP.Simplified.ThreeValueFactor.zero_no_root

-- Fixed-template decision, core normalization, and the signed-clause compiler.
#print axioms ZhukCSP.Phase12Assembly.nonlinearSafeRestriction
#print axioms ZhukCSP.Phase12Assembly.linearWeakeningLaw
#print axioms ZhukCSP.PolySolve.decide_iff
#print axioms ZhukCSP.PolyExplicit.run_charged
#print axioms ZhukCSP.PolyExplicit.run_iff_indexed
#print axioms ZhukCSP.Simplified.ThreeValueFactor.catalog_selects_center
#print axioms ZhukCSP.hasWNU_iff_exists_core
#print axioms ZhukCSP.finite_template_catalog_decision
#print axioms ZhukCSP.finite_core_hardness
#print axioms ZhukCSP.finite_csp_np_certificate
#print axioms ZhukCSP.finite_template_np_complete
#print axioms ZhukCSP.csp_dichotomy_ledger
#print axioms ZhukCSP.DichotomyExamples.parity_decision
#print axioms ZhukCSP.DichotomyExamples.oneThree_reduction
#print axioms ZhukCSP.DichotomyExamples.disequality_catalog_cost
#print axioms ZhukCSP.AtomScopeLowerBound.every_reader_exceeds
#print axioms ZhukCSP.AtomScopeLowerBound.no_primitive_bound

-- Stored-row machines, reductions and refinements
#print axioms ZhukCSP.finite_stored_np_complete
#print axioms ZhukCSP.finite_stored_affine_tractable
#print axioms ZhukCSP.stored_affine_agrees_with_decide
#print axioms ZhukCSP.Stored.finite_stored_np_certificate
#print axioms ZhukCSP.Stored.Book.verify_spec
#print axioms ZhukCSP.Stored.Book.verify_cost
#print axioms ZhukCSP.Stored.Compiler.compile_cost
#print axioms ZhukCSP.Stored.frozen_emits
#print axioms ZhukCSP.Stored.frozen_correct
#print axioms ZhukCSP.Stored.Book.search_eq_decide
#print axioms ZhukCSP.Stored.Decoder.prune_cost
#print axioms ZhukCSP.Stored.Decoder.prune_solution
#print axioms ZhukCSP.Stored.cycle_spec
#print axioms ZhukCSP.Stored.fixed_cycle_polynomial
#print axioms ZhukCSP.Stored.flood_spec
#print axioms ZhukCSP.Stored.fixed_flood_polynomial
#print axioms ZhukCSP.Stored.reachableSplit_spec
#print axioms ZhukCSP.Stored.split_polynomial
#print axioms ZhukCSP.Stored.componentPart_spec
#print axioms ZhukCSP.Stored.component_polynomial
#print axioms ZhukCSP.Stored.checkTuple_correct
#print axioms ZhukCSP.Stored.checkTuple_cost
#print axioms ZhukCSP.Stored.filterProjections_spec
#print axioms ZhukCSP.Stored.filterProjections_cost
#print axioms ZhukCSP.Stored.projection_polynomial
#print axioms ZhukCSP.Stored.weaken_agrees
#print axioms ZhukCSP.Stored.weaken_cost
#print axioms ZhukCSP.Stored.prepared_weakening_spec
#print axioms ZhukCSP.Stored.readFibre_spec
#print axioms ZhukCSP.Stored.readFibre_cost
#print axioms ZhukCSP.Stored.applyCut_spec
#print axioms ZhukCSP.Stored.applyCut_cost
#print axioms ZhukCSP.StoredGaussian.solve_value
#print axioms ZhukCSP.StoredGaussian.solve_cost
#print axioms ZhukCSP.StoredGaussian.recoverRow_value
#print axioms ZhukCSP.StoredGaussian.recoverRow_cost
#print axioms ZhukCSP.StoredGaussian.learnBlock_value
#print axioms ZhukCSP.StoredGaussian.learnBlock_cost
#print axioms ZhukCSP.StoredGaussian.discoverRow_value
#print axioms ZhukCSP.StoredGaussian.discoverRow_cost
#print axioms ZhukCSP.StoredGaussian.Equations.run_spec
#print axioms ZhukCSP.StoredGaussian.Equations.run_cost
#print axioms ZhukCSP.DichotomyExamples.exactOne_search_correct
#print axioms ZhukCSP.DichotomyExamples.parity_polynomial
#print axioms ZhukCSP.DichotomyExamples.parity_runs
#print axioms ZhukCSP.DichotomyExamples.exactOne_runs

#print axioms ZhukCSP.Stored.weakenAll_value
#print axioms ZhukCSP.Stored.weakenAll_cost
#print axioms ZhukCSP.Stored.simultaneous_spec
#print axioms ZhukCSP.Stored.simultaneous_cost

-- Recursive stored drivers, residual queries, and executable instances
#print axioms ZhukCSP.finite_stored_domain_correct
#print axioms ZhukCSP.finite_stored_tractable_of_nonlinear
#print axioms ZhukCSP.stored_polynomial_decision_of_equations
#print axioms ZhukCSP.stored_reduction_of_no_wnu
#print axioms ZhukCSP.Stored.projectedRowsAt_bounded
#print axioms ZhukCSP.Stored.filterProjections_spec_on
#print axioms ZhukCSP.Stored.nonlinearRound_spec_bounded
#print axioms ZhukCSP.Stored.fixed_round_polynomial
#print axioms ZhukCSP.Stored.referenceStep_valid
#print axioms ZhukCSP.Stored.shapeCheck_spec
#print axioms ZhukCSP.Stored.shapeCheck_cost
#print axioms ZhukCSP.Stored.domainLoop_value
#print axioms ZhukCSP.Stored.domainLoop_cost
#print axioms ZhukCSP.Stored.runLevel_agrees
#print axioms ZhukCSP.Stored.modelLevel_correct
#print axioms ZhukCSP.Stored.runLevel_polynomial
#print axioms ZhukCSP.Stored.Decoder.runDomain_spec
#print axioms ZhukCSP.Stored.Decoder.runDomain_polynomial
#print axioms ZhukCSP.Stored.weakVector_network
#print axioms ZhukCSP.Stored.weakVector_bounded
#print axioms ZhukCSP.Stored.weakVector_count
#print axioms ZhukCSP.Stored.weakVector_cost
#print axioms ZhukCSP.Stored.relaxedPins_spec
#print axioms ZhukCSP.Stored.regularFirst_agrees
#print axioms ZhukCSP.Stored.regularFirst_valid
#print axioms ZhukCSP.Stored.regularFirst_polynomial
#print axioms ZhukCSP.Stored.originSet_pin
#print axioms ZhukCSP.Stored.atOrigin_agrees
#print axioms ZhukCSP.Stored.atOrigin_valid
#print axioms ZhukCSP.Stored.atOrigin_polynomial
#print axioms ZhukCSP.Stored.prepared_search_correct
#print axioms ZhukCSP.Stored.prepared_nonlinear_correct
#print axioms ZhukCSP.Stored.prepared_nonlinear_polynomial
#print axioms ZhukCSP.Stored.search_rejection_cost
#print axioms ZhukCSP.Stored.searchResidual_rejection_cost
#print axioms ZhukCSP.DichotomyExamples.parity_stored_decision
#print axioms ZhukCSP.DichotomyExamples.oneThree_stored_reduction
#print axioms ZhukCSP.DichotomyExamples.stored_clause_runs
#print axioms ZhukCSP.DichotomyExamples.incompatible_source_unsatisfiable
#print axioms ZhukCSP.DichotomyExamples.incompatible_target_unsatisfiable
#print axioms ZhukCSP.DichotomyExamples.incompatible_compiler_run
#print axioms ZhukCSP.DichotomyExamples.stored_domain_runs
#print axioms ZhukCSP.DichotomyExamples.stored_parity_runs

-- Stored affine families, component equations and crucial deletions
#print axioms ZhukCSP.StoredGaussian.buildFamily_value
#print axioms ZhukCSP.StoredGaussian.buildFamily_range
#print axioms ZhukCSP.StoredGaussian.buildFamily_cost
#print axioms ZhukCSP.StoredGaussian.Basis.eval_cost
#print axioms ZhukCSP.StoredGaussian.cutFamily_range
#print axioms ZhukCSP.StoredGaussian.cutFamily_decreases
#print axioms ZhukCSP.StoredGaussian.CutHistory.expand_value
#print axioms ZhukCSP.StoredGaussian.CutHistory.expand_cost
#print axioms ZhukCSP.StoredGaussian.learnRows_value
#print axioms ZhukCSP.StoredGaussian.learnRows_cost
#print axioms ZhukCSP.Stored.weakTree_relations
#print axioms ZhukCSP.Stored.chartBlock_width
#print axioms ZhukCSP.Stored.mixedChart_columns
#print axioms ZhukCSP.Stored.mixedChart_cost
#print axioms ZhukCSP.Stored.componentEquations_spec
#print axioms ZhukCSP.Stored.componentEquations_cost
#print axioms ZhukCSP.Stored.MixedChart.test_spec
#print axioms ZhukCSP.Stored.MixedChart.test_cost
#print axioms ZhukCSP.Stored.MixedChart.linkedCut_spec
#print axioms ZhukCSP.Stored.MixedChart.linkedCut_cost
#print axioms ZhukCSP.Stored.Crucial.prune_spec
#print axioms ZhukCSP.Stored.Crucial.prune_cost
#print axioms ZhukCSP.Stored.Crucial.localChoices_value
#print axioms ZhukCSP.Stored.Crucial.pool_cost
#print axioms ZhukCSP.DichotomyExamples.mixed_slice_runs
#print axioms ZhukCSP.DichotomyExamples.mixed_slice_correct
#print axioms ZhukCSP.Stored.Crucial.criticalFrame_shape
#print axioms ZhukCSP.Stored.Crucial.selectCore_spec
#print axioms ZhukCSP.Stored.Crucial.criticalFrame_cost
#print axioms ZhukCSP.Stored.regularFrontier_value
#print axioms ZhukCSP.Stored.pullBlock_iff
#print axioms ZhukCSP.Stored.MixedChart.nonlinked_spec
#print axioms ZhukCSP.Stored.MixedChart.nonlinked_cost
#print axioms ZhukCSP.Stored.linearResidual_polynomial
#print axioms ZhukCSP.Stored.exists_registered
#print axioms ZhukCSP.Stored.ChartIndex.initial_dimension
#print axioms ZhukCSP.Stored.ChartIndex.lifts_iff
#print axioms ZhukCSP.Stored.ChartIndex.linked_law
#print axioms ZhukCSP.Stored.prepared_linear_polynomial
#print axioms ZhukCSP.DichotomyExamples.binary_program_runs
#print axioms ZhukCSP.DichotomyExamples.binary_program_correct

-- Obtain the public proof inventory from the imported environment. This includes
-- generated public theorem constants and declarations outside the package namespace.
open Lean Elab Command in
run_cmd
  let env ← getEnv
  let mut proofs := #[]
  for (name, info) in env.constants.toList do
    if info.isTheorem && !isPrivateName name then
      if let some idx := env.getModuleIdxFor? name then
        if `ZhukCSP |>.isPrefixOf env.header.moduleNames[idx.toNat]! then
          proofs := proofs.push name
  logInfo m!"PUBLIC_THEOREMS {proofs.size}"
  for name in proofs.qsort Name.lt do
    let axioms ← collectAxioms name
    if axioms.isEmpty then
      logInfo m!"'{name}' does not depend on any axioms"
    else
      logInfo m!"'{name}' depends on axioms: {axioms.qsort Name.lt |>.map MessageData.ofConstName |>.toList}"
#print axioms ZhukCSP.Stored.Crucial.frontier_perm
#print axioms ZhukCSP.Stored.Crucial.single_coverage
#print axioms ZhukCSP.Stored.LinearFrame.critical
#print axioms ZhukCSP.Stored.ChartIndex.component_query
#print axioms ZhukCSP.Stored.linearResidual_valid
#print axioms ZhukCSP.Stored.linearResidual_agrees
#print axioms ZhukCSP.Stored.prepared_linear_correct
#print axioms ZhukCSP.DichotomyExamples.parity_stored_dichotomy
#print axioms ZhukCSP.DichotomyExamples.pin_residual_runs
#print axioms ZhukCSP.DichotomyExamples.pin_residual_correct
#print axioms ZhukCSP.finite_stored_tractable
#print axioms ZhukCSP.csp_dichotomy
