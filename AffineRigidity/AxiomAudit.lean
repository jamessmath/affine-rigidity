import AffineRigidity

/-!
# Axiom Verification Audit (`#print axioms`) — AFFINE-LEAN-003

Verifies that every principal theorem in `AffineRigidity` (all 49 previously audited
theorems from `AFFINE-LEAN-001`, all 58 previously audited theorems from `AFFINE-LEAN-002`,
and all 59 new principal theorems from `AFFINE-LEAN-003`, for **166 audited declarations**
in total) relies solely on Lean 4's standard foundational axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorryAx`, zero custom axioms, and zero
`Lean.ofReduceBool` / `Lean.trustCompiler`.
-/

-- ============================================================================
-- PART I: ALL 49 PREVIOUSLY AUDITED DECLARATIONS FROM AFFINE-LEAN-001
-- ============================================================================

-- Phase 3A & 3B: Cardinalities & Refilled Block Intersections
#print axioms AffineRigidity.card_levelV
#print axioms AffineRigidity.card_intactBlock
#print axioms AffineRigidity.card_paddedBlock
#print axioms AffineRigidity.card_intactBlock_inter_intactBlock
#print axioms AffineRigidity.card_paddedBlock_inter_intactBlock
#print axioms AffineRigidity.card_paddedBlock_inter_paddedBlock_of_ne
#print axioms AffineRigidity.card_paddedBlock_inter_paddedBlock_bounds
#print axioms AffineRigidity.tripleEval_rank_eq_two_or_three
#print axioms AffineRigidity.card_triple_puncturedKer
#print axioms AffineRigidity.card_triple_intactBlock_eq_zero_or_pow
#print axioms AffineRigidity.card_triple_intactBlock_of_rank_three

-- Phase 3C: Lemma 3.1 (Intrinsic Class Recovery)
#print axioms AffineRigidity.Presentation.card_blocks
#print axioms AffineRigidity.Presentation.card_inter_eq_one_iff
#print axioms AffineRigidity.Presentation.disjoint_padded_iff_isCenter
#print axioms AffineRigidity.BlockIso.dirMap_endpoints
#print axioms AffineRigidity.BlockIso.dirMap_refill
#print axioms AffineRigidity.BlockIso.dirMap_injOn
#print axioms AffineRigidity.BlockIso.dirMap_surjOn
#print axioms AffineRigidity.BlockIso.card_dirs_eq
#print axioms AffineRigidity.BlockIso.mapBlock_center
#print axioms AffineRigidity.BlockIso.isFlipped_iff
#print axioms AffineRigidity.BlockIso.not_isFlipped_iff_isUnflipped

-- Phase 3D: Lemma 3.2 (Detection)
#print axioms AffineRigidity.detection

-- Phase 3E: Lemma 3.3 (Pair Obstruction)
#print axioms AffineRigidity.pair_obstruction_eq
#print axioms AffineRigidity.pair_obstruction_nesting
#print axioms AffineRigidity.detectionSupport_ssubset

-- Phase 3F: Theorem 3.4 (Universal Flip Hierarchy — Core)
#print axioms AffineRigidity.BlockIso.orderedRefills_ssubset
#print axioms AffineRigidity.BlockIso.orderedRefills_unique
#print axioms AffineRigidity.BlockIso.orderedRefills_linearIndependent
#print axioms AffineRigidity.BlockIso.card_flippedRefills_le_dim
#print axioms AffineRigidity.BlockIso.dirType_eval_ne_zero_iff
#print axioms AffineRigidity.BlockIso.not_isFlipped_of_dirType_eq_zero
#print axioms AffineRigidity.BlockIso.dirType_pos_spec
#print axioms AffineRigidity.BlockIso.exists_dir_of_dirType
#print axioms AffineRigidity.BlockIso.card_dirs_le_nBound
#print axioms AffineRigidity.nBound_sub_succ
#print axioms AffineRigidity.nBound_strictAnti
#print axioms AffineRigidity.BlockIso.card_dirs_le_nBound_of_le
#print axioms AffineRigidity.shiftedCycleIso
#print axioms AffineRigidity.BlockIso.factor_shiftedCycle

-- Proposition 3.5 (Uniqueness of semilinear shifted-cycle maps)
#print axioms AffineRigidity.uniqueness_semilinear_shiftedCycle
#print axioms AffineRigidity.uniqueness_bound_of_params

-- Section 6 (Exactness of the Admissible Regime — Core)
#print axioms AffineRigidity.ag32FullIso
#print axioms AffineRigidity.ag32Del4Iso
#print axioms AffineRigidity.ag32_pi32_not_semilinear
#print axioms AffineRigidity.ag32_pi32_not_semilinear_swap
#print axioms AffineRigidity.ag29_G29_not_semilinear
#print axioms AffineRigidity.ag29_G29_not_semilinear_swap
#print axioms AffineRigidity.ag29_disjoint_paddedBlocks

-- ============================================================================
-- PART II: ALL 58 PREVIOUSLY AUDITED DECLARATIONS FROM AFFINE-LEAN-002
-- ============================================================================

-- Phase 1 (FlipHierarchy.lean): Exposed reusable shifted-cycle block-image lemmas
#print axioms AffineRigidity.shiftedCycle_map_padded_type0
#print axioms AffineRigidity.shiftedCycle_map_intact_type0
#print axioms AffineRigidity.shiftedCycle_map_padded_typePos
#print axioms AffineRigidity.shiftedCycle_map_endpointIntact_typePos
#print axioms AffineRigidity.shiftedCycle_map_center_typePos

-- Phase 1 (FlipHierarchyComplete.lean): Equality characterization, exact flip & suffix cycles, sharpness, consolidated Theorem 3.4
#print axioms AffineRigidity.card_allowedTypePosDirs
#print axioms AffineRigidity.card_allowedType0Dirs
#print axioms AffineRigidity.card_allowedDirs
#print axioms AffineRigidity.BlockIso.dirs_subset_allowedDirs
#print axioms AffineRigidity.BlockIso.card_dirs_eq_nBound_iff
#print axioms AffineRigidity.shiftedCycleIso_isFlipped_iff
#print axioms AffineRigidity.shiftedCycleIso_isFlipped_iff_pos
#print axioms AffineRigidity.shiftedCycleIso_flippedDirs
#print axioms AffineRigidity.shiftedCycleIso_flippedRefills
#print axioms AffineRigidity.shiftedCycleIso_card_flippedRefills
#print axioms AffineRigidity.satisfiesHierarchyTyping_drop
#print axioms AffineRigidity.suffixCycleIso
#print axioms AffineRigidity.suffixCycleIso_isFlipped_iff
#print axioms AffineRigidity.suffixCycleIso_flippedRefills
#print axioms AffineRigidity.empty_suffix_is_identity
#print axioms AffineRigidity.universal_flip_hierarchy_sharpness
#print axioms AffineRigidity.sharpness_k_eq_one
#print axioms AffineRigidity.sharpness_k_eq_dim
#print axioms AffineRigidity.universal_flip_hierarchy

-- Phase 2A–2D (UnflippedStructure.lean): Unflipped partition preservation, radical quotient, 2-coord additivity, K(g) subfield & Aut restriction
#print axioms AffineRigidity.BlockIso.unflipped_preserves_partition
#print axioms AffineRigidity.BlockIso.unflipped_preserves_sameLevel
#print axioms AffineRigidity.BlockIso.unflipped_preserves_radical_coset
#print axioms AffineRigidity.BlockIso.unflipped_mem_radical_iff
#print axioms AffineRigidity.BlockIso.radicalQuotientEquiv
#print axioms AffineRigidity.BlockIso.radical_dim_card_identities
#print axioms AffineRigidity.two_coord_additivity
#print axioms AffineRigidity.two_coord_rel_of_adapted
#print axioms AffineRigidity.multSubfield
#print axioms AffineRigidity.mem_subfield_iff_pow_card_eq
#print axioms AffineRigidity.multSubfield_restrict_aut

-- Phase 2E (AdaptedCoords.lean): Support graph, adapted coordinates, and Lemma 4.1 (Minimal Field)
#print axioms AffineRigidity.exists_retained_basis
#print axioms AffineRigidity.support_nonempty_and_connected
#print axioms AffineRigidity.adaptedCoord_edge_eq
#print axioms AffineRigidity.adaptedCoord_realized_over_minimalField
#print axioms AffineRigidity.minimalField_le_of_realizable
#print axioms AffineRigidity.minimalField_le_of_linear_realizable
#print axioms AffineRigidity.minimalField_indep_of_tree

-- Phase 2E+ (UnflippedClassification.lean): Theorem 4.2 (both directions), Theorem 4.4 (all 4 parts), Corollary 4.5(1) (all 4 cases)
#print axioms AffineRigidity.finrank_quot_radical_eq
#print axioms AffineRigidity.BlockIso.preservesHyperplanePartitions_of_unflipped
#print axioms AffineRigidity.exists_adaptedSystem
#print axioms AffineRigidity.complete_unflipped_structure_forward
#print axioms AffineRigidity.complete_unflipped_structure_converse
#print axioms AffineRigidity.refill_not_mem_radical
#print axioms AffineRigidity.fiber_lift_is_blockIso_iff
#print axioms AffineRigidity.card_compatibleLift
#print axioms AffineRigidity.nonempty_compatibleLift_iff
#print axioms AffineRigidity.unflipped_rigid_of_full_rank_q_le_three
#print axioms AffineRigidity.unflipped_rigid_of_full_rank_prime
#print axioms AffineRigidity.unflipped_rigid_of_full_rank_connected_q4
#print axioms AffineRigidity.unflipped_rigid_of_full_rank_connected_fullField

-- Phase 3 (Exceptions.lean): Complete Proposition 6.2 explicit AG(2,9) 4-direction BlockIso
#print axioms AffineRigidity.ag29Source_card_dirs
#print axioms AffineRigidity.ag29Iso
#print axioms AffineRigidity.ag29Iso_isUnflipped

-- ============================================================================
-- PART III: NEW PRINCIPAL DECLARATIONS IN AFFINE-LEAN-003 (59 DECLARATIONS)
-- ============================================================================

-- Phase 1A & 1B (ReviewResolutions.lean): Independent Review Findings A (Theorem 4.4) & B (Lemma 4.1)
#print axioms AffineRigidity.map_intactBlock_of_preservesPartitions
#print axioms AffineRigidity.image_intactBlocks_of_preservesPartitions
#print axioms AffineRigidity.admissible_padded_ne_intact
#print axioms AffineRigidity.admissible_padded_eq_iff
#print axioms AffineRigidity.preserves_blocks_iff_refill_eq
#print axioms AffineRigidity.mkUnflippedBlockIso
#print axioms AffineRigidity.mkUnflippedBlockIso_isUnflipped
#print axioms AffineRigidity.preserves_blocks_composite_cycle_iff
#print axioms AffineRigidity.mkShiftedCycleCompositeIso
#print axioms AffineRigidity.blockIsoLiftEquivCompatibleLift
#print axioms AffineRigidity.card_blockIsoLift
#print axioms AffineRigidity.card_compositeBlockIsoLift
#print axioms AffineRigidity.adaptedSystem_compField_eq_minimalField
#print axioms AffineRigidity.adaptedSystem_compField_indep_of_basis

-- Phase 2 (RigidityThreshold.lean): Corollary 4.5 Threshold B(d, q) & Unflipped Rigidity Derivation
#print axioms AffineRigidity.nBound_three_le_Nproj_pred
#print axioms AffineRigidity.Nproj_pred_le_unflippedThreshold
#print axioms AffineRigidity.Nproj_pred_add_one_le_unflippedThreshold
#print axioms AffineRigidity.unflippedThreshold_lt_nBound_two
#print axioms AffineRigidity.regime_separation_chain
#print axioms AffineRigidity.Nproj_subfield_le_threshold
#print axioms AffineRigidity.card_directions_in_submodule
#print axioms AffineRigidity.card_dirs_le_Nproj_finrank
#print axioms AffineRigidity.finrank_spanDirs_eq_of_gt_threshold
#print axioms AffineRigidity.supportGraph_connected_of_gt_threshold
#print axioms AffineRigidity.card_dirs_le_Nproj_compField
#print axioms AffineRigidity.compField_eq_top_of_gt_threshold
#print axioms AffineRigidity.unflipped_partition_semilinear_of_gt_threshold
#print axioms AffineRigidity.unflipped_blockIso_semilinear_of_gt_threshold

-- Phases 3 & 4 (MainRigidity.lean): Theorem 5.1(1) & Universal Sharpness at D = (q - 1) q^(d - 2)
#print axioms AffineRigidity.deletionCount_lt_iff_card_dirs_gt_nBound_two
#print axioms AffineRigidity.deletionCount_eq_iff_card_dirs_eq_nBound_two
#print axioms AffineRigidity.card_flippedRefills_le_one_of_high_density
#print axioms AffineRigidity.zero_flip_semilinear_of_high_density
#print axioms AffineRigidity.one_flip_semilinear_swap_of_high_density
#print axioms AffineRigidity.semilinear_and_swap_mutually_exclusive
#print axioms AffineRigidity.semilinear_unique
#print axioms AffineRigidity.semilinear_swap_unique
#print axioms AffineRigidity.concentration_of_semilinear_swap
#print axioms AffineRigidity.concentration_point_unique_of_high_density
#print axioms AffineRigidity.transportedSwapIso
#print axioms AffineRigidity.fixed_target_swap_iff_compatible
#print axioms AffineRigidity.sharp_generalized_affine_rigidity
#print axioms AffineRigidity.sharp_generalized_affine_rigidity_sharp

-- Phase 5 (Corollary45Complete.lean): Corollary 4.5 Necessity & Exact Attainment at n = B(d, q)
#print axioms AffineRigidity.transportPresentationByPartition
#print axioms AffineRigidity.nonrigid_of_rank_deficient
#print axioms AffineRigidity.nonrigid_of_coloop_card_ge_five
#print axioms AffineRigidity.nonrigid_of_disconnected_nonprime
#print axioms AffineRigidity.exists_nonmult_linearEquiv_of_proper_subfield
#print axioms AffineRigidity.nonrigid_of_proper_compField
#print axioms AffineRigidity.unflipped_threshold_attainment

-- Bonus (IntermediateRigidity.lean): Theorem 5.1(2) Intermediate-Density Classification & Realizability
#print axioms AffineRigidity.card_flippedRefills_le_two_of_gt_threshold
#print axioms AffineRigidity.zero_flip_semilinear_of_gt_threshold
#print axioms AffineRigidity.one_flip_semilinear_swap_of_gt_threshold
#print axioms AffineRigidity.two_flip_semilinear_twoCycle_of_gt_threshold
#print axioms AffineRigidity.semilinear_and_twoCycle_mutually_exclusive
#print axioms AffineRigidity.swap_and_twoCycle_mutually_exclusive
#print axioms AffineRigidity.semilinear_twoCycle_unique
#print axioms AffineRigidity.intermediate_density_classification
#print axioms AffineRigidity.intermediate_density_all_three_classes_nonempty
#print axioms AffineRigidity.concentration_point_unique_sharp

-- Exact signature check for the consolidated principal Theorem 5.1(1) declaration
#check @AffineRigidity.sharp_generalized_affine_rigidity
