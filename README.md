# Affine Rigidity

Lean 4 formalization accompanying [*Nested Supports, Shifted Cycles, and Sharp Rigidity of Punctured and Refilled Affine Hyperplane Families*](manuscript/Affine_Rigidity_v2_1.pdf).

**James Sealtiel** · Independent Researcher · New York, USA

## What changes in [v1.1.0](https://doi.org/10.5281/zenodo.25466557)

Why can deleting six of the thirteen parallel classes on 26 points introduce a new kind of isomorphism? Page 2 works through the seven surviving classes and shows how a shifted three-cycle acts on them. The revised introduction connects the construction to covering designs, finite geometry and code equivalence. Appendix B maps the results to Lean declarations and explains how to reproduce the checks.

The theorem numbering, proofs and existing PDF path are preserved from [v1.0.0](https://doi.org/10.5281/zenodo.25465165). The PDF filename retains the original manuscript identifier. All 18 Lean files, the toolchain and the dependency lockfile are unchanged. The archived verification report and output are from v1.0.0.

## Verify from a fresh checkout

Install [Elan](https://github.com/leanprover/elan#installation), then run these commands at the repository root. The toolchain file selects Lean 4.19.0. The Lake manifest pins Mathlib v4.19.0 at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` and records the transitive dependency revisions.

```sh
lake --version
lake exe cache get
lake build
lake env lean AffineRigidity/AxiomAudit.lean
```

The cache command retrieves precompiled Mathlib dependencies. The build checks the project’s Lean modules. The audit prints axiom dependencies for 166 selected declarations and the full type of the principal theorem. Axiom dependencies should be subsets of `propext`, `Classical.choice`, and `Quot.sound`.

The [rebuild report](verification/README.md) and [axiom output](verification/axioms.txt) record a second compilation of the project sources.

## Formalization scope

The main classification covers finite fields of size $q$ and vector spaces of dimension $d$ in the admissible range $q \ge 3, d \ge 3$ or $q = 2, d \ge 4$. A block isomorphism is a bijection on the nonzero vectors that preserves the unordered family of blocks.

| Manuscript result | Main Lean declarations |
| --- | --- |
| Lemmas 3.1–3.3, recovery, detection and pair obstruction | `Presentation.card_inter_eq_one_iff`, [`detection`, `pair_obstruction_eq`, `pair_obstruction_nesting`](AffineRigidity/Detection.lean) |
| Theorem 3.4, flip hierarchy and sharpness | [`universal_flip_hierarchy`, `universal_flip_hierarchy_sharpness`](AffineRigidity/FlipHierarchyComplete.lean) |
| Proposition 3.5, uniqueness under the numerical hypothesis | [`uniqueness_semilinear_shiftedCycle`](AffineRigidity/Uniqueness.lean) |
| Lemma 4.1, minimal field and basis independence for a fixed component span | [`adaptedSystem_compField_eq_minimalField`, `adaptedSystem_compField_indep_of_basis`](AffineRigidity/ReviewResolutions.lean) |
| Theorem 4.2, unflipped structure | [`complete_unflipped_structure_forward`, `complete_unflipped_structure_converse`](AffineRigidity/UnflippedClassification.lean) |
| Theorem 4.4, fixed-target compatibility and lift counts | [`preserves_blocks_iff_refill_eq`, `preserves_blocks_composite_cycle_iff`, `card_blockIsoLift`, `card_compositeBlockIsoLift`](AffineRigidity/ReviewResolutions.lean) |
| Corollary 4.5, unflipped rigidity and threshold | [`unflipped_blockIso_semilinear_of_gt_threshold`](AffineRigidity/RigidityThreshold.lean), [`unflipped_threshold_attainment`](AffineRigidity/Corollary45Complete.lean) |
| Theorem 5.1(1), high-density classification and threshold sharpness | [`sharp_generalized_affine_rigidity`, `sharp_generalized_affine_rigidity_sharp`](AffineRigidity/MainRigidity.lean), [`concentration_point_unique_sharp`](AffineRigidity/IntermediateRigidity.lean) |
| Theorem 5.1(2), intermediate-density classification and realizability | [`intermediate_density_classification`, `intermediate_density_all_three_classes_nonempty`](AffineRigidity/IntermediateRigidity.lean) |
| Theorem 6.1 and Proposition 6.2, exceptional examples | [`ag32FullIso`, `ag32Del4Iso`, `ag29Iso`](AffineRigidity/Exceptions.lean) |

Theorem 5.1(3) has supporting declarations for the flip hierarchy, unflipped structure, and extension counts. Its consolidated statement, Theorem 5.2 on exact labeled extremal enumeration, and the Appendix A computational census are outside this release’s formal coverage. The definitions and theorem types in Lean specify exactly what the formalization establishes.

## AI assistance

This work used substantial AI assistance in the mathematical research, manuscript drafting and revision, Lean implementation and proof development, and verification work, including build and axiom-audit workflows. James Sealtiel is the named author. Lean’s kernel checks the encoded theorem statements and proof terms within the pinned environment.

## Citation and license

Cite the software using [CITATION.cff](CITATION.cff). The Lean code and project files are available under the [MIT License](LICENSE). The [preprint](manuscript/Affine_Rigidity_v2_1.pdf) is licensed separately under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). It has not undergone external peer review.
