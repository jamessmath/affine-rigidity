# Rebuild report for v1.0.0

The 18 Lean files in this release were compiled from source with Lean 4.19.0 and the dependency revisions in the Lake manifest. The second build used a separate directory, cached upstream dependencies and direct Lean invocations in dependency order. No earlier project object files were imported. The public release changes the Lake package version to 1.0.0 and preserves all Lean sources, the toolchain and the dependency lockfile.

Compilation and the axiom audit exited successfully without warnings. The [output](axioms.txt) gives the axiom dependencies for 166 distinct declarations and the principal theorem signature. The 166 sets of dependencies matched the original build. Of these, 165 used only `propext`, `Classical.choice` and `Quot.sound`. One used only `propext` and `Quot.sound`.

The high-density theorem starts from a bijection preserving the unordered block family and the numerical deletion bound in the admissible range. A separate sharpness theorem produces examples at equality for every admissible field and dimension. See the [coverage table](../README.md#formalization-scope) for the exact scope.

The rebuild was AI-assisted. Lean checks the stated propositions against their formal definitions. Correspondence to the prose, originality and the mathematical interest of the results remain matters for human review.
