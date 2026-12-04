# Lean formalization

The project formalizes finite induced obstructions for the tangle crossing number in the full binary tree model. [Manuscript](../paper/main.pdf) · [Declaration concordance](../paper/LEAN-CORRESPONDENCE.md)

## Build and audit

Use Python 3.10 or later and an Elan installation with `lake` in the path. The project pins Lean 4.35.0 and the complete dependency manifest. From this directory, run:

```sh
python verify.py
```

Lake can obtain the pinned dependencies on the first ordinary build. For an offline build with those packages already present, run `python verify.py --packages /path/to/packages`, using a directory containing the pinned Mathlib package and its transitive dependencies. Prebuilt objects from the pinned toolchain speed up the build. The verifier registers the supplied paths for that invocation.

The verifier runs `lake build` and elaborates [Verify.lean](Verify.lean). It checks the transitive axioms of the displayed declarations against `propext`, `Classical.choice`, and `Quot.sound`.

## Main declarations

- `Critical.exact_layout_iff_four_labels` for locality of whole crossing masks. [CriticalBound.lean](Critical/CriticalBound.lean)
- `Critical.exists_tree_affine_restriction` for lifting a mask of weight below the threshold using a subset of its pairs. [TreeAffine.lean](Critical/TreeAffine.lean)
- `Critical.exists_induced_crossing_kernel` and `Critical.rCritical_card_le_three_pow` for the size bound and truncated crossing number on genuinely pruned trees. [StrongFiniteness.lean](Critical/StrongFiniteness.lean)
- `Critical.exists_finset_forbidden_types` for a finite set of normalized forbidden representatives and an equivalence with avoidance up to induced isomorphism. [Forbidden.lean](Critical/Forbidden.lean)
- `Critical.twoCritical_size_bound_of_balanced_core` for the eight-leaf bound at threshold two when the tanglegram contains the balanced nonplanar quartet. [QuartetCore.lean](Critical/QuartetCore.lean)

The separate scripts for the computer-assisted small-threshold results are documented in the [computation guide](../computations/README.md).

The three modules in `Tanglegrams/` are reused from the preceding tanglegram project. [Attribution and license scope](../LICENSE.md)
