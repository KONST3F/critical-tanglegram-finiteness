# Lean formalization

The project formalizes finite induced obstructions for the tangle crossing number in the full binary tree model. [Manuscript](../paper/main.pdf) · [Declaration concordance](../paper/LEAN-CORRESPONDENCE.md)

## Build and audit

Use Python 3.10 or later and an Elan installation with `lake` in the path. The project pins Lean 4.35.0 and the complete dependency manifest. From this directory, run:

```sh
python verify.py
```

Lake can obtain the pinned dependencies on the first ordinary build. With the pinned toolchain and dependencies already present, use `python verify.py --packages /path/to/packages` for an offline build. Before invoking Lake the verifier matches the supplied source files against [the dependency fingerprints](dependency-pins.json), which bind to [the Lake manifest](lake-manifest.json). Each fingerprint covers the paths and SHA-256 hashes of the files in the pinned upstream tree. A source export without `.git` works, and UTF-8 CRLF text is normalized to LF during the check. A missing, extra, or modified source file causes the verifier to stop before building.

Git metadata, `.lake` build products, and the generated ProofWidgets `widget/package-lock.json.hash` stamp are outside the source check. Use a trusted cache for prebuilt objects. The source check does not attest those objects. The fingerprints record the upstream commit and tree IDs. The digest hashes the UTF-8 paths in sorted order, each followed by a zero byte and the binary SHA-256 digest of its canonical contents. For a tracked symbolic link the contents are its target text, including on checkouts that store the target as a regular file.

The verifier runs `lake build` and elaborates [Verify.lean](Verify.lean). It checks the transitive axioms of the displayed declarations against `propext`, `Classical.choice`, and `Quot.sound`.

## Main declarations

- `Critical.exact_layout_iff_four_labels` for locality of whole crossing masks. [CriticalBound.lean](Critical/CriticalBound.lean)
- `Critical.exists_tree_affine_restriction` for lifting a mask of weight below the threshold using a subset of its pairs. [TreeAffine.lean](Critical/TreeAffine.lean)
- `Critical.exists_induced_crossing_kernel` and `Critical.rCritical_card_le_three_pow` for the size bound and truncated crossing number on genuinely pruned trees. [StrongFiniteness.lean](Critical/StrongFiniteness.lean)
- `Critical.exists_finset_forbidden_types` for a finite set of normalized forbidden representatives and an equivalence with avoidance up to induced isomorphism. [Forbidden.lean](Critical/Forbidden.lean)
- `Critical.twoCritical_size_bound_of_balanced_core` for the eight-leaf bound at threshold two when the tanglegram contains the balanced nonplanar quartet. [QuartetCore.lean](Critical/QuartetCore.lean)

The separate scripts for the computer-assisted small-threshold results are documented in the [computation guide](../computations/README.md).

The three modules in `Tanglegrams/` are reused from the preceding tanglegram project. [Attribution and license scope](../LICENSE.md)
