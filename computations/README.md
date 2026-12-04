# Reproducing the finite checks

The [manuscript](../paper/main.pdf) explains how the finite tests enter the proofs at the small crossing thresholds. The general finite-obstruction theorem has a separate [Lean proof](../lean/README.md).

Use Python 3.10 or later with NumPy for the first three commands. The checked Python environment used NumPy 2.3.5. Run with assertions enabled.

```sh
python -B small/through_three.py
python -B small/equality_three.py
python -B small/extensions.py
```

- `through_three.py` enumerates centres for the second and third thresholds and cross-checks the one- and two-leaf feasibility tables by direct signed equations.
- `equality_three.py` checks the equality case at the third threshold. Its output counts the extensions excluded by each test.
- `extensions.py` checks the exact extension lists and the bounded single-, two-, and three-block cases used by the majority argument.

For the fourth threshold use GNU C++20 with libstdc++, OpenMP, and an unsigned 128-bit integer type. The driver compiles the checks and starts from the tree generator.

```sh
python -B critical-four/reproduce.py --part critical --threads 4
```

Use `--compiler` to supply a GNU C++ executable if it is outside the path. With six threads the centre enumeration can take several minutes. The driver writes intermediate files into `critical-four/build/`. The `--reuse-centres` option rechecks a supplied list and skips centre generation. A fresh reproduction uses the command above without that option.

The fourth-threshold run audits 138,122 centre records, tests 6,550 surviving type lists, and reconstructs 279,630 pairs of trees. It uses both the local-mask tables and the separate Python reconstruction and parity solver. Some centre records represent the same type. The reconstruction checks take the generated centres and surviving type lists as input. The mathematical completeness of those earlier stages is justified in the manuscript.

The [independent cross-check](cross-checks/README.md) compares all 225 four-leaf layout tables with direct enumeration and separately checks the isomorphism classes of five- and six-leaf centres.
