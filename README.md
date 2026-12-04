# Finite Induced Obstructions for the Tanglegram Crossing Number

[Manuscript PDF](paper/main.pdf) · [Lean theorem](lean/Critical/Forbidden.lean) · [Paper-to-Lean concordance](paper/LEAN-CORRESPONDENCE.md) · [Reproduce the finite checks](computations/README.md)

For each fixed crossing threshold, there are only finitely many minimal forbidden induced binary tanglegrams. This answers Problem 1(i) of Czabarka, Smith, and Székely. Their question asks whether a finite list of induced obstructions characterizes the class with tangle crossing number at most $k$. [Original problem](https://arxiv.org/html/2007.06091v2#S1)

## Results

Let $r\ge 1$ be an integer. A tanglegram $T$ is $r$-crossing-critical if $\mathrm{crt}(T)\ge r$ and every nonempty proper induced subtanglegram has crossing number below $r$. Every $r$-crossing-critical tanglegram has at most $4\cdot3^{r-1}$ leaves on each side. The threshold for the class with at most $k$ crossings is $r=k+1$.

More generally, one can retain a set $W$ of at most $4\cdot3^{r-1}$ matched leaves in polynomial time so that

$$
\min\lbrace r,\mathrm{crt}(T[W])\rbrace=\min\lbrace r,\mathrm{crt}(T)\rbrace.
$$

A layout of $T[W]$ with fewer than $r$ crossings yields a layout of $T$ whose set of crossing pairs is contained in the crossing set of the given layout of $T[W]$. The full layout may change the orders of the retained leaves. The proof uses local parity checks on at most four matched leaves and selects checks in successive affine spaces.

The maximum critical sizes at the first four thresholds are $4$, $8$, $12$, and $16$. The exact first threshold is checked in Lean. Thresholds two through four use mathematical reductions and separately reproducible finite computations. Section 7 proves sharpness of the exponential bound for hereditary affine systems in which each parity check uses at most four pair coordinates and at most four distinct leaf labels across those pairs. For binary tanglegrams the manuscript proves the lower bound $4r$.

## Check the proof

Install Elan and use Python 3.10 or later. The project pins Lean 4.35.0, Mathlib and the transitive Lake dependencies. From a fresh checkout:

```sh
cd lean
python verify.py
```

The script builds the project through Lake and audits the transitive axioms of the checked declarations. See the [Lean project guide](lean/README.md) for offline checking with an existing dependency cache.

## Build the paper

From `paper/`, run `tectonic main.tex`. The [build instructions](paper/README.md) identify the Tectonic version and the reproducible build timestamp. The [computation guide](computations/README.md) describes the separate finite checks used for the small thresholds.

## Use of AI and review status

The mathematical proof, its formalization in Lean 4, and the accompanying manuscript were developed using a multi-agent AI system in a human-directed research investigation. The general formal proof has been verified in Lean 4. Independent external peer review is welcome.

## Citation

Please cite this work by its title and repository URL.

> *Finite Induced Obstructions for the Tanglegram Crossing Number* (2026).  
> [Project repository](https://github.com/KONST3F/critical-tanglegram-finiteness)

## License

- Manuscript and documentation. [CC BY 4.0](LICENSES/CC-BY-4.0.txt)
- Lean formalization and supporting code. [Apache 2.0](LICENSES/Apache-2.0.txt)

See the [license scope and upstream notices](LICENSE.md).
