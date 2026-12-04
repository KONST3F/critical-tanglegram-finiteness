# Manuscript

[PDF](main.pdf) · [Lean concordance](LEAN-CORRESPONDENCE.md) · [Companion proof](../lean/README.md)

## Build

Run `tectonic main.tex` in this directory. The checked build uses Tectonic `0.17.0+20260731` with its standard v33 bundle. With that bundle already cached, an offline build is possible:

```sh
SOURCE_DATE_EPOCH=1796342400 tectonic --only-cached main.tex
```

In PowerShell:

```powershell
$env:SOURCE_DATE_EPOCH = '1796342400'
tectonic --only-cached main.tex
```

The build calls BibTeX and writes `main.pdf`. The fixed timestamp makes it possible to compare PDF bytes when using the same engine and bundle.

[main.tex](main.tex) sets the manuscript structure. The proofs are under [sections/](sections/), the vector figure sources under [figures/](figures/), and the bibliography in [references.bib](references.bib). The [companion computation guide](../computations/README.md) documents the finite checks.
