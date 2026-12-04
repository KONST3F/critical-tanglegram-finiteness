# Independent checks of two C++ stages

From the repository root, run `python computations/cross-checks/check.py`
with Python 3.10+ and GNU g++ with C++20 and OpenMP. To select a different
compiler executable, pass `--compiler` followed by its path. Keep Python
assertions enabled. The script compiles the corresponding C++ programs in
a temporary directory.

The Python checks generate labelled trees by root splits and enumerate
the orders from independent child swaps. They verify the full and
restricted crossing-mask tables for all 225 ordered pairs of labelled
four-leaf trees. They also compare all isomorphism classes returned by
the centre generator on five and six leaves with direct enumeration.
The expected class counts are zero and thirteen, respectively. These
checks cover these small sizes and table entries. The main computation
driver covers the larger centre sizes and extension search.
