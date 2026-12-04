"""Compare selected C++ checks with direct enumeration of child orders."""

import argparse
import ast
from functools import cache
from itertools import combinations, permutations, product
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


@cache
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    first, *tail = labels
    result = []
    for size in range(len(tail)):
        for selected in combinations(tail, size):
            remaining = tuple(label for label in tail if label not in selected)
            result.extend(product(trees((first, *selected)), trees(remaining)))
    return tuple(result)


@cache
def orders(tree):
    if isinstance(tree, int):
        return ((tree,),)
    result = []
    for left, right in product(*map(orders, tree)):
        result.extend((left + right, right + left))
    return tuple(result)


@cache
def order_masks(tree):
    return tuple(
        sum(
            1 << (a * (a - 1) // 2 + b)
            for i, a in enumerate(order)
            for b in order[i + 1 :]
            if a > b
        )
        for order in orders(tree)
    )


def prune(tree, keep):
    if isinstance(tree, int):
        return tree if tree in keep else None
    left, right = (prune(child, keep) for child in tree)
    if left is None:
        return right
    if right is None:
        return left
    return left, right


def quartet_code(tree):
    code = 0
    for i, triple in enumerate(combinations(range(4), 3)):
        left, right = prune(tree, triple)
        outgroup = left if isinstance(left, int) else right
        code += 3**i * triple.index(outgroup)
    return code


def check_quartet_table(executable, env):
    run = subprocess.run([executable], check=True, capture_output=True, text=True, env=env)
    records = [tuple(map(int, row.split())) for row in run.stdout.splitlines()]
    assert len(records) == 81**2
    by_code = {quartet_code(tree): order_masks(tree) for tree in trees(tuple(range(4)))}
    assert len(by_code) == 15
    for (a, left), (b, right) in product(by_code.items(), repeat=2):
        possible = sum(1 << crossing for crossing in {x ^ y for x, y in product(left, right)})
        assert records[81 * a + b] == (possible, possible & 255), (a, b)
    print("Quartet table: all 225 pairs agree with direct enumeration.", flush=True)


def encode(tree, labels):
    if isinstance(tree, int):
        return str(labels[tree])
    left, right = sorted(encode(child, labels) for child in tree)
    return f"({left},{right})"


def canonical(left, right, n):
    return min(
        tuple(sorted((encode(left, labels), encode(right, labels))))
        for labels in permutations(range(n))
    )


def brute_centres(n):
    candidates = trees(tuple(range(n)))
    unlabelled = (".",) * n
    representative = {encode(tree, unlabelled): tree for tree in candidates}
    pairs = [(i, j) for j in range(1, n) for i in range(j)]
    keep = [sum(1 << k for k, pair in enumerate(pairs) if x not in pair) for x in range(n)]
    result = set()
    for left, right in product(representative.values(), candidates):
        masks = {a ^ b for a, b in product(order_masks(left), order_masks(right))}
        if min(mask.bit_count() for mask in masks) != 3:
            continue
        if all(any((mask & allowed).bit_count() <= 2 for mask in masks) for allowed in keep):
            result.add(canonical(left, right, n))
    return result


def check_centres(executable, env, n, expected_classes):
    run = subprocess.run(
        [executable, str(n), "1"], check=True, capture_output=True, text=True, env=env
    )
    records = set()
    for row in run.stdout.splitlines():
        size, left, right, *_ = row.split()
        assert int(size) == n
        records.add(canonical(ast.literal_eval(left), ast.literal_eval(right), n))
    assert records == brute_centres(n)
    assert len(records) == expected_classes
    print(f"Centre generator on {n} leaves: all {len(records)} classes agree.", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default="g++")
    args = parser.parse_args()
    compiler = shutil.which(args.compiler)
    if compiler is None:
        raise SystemExit("GNU g++ not found")
    compiler = Path(compiler).resolve()
    source = Path(__file__).resolve().parents[1] / "critical-four"
    with tempfile.TemporaryDirectory(prefix="tanglegram-cross-check-") as temp:
        env = os.environ.copy()
        env.update(TEMP=temp, TMP=temp, TMPDIR=temp)
        env["PATH"] = str(compiler.parent) + os.pathsep + env["PATH"]
        table = Path(temp) / "table.exe"
        generator = Path(temp) / "generate.exe"
        harness = r'''
#include "tables.hpp"
int main() {
    init4();
    for (int a = 0; a < 81; ++a)
        for (int b = 0; b < 81; ++b)
            std::cout << all4[a][b] << ' ' << ok4[a][b] << '\n';
}
'''
        subprocess.run(
            [compiler, "-std=c++20", "-O2", "-I", source, "-x", "c++", "-", "-o", table],
            input=harness,
            text=True,
            check=True,
            env=env,
        )
        check_quartet_table(table, env)
        subprocess.run(
            [compiler, "-std=c++20", "-O2", "-fopenmp", source / "generate.cpp", "-o", generator],
            check=True,
            env=env,
        )
        check_centres(generator, env, 5, 0)
        check_centres(generator, env, 6, 13)


if __name__ == "__main__":
    main()
