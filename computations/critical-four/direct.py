"""Independent reconstruction and signed-equation checks for surviving type lists."""

from ast import literal_eval
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def insert(t, x):
    yield (x, t)
    if isinstance(t, tuple):
        a, b = t
        for u in insert(a, x):
            yield u, b
        for v in insert(b, x):
            yield a, v


def grow(t, extra):
    states = [t]
    for x in extra:
        states = [v for u in states for v in insert(u, x)]
    return states


def replacements(t, n, positions):
    # Each original node is the placeholder below its own inserted leaves.
    counter = n

    def rec(u):
        nonlocal counter
        if isinstance(u, int):
            roots = [u]
            j = u
        else:
            left, right = map(rec, u)
            roots = product(left, right)
            j = counter
            counter += 1
        extra = [n + h for h, v in enumerate(positions) if v == j]
        # Never insert into the interior of the placeholder subtree.
        shapes = grow(-1, extra)

        def plug(s, r):
            if s == -1:
                return r
            if isinstance(s, int):
                return s
            return tuple(plug(a, r) for a in s)

        return [plug(s, r) for r in roots for s in shapes]

    return rec(t)


@lru_cache(2048)
def columns(t):
    out = {}
    next_id = 0

    def rec(u):
        nonlocal next_id
        if isinstance(u, int):
            return [u]
        a, b = map(rec, u)
        for i, j in product(a, b):
            out[min(i, j), max(i, j)] = next_id, i > j
        next_id += 1
        return a + b

    rec(t)
    return out


def solve(eqs, m, skip, full):
    # Simultaneous parity propagation for all old candidate patterns.
    p = list(range(2 * m))
    w = [0] * (2 * m)
    ok = full
    for i, j, u, v, b in eqs:
        if i == skip or j == skip:
            continue
        while u != p[u]:
            b ^= w[u]
            u = p[u]
        while v != p[v]:
            b ^= w[v]
            v = p[v]
        if u == v:
            ok &= ~b
            if not ok:
                return 0
        else:
            p[u] = v
            w[u] = b
    return ok


def check(folder, n):
    records = (folder / f"c{n}.txt").read_text().splitlines()
    jobs = (folder / f"strong{n}.txt").read_text().splitlines()
    total = 0
    for line in jobs:
        j, *types = map(int, line.split())
        size, a, b, k, *patterns = records[j].split()
        patterns = list(map(int, patterns))
        assert int(size) == n and len(patterns) == int(k) and len(types) > 4
        full = (1 << len(patterns)) - 1
        m = n + len(types)
        target = {
            (i, j): sum(
                1 << p
                for p, z in enumerate(patterns)
                if z >> (j * (j - 1) // 2 + i) & 1
            )
            for j in range(n)
            for i in range(j)
        }
        L, R = zip(*(divmod(x, 2 * n - 1) for x in types))
        for t, u in product(
            replacements(literal_eval(a), n, L), replacements(literal_eval(b), n, R)
        ):
            total += 1
            l, r = columns(t), columns(u)
            assert len(l) == len(r) == m * (m - 1) // 2
            eqs = [
                (
                    i,
                    j,
                    x,
                    m + r[i, j][0],
                    target.get((i, j), 0) ^ (full if z != r[i, j][1] else 0),
                )
                for (i, j), (x, z) in l.items()
            ]
            if solve(eqs, m, None, full):
                continue
            assert any(not solve(eqs, m, v, full) for v in range(n, m)), (t, u)
    print("direct", n, len(jobs), total, flush=True)
    return total


if __name__ == "__main__":
    folder = Path(sys.argv[1] if len(sys.argv) > 1 else ".")
    assert sum(check(folder, n) for n in range(6, 12)) == 279630
