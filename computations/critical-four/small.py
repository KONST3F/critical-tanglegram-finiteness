"""Independent four-leaf classification and the ten-leaf dimension example."""

import itertools as it

if not __debug__:
    raise RuntimeError("Enable assertions")


def trees(labels):
    a, *tail = labels
    if not tail:
        yield a
    for k in range(len(tail)):
        for sub in it.combinations(tail, k):
            other = tuple(x for x in tail if x not in sub)
            yield from it.product(trees((a,) + sub), trees(other))


def orders(t):
    if isinstance(t, int):
        yield (t,)
        return
    for a, b in it.product(orders(t[0]), orders(t[1])):
        yield a + b
        yield b + a


def inversion(p):
    return sum(
        1 << (a * (a - 1) // 2 + b)
        for j, a in enumerate(p)
        for b in p[j + 1 :]
        if a > b
    )


def stats(a, b):
    x, y = map(lambda t: list(map(inversion, orders(t))), (a, b))
    z = {u ^ v for u in x for v in y}
    q = min(t.bit_count() for t in z)
    o = [t for t in z if t.bit_count() == q]
    basis = {}
    for t in o:
        t ^= o[0]
        while t:
            h = t.bit_length()
            if h not in basis:
                basis[h] = t
                break
            t ^= basis[h]
    return q, len(o), len(basis)


def key(t, p):
    if isinstance(t, int):
        return str(p[t])
    return "(" + ",".join(sorted(key(v, p) for v in t)) + ")"


def canon(a, b):
    return min(tuple(sorted((key(a, p), key(b, p)))) for p in it.permutations(range(4)))


def main():
    labels = tuple(range(4))
    all_t = list(trees(labels))
    assert len(all_t) == 15
    bad = {canon(a, b) for a, b in it.product(all_t, repeat=2) if stats(a, b)[0]}
    first = ((0, (1, (2, 3))), (((0, 2), 1), 3))
    second = (((0, 3), (1, 2)), ((0, 2), (1, 3)))
    assert bad == {canon(*first), canon(*second)} and len(bad) == 2
    print("four leaves", stats(*first), stats(*second))
    a = (0, (1, (2, (3, (4, (5, (6, (7, (8, 9)))))))))
    b = (2, (5, (0, (3, (8, (1, ((4, 9), (6, 7))))))))
    z = stats(a, b)
    print("ten leaves", z)
    assert z == (3, 17, 9)


if __name__ == "__main__":
    main()
