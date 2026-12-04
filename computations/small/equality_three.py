from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
import numpy as np

if not __debug__:
    raise RuntimeError("Run Python without -O")


# A leaf is an integer. A pair is a binary node.
def insert(t, v):
    yield (t, v)  # new root
    if isinstance(t, tuple):
        a, b = t
        for z in insert(a, v):
            yield (z, b)
        for z in insert(b, v):
            yield (a, z)


@lru_cache(None)
def trees(n):
    if n == 1:
        return [0]
    return [z for t in trees(n - 1) for z in insert(t, n - 1)]


def prune(t, S):
    if isinstance(t, int):
        return t if t in S else None
    a, b = (prune(x, S) for x in t)
    return b if a is None else a if b is None else (a, b)


def rename(t, d):
    return d[t] if isinstance(t, int) else tuple(rename(x, d) for x in t)


def name(t, labels=True):
    if isinstance(t, int):
        return str(t) if labels else "."
    return "(" + ",".join(sorted(name(x, labels) for x in t)) + ")"


def orders(t, canonical=False):
    if isinstance(t, int):
        yield (t,)
        return
    a, b = t
    x, y = (name(a, False), name(b, False)) if canonical else (0, 0)
    for u, v in product(orders(a, canonical), orders(b, canonical)):
        if x <= y:
            yield u + v
        if y <= x:
            yield v + u


def key(T, U):
    # Equal keys imply equivalence by an explicit relabelling and possibly a swap.
    def one(a, b):
        for order in orders(a, True):
            d = {w: i for i, w in enumerate(order)}
            yield name(rename(a, d)), name(rename(b, d))

    return min(min(one(T, U)), min(one(U, T)))


def index(n):
    return {e: 1 << i for i, e in enumerate(combinations(range(n), 2))}


def patterns(t, u, I):
    def signs(a):
        return [sum(I[y, x] for x, y in combinations(o, 2) if x > y) for o in orders(a)]

    return {x ^ y for x, y in product(signs(t), signs(u))}


def clusters(t):
    out = []

    def visit(a):
        if isinstance(a, int):
            return 1 << a
        z = visit(a[0]) | visit(a[1])
        out.append(z)
        return z

    visit(t)
    return out


def codes(C, Q):
    # For each of the four triples, encode its cherry by the omitted leaf.
    out = np.zeros(len(C), dtype=np.int32)
    for a, b, c in combinations(Q, 3):
        m = (1 << a) | (1 << b) | (1 << c)
        z = C & m
        out = (
            3 * out
            + (z == (m ^ (1 << a))).any(axis=1)
            + 2 * (z == (m ^ (1 << b))).any(axis=1)
        )
    return out


F = trees(4)
assert len(F) == 15
I4 = index(4)
ids = codes(np.array([clusters(t) for t in F]), range(4)).tolist()
assert len(set(ids)) == 15
id_by_name = dict(zip(map(name, F), ids))
ok = np.zeros((64, 81, 81), dtype=np.int32)
for t, x in zip(F, ids):
    for u, y in zip(F, ids):
        for e in patterns(t, u, I4):
            ok[e, x, y] = 1

assert np.all(ok[[0, 1, 2, 4, 8, 16, 32]][:, ids][:, :, ids].any(axis=0))


def pack(bits):
    return int.from_bytes(np.packbits(bits, bitorder="little").tobytes(), "little")


def cores(m):
    if m == 4:
        for t, u in product(F, repeat=2):
            if 0 not in patterns(t, u, I4):
                yield t, u
        return
    right = trees(m)
    assert len(right) == {5: 105, 6: 945, 7: 10395, 8: 135135}[m]
    full = (1 << len(right)) - 1
    L = set(range(m))
    C = np.array([clusters(t) for t in right], dtype=np.uint16)
    groups = {}
    for Q in combinations(range(m), 4):
        v = codes(C, Q)
        groups[Q] = {c: pack(v == c) for c in ids}
        assert sum(g.bit_count() for g in groups[Q].values()) == len(right)
    for t in {name(a, False): a for a in right}.values():
        checks = {}
        for Q, G in groups.items():
            d = dict(zip(Q, range(4)))
            x = id_by_name[name(rename(prune(t, Q), d))]
            local = {None: 0}
            local.update({(Q[a], Q[b]): v for (a, b), v in I4.items()})
            checks[Q] = {
                e: sum(h for y, h in G.items() if ok[v, x, y]) for e, v in local.items()
            }

        def cheap(S):
            # Bit j means that restriction to S has cost at most one.
            rows = [r for Q, r in checks.items() if set(Q) <= S]
            result = 0
            for e in [None, *combinations(sorted(S), 2)]:
                bits = full
                for r in rows:
                    bits &= r.get(e, r[None])
                result |= bits
            return result

        bits = full ^ cheap(L)
        for a in range(m):
            bits &= cheap(L - {a})
            if not bits:
                break
        while bits:
            low = bits & -bits
            yield t, right[low.bit_length() - 1]
            bits ^= low


def quartet_masks(X, Y, O, quads):
    # X,Y are arrays of cluster bitsets. The grid ranges over all tree pairs.
    v = np.full((len(X), len(Y)), (1 << len(O)) - 1, dtype=np.int32)
    for Q in quads:
        signature = defaultdict(int)
        for j, P in enumerate(O):
            bits = sum(h for (a, b), h in I4.items() if (Q[a], Q[b]) in P)
            signature[bits] |= 1 << j
        table = sum(mask * ok[k] for k, mask in signature.items())
        v &= table[np.ix_(codes(X, Q), codes(Y, Q))]
    return v.ravel()


def extensions(t, u, m, O):
    x, y = m, m + 1

    def sides(a):
        one = list(insert(a, x))
        two = [z for b in one for z in insert(b, y)]
        ids1 = {name(b): j for j, b in enumerate(one)}
        assert len(ids1) == 2 * m - 1
        assert len(set(map(name, two))) == (2 * m - 1) * (2 * m + 1)

        def type_of(b, v):
            S = set(range(m)) | {v}
            d = {i: i if i < m else x for i in S}
            return ids1[name(rename(prune(b, S), d))]

        return one, two, [[type_of(b, v) for b in two] for v in (x, y)]

    L, LL, li = sides(t)
    R, RR, ri = sides(u)
    ix, iy = [
        np.array([i * len(R) + j for i, j in product(l, r)]) for l, r in zip(li, ri)
    ]

    def arr(trees):
        return np.array([clusters(z) for z in trees], np.uint16)

    A = quartet_masks(arr(L), arr(R), O, (s + (x,) for s in combinations(range(m), 3)))
    B = quartet_masks(
        arr(LL), arr(RR), O, (s + (x, y) for s in combinations(range(m), 2))
    )
    B &= A[ix] & A[iy]
    global left_ids, right_ids
    left_ids, right_ids = [
        {name(z): j for j, z in enumerate(side)} for side in (LL, RR)
    ]
    return A.tolist(), ix.tolist(), iy.tolist(), B.tolist()


def reject(A, ix, iy, B, K, b):
    modes = defaultdict(set)
    joint = defaultdict(int)
    for i, a in enumerate(A):
        modes[a].add((i,))
    for x, y, v in zip(ix, iy, B):
        joint[x, y] |= v
        if v != (A[x] & A[y]):
            modes[v].add(tuple(sorted((x, y))))
    assert all(joint[x, y] == joint[y, x] for x, y in list(joint))

    def meet(ms):
        ans = K
        for a in ms:
            ans &= a
        return ans

    # Enumerate minimal empty intersections. Each member must still
    # exclude a private candidate. Branch on one surviving candidate.
    seen = set()

    def covers(M):
        if M in seen:
            return
        seen.add(M)
        if not all(meet(M - {a}) & ~a for a in M):
            return
        left = meet(M)
        if not left:
            yield M
            return
        bit = left & -left
        for a in modes:
            if (a & bit) == 0:
                yield from covers(M | {a})

    # Assign each endpoint to a previous vertex of the same type or a fresh
    # vertex. Endpoints of a single two-leaf test must be distinct.
    def assignments(types, positions):
        if not positions:
            yield types, []
            return
        x, *rest = positions
        for i in [j for j, t in enumerate(types) if t == x] + [len(types)]:
            T = types if i < len(types) else types + [x]
            for W, p in assignments(T, rest):
                if i not in p:
                    yield W, [i] + p

    def possible_after_each_deletion(V, blocks):
        for t in range(len(V)):
            alive = meet(a for a, I in blocks if t not in I)
            other = V[:t] + V[t + 1 :]
            for x in other:
                alive &= A[x]
            for x, y in combinations(other, 2):
                alive &= joint[x, y]
            if not alive:
                return False
        return True

    weights = {a: max(map(len, D)) for a, D in modes.items()}

    def place(V, blocks, tail, slots):
        if len(V) + slots <= b:
            return
        if not tail:
            hits.append((V, blocks))
            return
        a = tail[0]
        left = slots - weights[a]
        for P in modes[a]:
            if len(V) + len(P) + left <= b:
                continue
            for W, I in assignments(V, P):
                H = blocks + [(a, I)]
                if possible_after_each_deletion(W, H):
                    place(W, H, tail[1:], left)

    count = large = top = 0
    for M in covers(frozenset()):
        count += 1
        w = sum(weights[a] for a in M)
        top = max(top, w)
        if w > b:
            large += 1
            place([], [], sorted(M, key=lambda a: len(modes[a])), w)
    return count, large, top


def rank(Z):
    B = {}
    for x in Z:
        while x and x.bit_length() in B:
            x ^= B[x.bit_length()]
        if x:
            B[x.bit_length()] = x
    return len(B)


from collections import Counter


@lru_cache(300000)
def restricted_code(t, q):
    return id_by_name[name(rename(prune(t, q), dict(zip(q, range(4)))))]


@lru_cache(None)
def extend(t, P):
    ids = [name(a) for a in insert(t, 8)]
    L = [t]
    for j, x in enumerate(P, 8):
        S = set(range(8)) | {j}
        d = dict(enumerate(range(8)))
        d[j] = 8
        L = [
            v for a in L for v in insert(a, j) if name(rename(prune(v, S), d)) == ids[x]
        ]
    return L


def good12(t, u):
    # Codes 0,1,2,4 are explained in the text.
    B = Qbad(t, u, 12)
    if any(not (x & y or x & z or y & z) for x, y, z in combinations(B, 3)):
        return 0
    if any(len(x & y) == 1 for x, y in combinations(B, 2)):
        return 1
    if cheap2(t, u, None):
        return 4
    if not all(cheap2(t, u, a) for a in range(12)):
        return 2
    return 3


def Qbad(t, u, n):
    return [
        set(q)
        for q in combinations(range(n), 4)
        if not ok[0, restricted_code(t, q), restricted_code(u, q)]
    ]


def cheap2(t, u, a):
    tab = []
    for q in combinations(sorted(set(range(12)) - {a}), 4):
        x, y = restricted_code(t, q), restricted_code(u, q)
        tab.append(
            (int(ok[0, x, y]), x, y, {(q[i], q[j]): b for (i, j), b in I4.items()})
        )
    tab.sort(key=lambda row: row[0])

    def rec(z):
        for _, x, y, V in tab:
            if not ok[sum(V.get(e, 0) for e in z), x, y]:
                return len(z) < 2 and any(rec(z | {e}) for e in V if e not in z)
        return True

    return rec(set())


@lru_cache(100000)
def pair_names(t):
    return [
        name(
            rename(
                prune(t, set(range(8)) | {i, j}),
                dict(list(enumerate(range(8))) + [(i, 8), (j, 9)]),
            )
        )
        for i, j in combinations(range(8, 12), 2)
    ]


def relevant(x, y, V, O, data):
    A, ix, iy, B = data
    Z = [
        (i, j, B[left_ids[a] * len(right_ids) + right_ids[b]])
        for (i, j), a, b in zip(combinations(range(4), 2), pair_names(x), pair_names(y))
    ]

    def alive(h):
        w = (1 << len(O)) - 1
        for i, j, b in Z:
            if h not in (i, j):
                w &= b
        return w

    return not alive(None) and all(alive(i) for i in range(4))


C = Counter()
for m in range(5, 9):
    reps = {key(t, u): (t, u) for t, u in cores(m)}
    assert len(reps) == {5: 2, 6: 80, 7: 180, 8: 56}[m]
    for t, u in reps.values():
        I = index(m)
        Z = patterns(t, u, I)
        assert min(map(int.bit_count, Z)) >= 2
        O = [
            frozenset(e for e, i in I.items() if i & z)
            for z in sorted(Z)
            if z.bit_count() == 2
        ]
        if not O:
            continue
        dim = rank(z * 2 + 1 for z in Z) - 1
        loss = dim + 1 - rank(z * 2 + 1 for z in Z if z.bit_count() <= 3)
        data = extensions(t, u, m, O)
        hits = []
        if m < 8:
            b = (11 if loss else 10) - m
            assert b >= 4
            reject(*data, (1 << len(O)) - 1, b)
            assert not hits
            continue
        assert loss >= 1
        bad = Qbad(t, u, 8)
        assert any(not (a & b) for a, b in combinations(bad, 2))
        reject(*data, (1 << len(O)) - 1, 3)
        for V in set(tuple(sorted(v)) for v, h in hits):
            assert len(V) == 4
            for x, y in product(
                extend(t, tuple(i // 15 for i in V)),
                extend(u, tuple(i % 15 for i in V)),
            ):
                if not relevant(x, y, V, O, data):
                    C[5] += 1
                    continue
                z = good12(x, y)
                C[z] += 1
                assert z != 3, (x, y)
    print(m, len(reps), flush=True)
print(sorted(C.items()))
assert sum(C.values()) == 3778956
