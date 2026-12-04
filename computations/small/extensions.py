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
    C = np.array([clusters(t) for t in right], dtype=np.int32)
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


from itertools import combinations_with_replacement as cwr


def assignments(data, C, keep):
    A, ix, iy, B = data
    modes = defaultdict(set)
    for x, y, z in zip(ix, iy, B):
        modes[x, y].add(z)
    n = len(C)
    N = range(n)

    def need(*omit):
        return keep | sum(set(C[i] for i in N if i not in omit))

    @lru_cache(None)
    def fit(x, y, w):
        return any((z & w) == w for z in modes[x, y])

    @lru_cache(None)
    def kill(x, y, w, s):
        return any((z & w) == w and not (z & s) for z in modes[x, y])

    dom = [[a for a, z in enumerate(A) if z & need(i) == need(i)] for i in N]

    def search(V):
        i = len(V)
        if i == n:
            for j, x in enumerate(V):
                s = C[j]
                if C.count(s) == 2:
                    continue
                if not A[x] & s:
                    continue
                if any(k != j and kill(x, y, need(j, k), s) for k, y in enumerate(V)):
                    continue
                if any(
                    kill(x, g, need(j), s)
                    and all(fit(y, g, need(k)) for k, y in enumerate(V) if k != j)
                    for g in range(len(A))
                ):
                    continue
                return None
            return V
        for x in dom[i]:
            if any(
                not (
                    kill(x, y, need(i, j), C[i])
                    if C[i] == C[j]
                    else fit(x, y, need(i, j))
                )
                for j, y in enumerate(V)
            ):
                continue
            z = search(V + [x])
            if z:
                return z
        return None

    return search([])


def private():
    for t, u in {key(t, u): (t, u) for t, u in cores(4)}.values():
        O = [frozenset([e]) for e, i in I4.items() if i in patterns(t, u, I4)]
        assert len(O) in (2, 4)
        data = extensions(t, u, 4, O)
        for keep in [0] + [1 << i for i in range(len(O))]:
            top = 0
            for n in range(1, 9):
                for C in cwr([1 << i for i in range(len(O)) if (1 << i) != keep], n):
                    if max(map(C.count, C)) > 2:
                        continue
                    v = assignments(data, C, keep)
                    if v:
                        top = n
            print("private", len(O), keep, top)

            if not keep:
                assert top <= 4
            if len(O) == 4 and keep == 2:
                assert name(t) == name((0, (1, (2, 3)))) and name(u) == name(
                    (((0, 2), 1), 3)
                )
                assert O[1] == frozenset([(0, 3)]) and top <= 2


checks = {}
for i, j in product(ids, repeat=2):
    Z = np.nonzero(ok[:, i, j])[0].tolist()
    C = [v for v in range(1, 64) if len({(z & v).bit_count() % 2 for z in Z}) == 1]
    checks[i, j] = [
        (tuple(e for e, b in I4.items() if v & b), (v & Z[0]).bit_count() % 2)
        for v in C
        if not any(w != v and w & v == w for w in C)
    ]


def choices(V, G):
    d = len(V)
    P = list(combinations(range(d), 2))
    L = [G[V[i], V[j]] for i, j in P]
    for seq in product(*L):
        x = -1
        for a in seq:
            x &= a
        if x:
            continue
        alive = [-1] * d
        for (i, j), a in zip(P, seq):
            for k in range(d):
                if k != i and k != j:
                    alive[k] &= a
        if all(alive):
            yield [g[v] for g, v in zip(L, seq)]


def tab(data):
    A, ix, iy, B = data
    G = defaultdict(lambda: defaultdict(list))
    for j, (x, y, z) in enumerate(zip(ix, iy, B)):
        if x <= y and z and (A[x] & A[y]):
            G[x, y][z].append(j)
    return G


def bits(y):
    while y:
        z = y & -y
        yield z.bit_length() - 1
        y -= z


def trial(t, u, m, Z, O, data, Vlist, ds, cap=9):
    A, ix, iy, B = data
    I = index(m)
    pmap = index(12)
    D = max(ds)

    def emb(z):
        return sum(pmap[e] for e, b in I.items() if z & b)

    raw = [emb(z) for z in Z if z.bit_count() == 3]
    outside = [(e, b) for e, b in pmap.items() if m <= e[1] < m + D]
    raw.extend(emb(z) | b for z in Z if z.bit_count() == 2 for e, b in outside)
    full = (1 << len(raw)) - 1
    U = {e: sum(1 << i for i, x in enumerate(raw) if x & b) for e, b in pmap.items()}
    limit = {d: full for d in ds}
    for d in ds:
        for e, b in outside:
            if e[1] >= m + d:
                limit[d] &= ~U[e]

    @lru_cache(None)
    def mask(q, i, j):
        z = full
        for S, b in checks[i, j]:
            p = 0
            for a, c in S:
                p ^= U[q[a], q[c]]
            z &= p if b else full ^ p
        return z

    def table(T, J):
        C = np.array([clusters(z) for z in T])
        return [codes(C, q).tolist() for q in J]

    tabs = {}
    for k in [1, 2]:
        J = [p + tuple(range(m, m + k)) for p in combinations(range(m), 4 - k)]

        def side(v):
            z = list(insert(v, m))
            return z if k == 1 else [w for a in z for w in insert(a, m + 1)]

        L, R = side(t), side(u)
        tabs[k] = [len(R), list(zip(J, table(L, J), table(R, J)))]

    @lru_cache(150000)
    def atom(v, ext):
        w, Q = tabs[len(ext)]
        i, j = divmod(v, w)
        z = full
        for q, l, r in Q:
            z &= mask(q[: -len(ext)] + ext, l[i], r[j])
            if not z:
                break
        return z

    @lru_cache(90000)
    def options(seq, ext):
        out = set(atom(v, ext) for v in seq)
        r = 0
        for a in out:
            r |= a
        return r, tuple(out)

    @lru_cache(100000)
    def dim(z):
        if z.bit_count() <= cap + 1:
            return z.bit_count() - 1
        return rank(2 * raw[i] + 1 for i in bits(z)) - 1

    def assess(z, lst):
        if dim(z) <= cap:
            return True
        if not lst:
            return False
        return all(assess(z & v, lst[1:]) for v in lst[0])

    stats = Counter()

    def test(V, L):
        d = len(V)
        z = limit[d]
        opts = []
        for i, x in enumerate(V):
            z &= atom(x, (m + i,))
        if dim(z) > cap:
            for seq, ext in zip(L, combinations(range(m, m + d), 2)):
                a, b = options(tuple(seq), ext)
                z &= a
                if len(b) > 1:
                    opts.append(b)
                if dim(z) <= cap:
                    break
        stats[d] += 1
        assert assess(z, opts), (t, u, V, dim(z))

    if 1 in ds:
        for x, v in enumerate(A):
            if not v:
                test((x,), [])
    if 2 in ds:
        G = defaultdict(list)
        for k, (x, y, v) in enumerate(zip(ix, iy, B)):
            if x <= y and A[x] and A[y] and not v:
                G[x, y].append(k)
        for V, L in G.items():
            test(V, [L])
    if max(ds) > 2:
        G = tab(data)
        for V in Vlist:
            if len(V) in ds:
                for L in choices(V, G):
                    test(V, L)
    return stats


def extended(t, types, m):
    L = [t]
    ids = [name(z) for z in insert(t, m)]
    for j, x in enumerate(types, m):
        S = set(range(m)) | {j}
        d = {i: i for i in range(m)}
        d[j] = m
        L = [
            v for a in L for v in insert(a, j) if name(rename(prune(v, S), d)) == ids[x]
        ]
    return L


def rule_out_five(t, u, m, V, data, r):
    # For the five unresolved type multisets, enumerate actual joint trees.
    assert m == 6 and len(V) == 5
    A, ix, iy, B = data
    count = 0

    def pair_id(x, i, j, table):
        d = {v: v for v in range(m)}
        d[i] = m
        d[j] = m + 1
        return table[name(rename(prune(x, d), d))]

    for a, b in product(
        extended(t, [v // 11 for v in V], m), extended(u, [v % 11 for v in V], m)
    ):
        count += 1
        pairs = [
            (
                i,
                j,
                B[
                    pair_id(a, i, j, left_ids) * len(right_ids)
                    + pair_id(b, i, j, right_ids)
                ],
            )
            for i, j in combinations(range(m, m + 5), 2)
        ]

        def alive(v):
            z = (1 << r) - 1
            for i, j, p in pairs:
                if v not in (i, j):
                    z &= p
            return z

        assert alive(None) or any(not alive(v) for v in range(m, m + 5))
    return count


def rank_and_extension():
    global hits
    long = actual = 0
    for m in range(4, 9):
        R = {key(t, u): (t, u) for t, u in cores(m)}
        assert len(R) == [2, 2, 80, 180, 56][m - 4]
        stats = Counter()
        for t, u in R.values():
            I = index(m)
            Z = patterns(t, u, I)
            p = 1 if m == 4 else 2
            assert min(map(int.bit_count, Z)) >= p
            O = [
                frozenset(e for e, i in I.items() if i & z)
                for z in Z
                if z.bit_count() == p
            ]
            if not O:
                assert m == 6
                continue
            assert rank(2 * z + 1 for z in Z if z.bit_count() == p) <= 3 * p + 1
            data = extensions(t, u, m, O)
            hits = []
            reject(*data, (1 << len(O)) - 1, 4 if m == 4 else 2)
            Vlist = set(tuple(sorted(v)) for v, h in hits)
            for V in Vlist:
                if len(V) > 4:
                    long += 1
                    actual += rule_out_five(t, u, m, V, data, len(O))
            if m > 4:
                # Include size 12 as an extra check, even though already covered earlier.
                stats.update(trial(t, u, m, Z, O, data, Vlist, [1, 2, 3, 4]))
        print("rank", m, sorted(stats.items()), flush=True)
    print("long", long, actual, flush=True)
    assert (long, actual) == (5, 225)


from itertools import permutations


def qcode(t, q):
    return id_by_name[name(rename(prune(t, q), dict(zip(q, range(4)))))]


def match():
    for i, (t, u, A, B, p) in enumerate(corr):
        for X in (A, B):
            for j, (v, w, D, E, q) in enumerate(corr):
                if i > j:
                    continue
                for Y in (D, E):
                    for l, r in ((v, w), (w, v)):
                        for P in permutations(X):
                            d = dict(zip(Y, P))
                            d.update(zip(set(range(8)) - Y, range(8, 12)))
                            if name(prune(t, X)) != name(
                                rename(prune(l, Y), d)
                            ) or name(prune(u, X)) != name(rename(prune(r, Y), d)):
                                continue
                            yield i, j, t, u, X, rename(l, d), rename(r, d)


def merge(t, l, X):
    states = [t]
    for j in range(8, 12):
        S = X | set(range(8, j + 1))
        goal = name(prune(l, S))
        states = [v for a in states for v in insert(a, j) if name(prune(v, S)) == goal]
    return states


def filter8(left, right, B):
    L, R = [np.array([clusters(prune(x, B)) for x in side]) for side in [left, right]]
    z = np.ones((len(L), len(R)), bool)
    for v in B:
        need = set(range(8, 12)) if v < 8 else B - set(range(8, 12))
        opts = [np.ones_like(z) for e in combinations(sorted(need), 2)]
        for q in combinations(sorted(B - {v}), 4):
            i, j = np.ix_(codes(L, q), codes(R, q))
            M = {(q[a], q[b]): bit for (a, b), bit in I4.items()}
            for e, s in zip(combinations(sorted(need), 2), opts):
                s &= ok[M.get(e, 0), i, j].astype(bool)
            if not any(r.any() for r in opts):
                return []
        z &= np.logical_or.reduce(opts)
        if not z.any():
            return []
    return [(left[i], right[j]) for i, j in zip(*np.nonzero(z))]


def all12():
    K = set(range(12))
    for i, j, t, u, X, l, r in match():
        L, R = merge(t, l, X), merge(u, r, X)
        for a, b in filter8(L, R, K - X):
            yield i, j, a, b, X


def criteria(t, u, X):
    blocks = [X, set(range(8)) - X, set(range(8, 12))]
    Q = []
    for q in combinations(range(12), 4):
        i, j = qcode(t, q), qcode(u, q)
        M = {(q[a], q[b]): bit for (a, b), bit in I4.items()}
        if (
            not ok[0, i, j]
            and max(len(set(q) & S) for S in blocks) < 4
            and sum(len(set(q) & S) >= 2 for S in blocks) < 2
        ):
            return []
        Q.append((q, i, j, M))
    Q.sort(key=lambda r: ok[0, r[1], r[2]])
    for v in [*range(12), None]:
        opts = list(
            product(*[combinations(sorted(S), 2) for S in blocks if v not in S])
        )
        for q, i, j, M in Q:
            if v not in q:
                opts = [p for p in opts if ok[sum(M.get(e, 0) for e in p), i, j]]
            if not opts:
                return ["higher"] if v is None else []
    return opts


def traits(O):
    links = []
    for i, j in combinations(range(3), 2):
        L = []
        for a in set(p[i] for p in O):
            for b in set(p[j] for p in O):
                for s in (0, 1):
                    if all(((p[i] == a) ^ (p[j] == b)) == s for p in O):
                        L.append((a, b, s))
        if L:
            links.append((i, j, L))
    return links


def rel(t, A, B):
    def f(x):
        if type(x) == int:
            return {x}
        v = f(x[0]) | f(x[1])
        if A <= v and not W:
            W.append(v)
        if B <= v and not Z:
            Z.append(v)
        return v

    W = []
    Z = []
    f(t)
    return 1 if W[0] > Z[0] else -1 if W[0] < Z[0] else 0


def bad_sets(t, u, n):
    return [
        set(q) for q in combinations(range(n), 4) if not ok[0, qcode(t, q), qcode(u, q)]
    ]


def family(t, u, n, O):
    A, _, _, B = extensions(t, u, n, list(map(frozenset, O)))
    return set(A + B)


def middle(t, u, n, O, tip1, tip2, middle):
    assert {p[0] for p in O} == {tip1, tip2, middle}
    a, b, c = [
        sum(1 << i for i, p in enumerate(O) if p[0] == v) for v in [tip1, tip2, middle]
    ]
    return all(not (z & a and z & b) or z & c for z in family(t, u, n, O))


def outer(t):
    x, y = t
    assert (type(x) == int) != (type(y) == int)
    return x if type(x) == int else y


def pairs8():
    corr = []
    mixed = 0
    for t, u in {key(t, u): (t, u) for t, u in cores(8)}.values():
        Q = bad_sets(t, u, 8)
        pack = [(X, Y) for X, Y in combinations(Q, 2) if not X & Y]
        assert len(pack) == 1 and len(Q) <= 3
        A, B = pack[0]
        if rel(t, A, B) < 0:
            A, B = B, A
        I = index(8)
        O = [
            tuple(
                next(e for e, b in I.items() if b & z and set(e) <= S) for S in [A, B]
            )
            for z in patterns(t, u, I)
            if z.bit_count() == 2
        ]
        L, R = map(set, zip(*O))
        if len(L) * len(R) == len(O):
            assert len(Q) == 2
            continue
        if len(Q) == 3:
            mixed += 1
        assert rel(t, A, B) == rel(u, A, B) == 1
        assert len(L) == 3 and len(R) in [2, 4]
        good = []
        for a, b, v in product(L, R, range(2)):
            if {(x, y) for x, y in product(L, R) if ((x == a) ^ (y == b)) == v} != set(
                O
            ):
                continue
            if len(R) == 4 and b != tuple(
                sorted([outer(prune(t, B)), outer(prune(u, B))])
            ):
                continue
            if any(middle(t, u, 8, O, a, k, j) for k, j in permutations(L - {a})):
                good.append((a, b, v))
        assert good
        corr.append((t, u, A, B, O))
    assert len(corr) == 5 and mixed == 3
    return corr


def links():
    global corr
    corr = pairs8()
    assert len(list(match())) == 106
    count = Counter()
    total = 0
    for i, j, t, u, X in all12():
        total += 1
        O = criteria(t, u, X)
        if not O:
            continue
        assert O != ["higher"]
        Bs = [X, set(range(8)) - X, set(range(8, 12))]
        M = [q for q in bad_sets(t, u, 12) if q not in Bs]
        assert all(not a & b for a, b in combinations(M, 2))
        signs = sorted(rel(t, X, B) for B in Bs[1:])
        if len(M) == 2:
            assert signs == [-1, 1]
        L = traits(O)
        count[len(M), len(L)] += 1
        if len(L) < 2:
            continue
        assert len(L) == 2 and signs == [-1, 1]
        assert {tuple(pair[:2]) for pair in L} == {(0, 1), (0, 2)}
        (a,), (b,) = [tuple(set(k[0] for k in R)) for i, j, R in L]
        assert not set(a) & set(b)
        (c,) = {p[0] for p in O} - {a, b}
        assert middle(t, u, 12, O, a, b, c)
    print("triples", total, sorted(count.items()), flush=True)
    assert total == 465 and sum(count.values()) == 72


def deletion_example():
    t = ((((0, 4), (3, 5)), 2), 1)
    u = (((0, 1), (3, 5)), (2, 4))
    I = index(6)
    assert min(map(int.bit_count, patterns(t, u, I))) == 2
    assert len(bad_sets(t, u, 6)) == 2
    values = []
    for a in range(6):
        S = set(range(6)) - {a}
        values.append(min(map(int.bit_count, patterns(prune(t, S), prune(u, S), I))))
    assert values == [0, 0, 1, 1, 0, 1]
    print("deletion", values)


deletion_example()
private()
rank_and_extension()
links()
print("All checks passed.")
