from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
import numpy as np

if not __debug__:
    raise RuntimeError("Run Python without -O")
CROSS_CHECK = True

# A leaf is an integer. A pair is a binary node.
def insert(t, v):
    yield (t, v)                         # new root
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
    return [z for t in trees(n-1) for z in insert(t, n-1)]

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
            yield u+v
        if y <= x:
            yield v+u

def key(T, U):
    # Equal keys imply equivalence by an explicit relabelling and possibly a swap.
    def one(a, b):
        for order in orders(a, True):
            d = {w:i for i,w in enumerate(order)}
            yield name(rename(a,d)), name(rename(b,d))
    return min(min(one(T,U)), min(one(U,T)))

def index(n):
    return {e:1<<i for i,e in enumerate(combinations(range(n),2))}

def patterns(t, u, I):
    def signs(a):
        return [sum(I[y,x] for x,y in combinations(o,2) if x>y) for o in orders(a)]
    return {x ^ y for x,y in product(signs(t), signs(u))}

def clusters(t):
    out = []
    def visit(a):
        if isinstance(a,int):
            return 1 << a
        z = visit(a[0]) | visit(a[1])
        out.append(z)
        return z
    visit(t)
    return out

def codes(C, Q):
    # For each of the four triples, encode its cherry by the omitted leaf.
    out = np.zeros(len(C), dtype=np.int32)
    for a,b,c in combinations(Q,3):
        m = (1<<a) | (1<<b) | (1<<c)
        z = C & m
        out = 3*out + (z==(m^(1<<a))).any(axis=1) + 2*(z==(m^(1<<b))).any(axis=1)
    return out

F = trees(4)
assert len(F) == 15
I4 = index(4)
ids = codes(np.array([clusters(t) for t in F]), range(4)).tolist()
assert len(set(ids)) == 15
id_by_name = dict(zip(map(name,F),ids))
ok = np.zeros((64,81,81),dtype=np.int32)
for t,x in zip(F,ids):
    for u,y in zip(F,ids):
        for e in patterns(t,u,I4):
            ok[e,x,y] = 1

assert np.all(ok[[0,1,2,4,8,16,32]][:,ids][:,:,ids].any(axis=0))

def pack(bits):
    return int.from_bytes(np.packbits(bits,bitorder="little").tobytes(),"little")

def cores(m):
    if m == 4:
        for t,u in product(F,repeat=2):
            if 0 not in patterns(t,u,I4):
                yield t,u
        return
    right = trees(m)
    assert len(right) == {5:105,6:945,7:10395,8:135135}[m]
    full = (1<<len(right))-1
    L = set(range(m))
    C = np.array([clusters(t) for t in right],dtype=np.uint16)
    groups = {}
    for Q in combinations(range(m),4):
        v = codes(C,Q)
        groups[Q] = {c:pack(v==c) for c in ids}
        assert sum(g.bit_count() for g in groups[Q].values()) == len(right)
    for t in {name(a,False):a for a in right}.values():
        checks = {}
        for Q,G in groups.items():
            d = dict(zip(Q,range(4)))
            x = id_by_name[name(rename(prune(t,Q),d))]
            local = {None:0}
            local.update({(Q[a],Q[b]):v for (a,b),v in I4.items()})
            checks[Q] = {e:sum(h for y,h in G.items() if ok[v,x,y])
                         for e,v in local.items()}
        def cheap(S):
            # Bit j means that restriction to S has cost at most one.
            rows = [r for Q,r in checks.items() if set(Q)<=S]
            result = 0
            for e in [None,*combinations(sorted(S),2)]:
                bits = full
                for r in rows:
                    bits &= r.get(e,r[None])
                result |= bits
            return result
        bits = full ^ cheap(L)
        for a in range(m):
            bits &= cheap(L-{a})
            if not bits:
                break
        while bits:
            low = bits & -bits
            yield t,right[low.bit_length()-1]
            bits ^= low

def quartet_masks(X,Y,O,quads):
    # X,Y are arrays of cluster bitsets. The grid ranges over all tree pairs.
    v = np.full((len(X),len(Y)),(1<<len(O))-1,dtype=np.int32)
    for Q in quads:
        signature = defaultdict(int)
        for j,P in enumerate(O):
            bits = sum(h for (a,b),h in I4.items() if (Q[a],Q[b]) in P)
            signature[bits] |= 1<<j
        table = sum(mask*ok[k] for k,mask in signature.items())
        v &= table[np.ix_(codes(X,Q),codes(Y,Q))]
    return v.ravel()
def direct(LL,RR,n,O):
    # Independent check. Solve the complete set of pair equations by parity
    # union-find. Each bit corresponds to one candidate in O.
    K = (1<<len(O))-1
    def info(t):
        nodes = {}
        splits = []
        def visit(a):
            if isinstance(a,int):
                return [a]
            left,right = map(visit,a)
            h = len(splits)
            splits.append(h)
            for x in left:
                for y in right:
                    nodes[min(x,y),max(x,y)] = h + (32 if x>y else 0)
            return left+right
        visit(t)
        return [nodes[e] for e in combinations(range(n),2)]
    P = np.array(list(map(info,LL)),np.int32).T
    Q = np.array(list(map(info,RR)),np.int32).T
    N = len(LL)*len(RR)
    J = np.arange(N)
    out = np.full(N,K,np.int32)
    parent = np.repeat(np.arange(2*n-2,dtype=np.int32)[:,None],N,axis=1)
    val = np.zeros_like(parent)
    def root(x):
        v = val[x,J]
        y = parent[x,J]
        while not np.array_equal(x,y):
            x = y
            v ^= val[x,J]
            y = parent[x,J]
        return y,v
    for e,l,r in zip(combinations(range(n),2),P,Q):
        a = np.repeat(l,len(RR))
        b = np.tile(r,len(LL))
        u,x = root(a%32)
        v,y = root(b%32+n-1)
        d = x ^ y ^ (((a^b)>>5)*K) ^ sum(1<<i for i,E in enumerate(O) if e in E)
        same = (u==v)
        out[same] &= ~d[same]
        hi,lo = np.maximum(u,v),np.minimum(u,v)
        val[hi,J] = np.where(same,0,d)
        parent[hi,J] = lo
    return out

def extensions(t,u,m,O):
    x,y = m,m+1
    def sides(a):
        one = list(insert(a,x))
        two = [z for b in one for z in insert(b,y)]
        ids1 = {name(b):j for j,b in enumerate(one)}
        assert len(ids1)==2*m-1
        assert len(set(map(name,two)))==(2*m-1)*(2*m+1)
        def type_of(b,v):
            S = set(range(m)) | {v}
            d = {i:i if i<m else x for i in S}
            return ids1[name(rename(prune(b,S),d))]
        return one,two,[[type_of(b,v) for b in two] for v in (x,y)]
    L,LL,li = sides(t)
    R,RR,ri = sides(u)
    ix,iy = [np.array([i*len(R)+j for i,j in product(l,r)])
             for l,r in zip(li,ri)]
    def arr(trees):
        return np.array([clusters(z) for z in trees],np.uint16)
    A = quartet_masks(arr(L),arr(R),O,(s+(x,) for s in combinations(range(m),3)))
    B = quartet_masks(arr(LL),arr(RR),O,(s+(x,y) for s in combinations(range(m),2)))
    B &= A[ix]&A[iy]
    if CROSS_CHECK:
        assert np.array_equal(A,direct(L,R,m+1,O))
        assert np.array_equal(B,direct(LL,RR,m+2,O))
    return A.tolist(),ix.tolist(),iy.tolist(),B.tolist()

def reject(A,ix,iy,B,K,b):
    modes = defaultdict(set)
    joint = defaultdict(int)
    for i,a in enumerate(A):
        modes[a].add((i,))
    for x,y,v in zip(ix,iy,B):
        joint[x,y] |= v
        if v != (A[x]&A[y]):
            modes[v].add(tuple(sorted((x,y))))
    assert all(joint[x,y]==joint[y,x] for x,y in list(joint))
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
        if not all(meet(M-{a}) & ~a for a in M):
            return
        left = meet(M)
        if not left:
            yield M
            return
        bit = left & -left
        for a in modes:
            if (a & bit)==0:
                yield from covers(M|{a})

    # Assign each endpoint to a previous vertex of the same type or a fresh
    # vertex. Endpoints of a single two-leaf test must be distinct.
    def assignments(types,positions):
        if not positions:
            yield types,[]
            return
        x,*rest = positions
        for i in [j for j,t in enumerate(types) if t==x]+[len(types)]:
            T = types if i<len(types) else types+[x]
            for W,p in assignments(T,rest):
                if i not in p:
                    yield W,[i]+p

    def possible_after_each_deletion(V,blocks):
        for t in range(len(V)):
            alive = meet(a for a,I in blocks if t not in I)
            other = V[:t]+V[t+1:]
            for x in other:
                alive &= A[x]
            for x,y in combinations(other,2):
                alive &= joint[x,y]
            if not alive:
                return False
        return True

    weights = {a:max(map(len,D)) for a,D in modes.items()}
    def place(V,blocks,tail,slots):
        if len(V)+slots<=b:
            return
        if not tail:
            raise AssertionError(("Unresolved candidate",V,blocks))
        a = tail[0]
        left = slots-weights[a]
        for P in modes[a]:
            if len(V)+len(P)+left<=b:
                continue
            for W,I in assignments(V,P):
                H = blocks+[(a,I)]
                if possible_after_each_deletion(W,H):
                    place(W,H,tail[1:],left)

    count = large = top = 0
    for M in covers(frozenset()):
        count += 1
        w = sum(weights[a] for a in M)
        top = max(top,w)
        if w>b:
            large += 1
            place([],[],sorted(M,key=lambda a:len(modes[a])),w)
    return count,large,top

for m in range(4,9):
    r = 2 if m==4 else 3
    reps = {}
    for t,u in cores(m):
        reps.setdefault(key(t,u),(t,u))
    stats = []
    I = index(m)
    for t,u in reps.values():
        Z = patterns(t,u,I)
        assert min(map(int.bit_count,Z))>=r-1
        O = [frozenset(e for e,i in I.items() if i&z)
             for z in sorted(Z) if z.bit_count()==r-1]
        if not O:
            continue
        assert len(O)<=30
        data = extensions(t,u,m,O)
        stats.append(reject(*data,(1<<len(O))-1,4*r-m))
    a,b,c = zip(*stats)
    print(m,len(reps),len(stats),sum(a),sum(b),max(c),flush=True)
print("No unresolved candidate.")
