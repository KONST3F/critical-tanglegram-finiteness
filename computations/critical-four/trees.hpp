#pragma once
#ifdef NDEBUG
#error "The verification programs require assertions."
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
using V = vector<int>;
constexpr int N = 11;
inline int bit(U a) { return __builtin_ctzll(a); }
inline int hi(U a) { return 63 - __builtin_clzll(a); }
inline int pc(U a) { return __builtin_popcountll(a); }
inline U low(U a) { return a & -a; }
inline int ix(int a, int b) {
  if (a > b)
    swap(a, b);
  return b * (b - 1) / 2 + a;
}
inline U e(int a, int b) { return U(1) << ix(a, b); }
struct Tree {
  int n = 0, nodes = 0, root = 0;
  int l[32]{}, r[32]{}, mask[32]{}, pa[32]{}, anc[16][16]{}, pos[16]{};
  string shape[32];
  int read(const string &s, int &i, int &next) {
    if (s[i] == '(') {
      i++;
      int a = read(s, i, next);
      if (s[i] == ',')
        i++;
      int b = read(s, i, next);
      assert(s[i] == ')');
      i++;
      int x = nodes++;
      l[x] = a;
      r[x] = b;
      pa[a] = pa[b] = x;
      mask[x] = mask[a] | mask[b];
      shape[x] = "(" + shape[a] + shape[b] + ")";
      for (int p = mask[a]; p; p &= p - 1)
        for (int q = mask[b]; q; q &= q - 1)
          anc[bit(p)][bit(q)] = anc[bit(q)][bit(p)] = x;
      return x;
    }
    int a = 0;
    if (s[i] == '.') {
      i++;
      a = next;
    } else
      while (isdigit(s[i]))
        a = a * 10 + s[i++] - '0';
    pos[a] = next++;
    mask[a] = 1 << a;
    shape[a] = ".";
    return a;
  }
  Tree() = default;
  Tree(int size, const string &s) : n(size), nodes(size) {
    int i = 0, k = 0;
    root = read(s, i, k);
    assert(k == n && nodes == 2 * n - 1 && i == (int)s.size());
  }
  string named(int x, const V &names) const {
    if (x < n)
      return to_string(names[x]);
    return "(" + named(l[x], names) + "," + named(r[x], names) + ")";
  }
  // A representative of every orbit of unused leaves under the pointwise
  // stabilizer.
  int avail(int x, int used) const {
    if (x < n)
      return mask[x] & ~used;
    if (!(mask[x] & used) && shape[l[x]] == shape[r[x]])
      return avail(l[x], used);
    return avail(l[x], used) | avail(r[x], used);
  }
};
struct State {
  U rows[32]{}, b = 0, pairs = 0;
  // Reduce modulo rows. rem[i] is the normal form of the i-th unit vector.
  U reduce(U keep, U *rem) const {
    U pivot[64]{};
    for (int i = 0; i < 32; i++) {
      U z = rows[i] & keep;
      while (z) {
        int j = hi(z);
        if (!pivot[j]) {
          pivot[j] = z;
          break;
        }
        z ^= pivot[j];
      }
    }
    U target = 0;
    for (U a = keep; a; a &= a - 1) {
      int j = bit(a);
      U x = low(a);
      if (pivot[j]) {
        x = 0;
        for (U y = pivot[j] ^ low(a); y; y &= y - 1)
          x ^= rem[bit(y)];
      }
      rem[j] = x;
      if (b & low(a))
        target ^= x;
    }
    return target;
  }
  bool cheap(U keep, int p) const {
    U col[64];
    U t = reduce(keep, col);
    if (!t)
      return true;
    U maybe = 0;
    for (U a = keep; a; a &= a - 1) {
      U z = col[bit(a)];
      if (z == t)
        return true;
      if (z & low(t))
        maybe |= low(a);
    }
    if (p < 2)
      return false;
    for (U a = maybe; a; a &= a - 1) {
      U v = t ^ col[bit(a)];
      for (U h = keep ^ maybe; h; h &= h - 1)
        if (col[bit(h)] == v)
          return true;
    }
    return false;
  }
  vector<U> triples() const {
    U col[64];
    U t = reduce(pairs, col);
    vector<U> out;
    for (U a = pairs; a; a &= a - 1)
      for (U h = a & (a - 1); h; h &= h - 1) {
        U z = t ^ col[bit(a)] ^ col[bit(h)];
        for (U w = h & (h - 1); w; w &= w - 1)
          if (col[bit(w)] == z)
            out.push_back(low(a) | low(h) | low(w));
      }
    return out;
  }
};
inline void add(State &z, const Tree &T, const Tree &R, const int *a,
                const int *b, int k) {
  for (int j = 0; j < k; j++) {
    U w = e(j, k);
    z.pairs |= w;
    z.rows[T.anc[a[j]][a[k]] - T.n] |= w;
    z.rows[16 + R.anc[b[j]][b[k]] - R.n] |= w;
    if ((T.pos[a[j]] < T.pos[a[k]]) != (R.pos[b[j]] < R.pos[b[k]]))
      z.b |= w;
  }
}
inline State initial(const Tree &T, const Tree &R) {
  State z;
  int a[16];
  iota(a, a + 16, 0);
  for (int j = 1; j < T.n; j++)
    add(z, T, R, a, a, j);
  return z;
}
inline U inside(int S) {
  U z = 0;
  for (int a = S; a; a &= a - 1)
    for (int b = a & (a - 1); b; b &= b - 1)
      z |= e(bit(a), bit(b));
  return z;
}
