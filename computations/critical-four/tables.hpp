#pragma once
#include "trees.hpp"
#include <map>
#include <set>
#include <unordered_map>
using Byte = unsigned char;
int ok4[81][81];
U all4[81][81];
void init4() {
  // A code records the outgroup (0,1,2) of triples 012,013,023,123.
  V orders4[81];
  for (int h = 0; h < 81; h++) {
    array<int, 4> p = {0, 1, 2, 3};
    do {
      int inv = 0, g = h;
      bool good = true;
      for (int j = 0; j < 4; j++)
        for (int i = 0; i < j; i++) {
          if (p[i] > p[j])
            inv |= 1 << ix(i, j);
          for (int k = j + 1; k < 4; k++, g /= 3) {
            int v = p[i] + p[j] + p[k] - min({p[i], p[j], p[k]}) -
                    max({p[i], p[j], p[k]});
            if (v == p[array<int, 3>{i, j, k}[g % 3]])
              good = false;
          }
        }
      if (good)
        orders4[h].push_back(inv);
    } while (next_permutation(p.begin(), p.end()));
  }
  for (int a = 0; a < 81; a++)
    for (int b = 0; b < 81; b++)
      for (int x : orders4[a])
        for (int y : orders4[b]) {
          all4[a][b] |= U(1) << (x ^ y);
          if ((x ^ y) < 8)
            ok4[a][b] |= 1 << (x ^ y);
        }
}
struct Aug {
  int n, root, nodes, l[32]{}, r[32]{}, pa[32]{}, depth[16][16]{};
  Aug(const Tree &t) : n(t.n), root(t.root), nodes(t.nodes) {
    copy(t.l, t.l + 32, l);
    copy(t.r, t.r + 32, r);
    copy(t.pa, t.pa + 32, pa);
  }
  // Added leaf positions follow old tree nodes. Internal nodes start at n as
  // before.
  int attach(int x) {
    int y = nodes++, z = nodes++;
    l[z] = x;
    r[z] = y;
    if (x == root)
      root = z;
    else {
      int p = pa[x];
      (l[p] == x ? l[p] : r[p]) = z;
      pa[z] = p;
    }
    pa[x] = pa[y] = z;
    return y;
  }
  int fill(int x, int d = 1) {
    if (x < n)
      return 1 << x;
    if (x >= 2 * n - 1 && (x - (2 * n - 1)) % 2 == 0)
      return 1 << (n + (x - (2 * n - 1)) / 2);
    int a = fill(l[x], d + 1), b = fill(r[x], d + 1);
    for (int p = a; p; p &= p - 1)
      for (int q = b; q; q &= q - 1)
        depth[bit(p)][bit(q)] = depth[bit(q)][bit(p)] = d;
    return a | b;
  }
  int out(int a, int b, int c) const {
    int i = depth[b][c], j = depth[a][c], k = depth[a][b];
    return i > j && i > k ? 0 : j > k ? 1 : 2;
  }
  Byte code(int a, int b, int c, int d) const {
    return out(a, b, c) + 3 * out(a, b, d) + 9 * out(a, c, d) +
           27 * out(b, c, d);
  }
};
struct Plates {
  int n, f;
  vector<array<Byte, 165>> one;
  vector<array<Byte, 55>> two;
  V px, py;
  explicit Plates(const Tree &t)
      : n(t.n), f(t.nodes), one(f), two(f * (f + 2)) {
    for (int i = 0; i < f; i++) {
      Aug a(t);
      a.attach(i);
      a.fill(a.root);
      int h = 0;
      for (int k = 2; k < n; k++)
        for (int j = 1; j < k; j++)
          for (int q = 0; q < j; q++)
            one[i][h++] = a.code(q, j, k, n);
      for (int j = 0; j < f + 2; j++) {
        Aug b(a);
        b.attach(j);
        b.fill(b.root);
        for (int p = 1; p < n; p++)
          for (int q = 0; q < p; q++)
            two[i * (f + 2) + j][ix(q, p)] = b.code(q, p, n, n + 1);
        px.push_back(i);
        py.push_back(j < f ? j : i);
      }
    }
  }
};
struct Instance {
  int n;
  string a, b;
  vector<U> O;
  explicit Instance(const string &line) {
    istringstream in(line);
    int k;
    in >> n >> a >> b >> k;
    assert(in && k > 0 && k <= 64);
    O.resize(k);
    for (U &v : O)
      in >> v;
    assert(in);
  }
};
struct Tables {
  int n, f, M;
  U full;
  vector<U> A, J; // exact one-leaf mask and union of possible pair masks
  vector<array<U, 9>> B;
  vector<int> nb;
  vector<array<int, 9>> ids;
  U coord[55]{};
  Tables(const Instance &H, bool exact = false)
      : n(H.n), f(2 * n - 1), M(f * f), full(~U(0) >> (64 - H.O.size())),
        A(M, full), J(M * M), B(M * M), nb(M * M), ids(exact ? M * M : 0) {
    Tree t(n, H.a), u(n, H.b);
    Plates L(t), R(u);
    for (int j = 0; j < (int)H.O.size(); j++)
      for (U p = H.O[j]; p; p &= p - 1)
        coord[bit(p)] |= U(1) << j;
    int h = 0;
    for (int k = 2; k < n; k++)
      for (int j = 1; j < k; j++)
        for (int i = 0; i < j; i++, h++) {
          U w[3] = {coord[ix(i, j)], coord[ix(i, k)], coord[ix(j, k)]};
          U allow[256];
          allow[0] = 0;
          U z[8];
          for (int p = 0; p < 8; p++) {
            z[p] = full;
            for (int q = 0; q < 3; q++)
              z[p] &= p >> q & 1 ? w[q] : ~w[q];
          }
          for (int p = 1; p < 256; p++)
            allow[p] = allow[p & (p - 1)] | z[bit(p)];
          for (int x = 0; x < f; x++)
            for (int y = 0; y < f; y++)
              A[x * f + y] &= allow[ok4[L.one[x][h]][R.one[y][h]]];
        }
    int g = f * (f + 2);
    for (int i = 0; i < g; i++)
      for (int j = 0; j < g; j++) {
        int x = L.px[i] * f + R.px[j], y = L.py[i] * f + R.py[j];
        U z = A[x] & A[y];
        if (!exact && (!z || x > y))
          continue;
        for (int k = 0; k < n * (n - 1) / 2 && z; k++) {
          int p = ok4[L.two[i][k]][R.two[j][k]];
          if (!(p & 1))
            z &= coord[k];
          if (!(p & 2))
            z &= ~coord[k];
        }
        int h = x * M + y;
        J[h] |= z;
        if (exact) {
          ids[h][nb[h]] = i * g + j;
          B[h][nb[h]++] = z;
        } else if (z) {
          int k = 0;
          while (k < nb[h] && B[h][k] != z)
            k++;
          if (k == nb[h])
            B[h][nb[h]++] = z;
        }
      }
    if (!exact)
      for (int x = 0; x < M; x++)
        for (int y = 0; y < x; y++)
          J[x * M + y] = J[y * M + x];
  }
};
