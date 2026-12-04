#include "tables.hpp"
#include <omp.h>
#include <random>
using Big = __uint128_t;
int highest(Big x) { return (x >> 64) ? 64 + hi(U(x >> 64)) : hi(U(x)); }
struct Basis {
  Big row[128]{}, first = 0;
  int rank = 0;
  void take(Big x) {
    assert(x);
    if (!first) {
      first = x;
      return;
    }
    x ^= first;
    while (x) {
      int i = highest(x);
      if (row[i])
        x ^= row[i];
      else {
        row[i] = x;
        rank++;
        break;
      }
    }
  }
};
vector<U> fours(const State &z) {
  U col[64];
  U t = z.reduce(z.pairs, col);
  vector<U> out;
  unordered_multimap<U, U> prev;
  for (U a = z.pairs; a; a &= a - 1) {
    for (U b = a & (a - 1); b; b &= b - 1) {
      auto r = prev.equal_range(t ^ col[bit(a)] ^ col[bit(b)]);
      for (auto j = r.first; j != r.second; j++)
        out.push_back(j->second | low(a) | low(b));
    }
    for (U b = z.pairs; b & (low(a) - 1); b &= b - 1)
      prev.emplace(col[bit(a)] ^ col[bit(b)], low(a) | low(b));
  }
  return out;
}
// Eliminate spin variables on a full extension. Rows are bitsets of pairs.
struct System {
  Big row[128]{}, target = 0, col[128]{};
  int n;
  System(Aug a, Aug b, int m) : n(m) {
    int u[16][16]{}, v[16][16]{}, p[16]{}, q[16]{};
    auto matrix = [](Aug &h, int (&lca)[16][16], int *pos) {
      int k = 0;
      auto dfs = [&](auto &&self, int x) -> int {
        if (x < h.n || (x >= 2 * h.n - 1 && (x - (2 * h.n - 1)) % 2 == 0)) {
          int y = x < h.n ? x : h.n + (x - (2 * h.n - 1)) / 2;
          pos[y] = k++;
          return 1 << y;
        }
        int a = self(self, h.l[x]), b = self(self, h.r[x]);
        for (int i = a; i; i &= i - 1)
          for (int j = b; j; j &= j - 1)
            lca[min(bit(i), bit(j))][max(bit(i), bit(j))] = x;
        return a | b;
      };
      dfs(dfs, h.root);
    };
    matrix(a, u, p);
    matrix(b, v, q);
    Big R[64]{};
    for (int j = 1; j < n; j++)
      for (int i = 0; i < j; i++) {
        Big x = Big(1) << ix(i, j);
        R[u[i][j]] |= x;
        R[32 + v[i][j]] |= x;
        if ((p[i] < p[j]) != (q[i] < q[j]))
          target |= x;
      }
    for (Big x : R)
      while (x) {
        int i = highest(x);
        if (row[i])
          x ^= row[i];
        else {
          row[i] = x;
          break;
        }
      }
    for (int i = 0; i < n * (n - 1) / 2; i++) {
      Big e = Big(1) << i;
      if (!row[i])
        col[i] = e;
      else
        for (Big x = row[i] ^ e; x; x ^= Big(1) << highest(x))
          col[i] ^= col[highest(x)];
    }
    Big z = target;
    target = 0;
    while (z) {
      target ^= col[highest(z)];
      z ^= Big(1) << highest(z);
    }
  }
  Big residual(U z) {
    Big w = target;
    for (; z; z &= z - 1)
      w ^= col[bit(z)];
    return w;
  }
  int dim(const Instance &H, const vector<U> &F) {
    Basis B;
    for (U x : H.O) {
      Big z = residual(x);
      if (!z)
        return -2;
      for (int i = H.n * (H.n - 1) / 2; i < n * (n - 1) / 2; i++)
        if (col[i] == z)
          B.take(Big(x) | (Big(1) << i));
    }
    for (U x : F)
      if (!residual(x))
        B.take(x);
    return B.first ? B.rank : -1;
  }
};
int main(int argc, char **argv) {
  int threads = argc > 1 ? atoi(argv[1]) : 4,
      reps = argc > 2 ? atoi(argv[2]) : 0;
  vector<string> lines;
  string line;
  while (getline(cin, line))
    if (!line.empty())
      lines.push_back(line);
  map<int, long long> hist;
  map<int, int> loss;
#pragma omp parallel for schedule(dynamic) num_threads(threads)
  for (int k = 0; k < (int)lines.size(); k++) {
    Instance H(lines[k]);
    Tree t(H.n, H.a), u(H.n, H.b);
    State z = initial(t, u);
    auto F = fours(z);
    Basis B;
    for (U x : H.O)
      B.take(x);
    for (U x : F)
      B.take(x);
    U cols[64];
    z.reduce(z.pairs, cols);
    Basis normal;
    int r = 0;
    for (U p = z.pairs; p; p &= p - 1)
      if (cols[bit(p)] == low(p))
        r++;
    int d = pc(z.pairs) - r - B.rank;
    assert(d >= 0);
    map<int, long long> C;
    auto check = [&](Aug a, Aug b, int n) {
      System S(a, b, n);
      int v = S.dim(H, F);
      C[v]++;
      if (v > 12) {
        cerr << "counterexample at line " << k << "\n";
        abort();
      }
    };
    if (!reps)
      for (int i = 0; i < t.nodes; i++)
        for (int j = 0; j < u.nodes; j++) {
          Aug a(t), b(u);
          a.attach(i);
          b.attach(j);
          check(a, b, H.n + 1);
        }
    else {
      mt19937 rng(773 + k);
      for (int l = 0; l < reps; l++) {
        Aug a(t), b(u);
        int extra = 2 + int(rng() % 3);
        extra = min(extra, 16 - H.n);
        for (int j = 0; j < extra; j++) {
          a.attach(rng() % a.nodes);
          b.attach(rng() % b.nodes);
        }
        check(a, b, H.n + extra);
      }
    }
#pragma omp critical
    {
      for (auto [i, j] : C)
        hist[i] += j;
      if (!loss.count(H.n) || loss[H.n] > d)
        loss[H.n] = d;
    }
  }
  for (auto [i, j] : hist)
    cout << i << " " << j << "\n";
  for (auto [i, j] : loss)
    cout << "minimum loss at " << i << " = " << j << "\n";
}
