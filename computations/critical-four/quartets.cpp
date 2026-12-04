#include "canonical.hpp"
#include "tables.hpp"
#include <bitset>
#include <omp.h>
bool component_only = false;
using Quad = array<int, 4>;
int mask(Quad q) {
  return (1 << q[0]) | (1 << q[1]) | (1 << q[2]) | (1 << q[3]);
}
vector<Quad> quads(int n) {
  vector<Quad> out;
  for (int d = 3; d < n; d++)
    for (int c = 2; c < d; c++)
      for (int b = 1; b < c; b++)
        for (int a = 0; a < b; a++)
          out.push_back({a, b, c, d});
  return out;
}
U allowed(const Aug &a, const Aug &b, Quad q) {
  auto [i, j, k, l] = q;
  return all4[a.code(i, j, k, l)][b.code(i, j, k, l)];
}
string named(const Aug &a, int x) {
  if (x < a.n)
    return to_string(x);
  if (x >= 2 * a.n - 1 && (x - (2 * a.n - 1)) % 2 == 0)
    return to_string(a.n + (x - (2 * a.n - 1)) / 2);
  return "(" + named(a, a.l[x]) + "," + named(a, a.r[x]) + ")";
}
using Pair = pair<string, string>;
vector<map<string, Pair>> pending(16);
void enqueue(int n, const string &s, const string &r) {
  Tree a(n, s), b(n, r);
  string id = min(key(a, b), key(b, a));
  pending[n].emplace(id, Pair{s, r});
}
struct Family {
  int n;
  Tree t, u;
  Aug a, b;
  vector<Quad> qs, bad;
  Family(int m, Pair p)
      : n(m), t(n, p.first), u(n, p.second), a(t), b(u), qs(quads(n)) {
    a.fill(a.root);
    b.fill(b.root);
    for (auto q : qs)
      if (!(allowed(a, b, q) & 1))
        bad.push_back(q);
  }
  vector<vector<Quad>> components() {
    auto todo = bad;
    vector<vector<Quad>> out;
    while (todo.size()) {
      vector<Quad> C = {todo.back()};
      todo.pop_back();
      int seen = 0;
      for (int i = 0; i < (int)C.size(); i++) {
        int h = mask(C[i]);
        seen |= h;
        for (int j = int(todo.size()) - 1; j >= 0; j--)
          if (pc(mask(todo[j]) & h) >= 2) {
            C.push_back(todo[j]);
            todo.erase(todo.begin() + j);
          }
      }
      if (seen == (1 << n) - 1)
        out.push_back(C);
    }
    return out;
  }
};
struct Grids {
  int n, f, g;
  vector<Aug> A, B;
  V x, y;
  vector<vector<Byte>> one, two;
  Grids(const Tree &t)
      : n(t.n), f(2 * n - 1), g(f * (f + 2)), one(n * (n - 1) * (n - 2) / 6),
        two(n * (n - 1) / 2) {
    for (int i = 0; i < f; i++) {
      Aug a(t);
      a.attach(i);
      a.fill(a.root);
      A.push_back(a);
      int h = 0;
      for (int k = 2; k < n; k++)
        for (int j = 1; j < k; j++)
          for (int p = 0; p < j; p++)
            one[h++].push_back(a.code(p, j, k, n));
      for (int j = 0; j < f + 2; j++) {
        Aug b = a;
        b.attach(j);
        b.fill(b.root);
        B.push_back(b);
        x.push_back(i);
        y.push_back(j < f ? j : i);
        for (int p = 1; p < n; p++)
          for (int k = 0; k < p; k++)
            two[ix(k, p)].push_back(b.code(k, p, n, n + 1));
      }
    }
  }
};
struct Support {
  int n;
  V idx, edges, adj;
  Support(int m, const vector<Quad> &C) : n(m), idx(n * (n - 1) / 2, -1) {
    for (int h = 0; h < (int)C.size(); h++)
      for (int j = 1; j < 4; j++)
        for (int i = 0; i < j; i++) {
          int k = ix(C[h][i], C[h][j]);
          if (idx[k] < 0) {
            idx[k] = edges.size();
            edges.push_back(k);
            adj.push_back(0);
          }
          adj[idx[k]] |= 1 << h;
        }
  }
  bool assigns(U p, int used = 0) const {
    if (!p)
      return true;
    for (int h = adj[bit(p)] & ~used; h; h &= h - 1)
      if (assigns(p & (p - 1), used | int(low(h))))
        return true;
    return false;
  }
};
struct Grow {
  Family &F;
  Grids L, R;
  explicit Grow(Family &f) : F(f), L(f.t), R(f.u) {}
  void run(const vector<Quad> &C, int K) {
    int n = F.n, f = L.f, g = L.g,
        budget = K - int(component_only ? C.size() : F.bad.size());
    if (budget <= 0)
      return;
    Support S(n, C);
    V cost(f * f);
    vector<bool> meet(f * f);
    int h = 0;
    for (int k = 2; k < n; k++)
      for (int j = 1; j < k; j++)
        for (int i = 0; i < j; i++, h++) {
          bool touch = S.idx[ix(i, j)] >= 0 || S.idx[ix(i, k)] >= 0 ||
                       S.idx[ix(j, k)] >= 0;
          for (int x = 0; x < f; x++)
            for (int y = 0; y < f; y++)
              if (!(ok4[L.one[h][x]][R.one[h][y]] & 1)) {
                if (touch || !component_only)
                  cost[x * f + y]++;
                if (touch)
                  meet[x * f + y] = true;
              }
        }
    for (int i = 0; i < f * f; i++)
      if (cost[i] <= budget && meet[i]) {
        auto &a = L.A[i / f];
        auto &b = R.A[i % f];
        enqueue(n + 1, named(a, a.root), named(b, b.root));
      }
    for (int i = 0; i < g; i++)
      for (int j = 0; j < g; j++) {
        int x = L.x[i] * f + R.x[j], y = L.y[i] * f + R.y[j];
        if (x > y)
          continue;
        int left = budget - cost[x] - cost[y];
        if (left < 1)
          continue;
        bool touch = false;
        for (int k : S.edges)
          if (!(ok4[L.two[k][i]][R.two[k][j]] & 1)) {
            touch = true;
            if (--left < 0)
              break;
          }
        if (!touch || left < 0)
          continue;
        if (!component_only)
          for (int k = 0; k < (int)S.idx.size(); k++)
            if (S.idx[k] < 0 && !(ok4[L.two[k][i]][R.two[k][j]] & 1))
              if (--left < 0)
                break;
        if (left >= 0) {
          auto &a = L.B[i];
          auto &b = R.B[j];
          enqueue(n + 2, named(a, a.root), named(b, b.root));
        }
      }
  }
};
struct Eq {
  U rhs;
  vector<pair<int, int>> bits;
};
vector<U> candidates(Family &F, const Support &S, int k) {
  vector<Eq> E;
  for (auto q : F.qs) {
    Eq r{allowed(F.a, F.b, q), {}};
    for (int j = 1; j < 4; j++)
      for (int i = 0; i < j; i++) {
        int h = S.idx[ix(q[i], q[j])];
        if (h >= 0)
          r.bits.emplace_back(h, ix(i, j));
      }
    if (!r.bits.empty())
      E.push_back(r);
  }
  // Each test keeps the local patterns still compatible with the assigned
  // prefix.
  U select[6]{};
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 64; j++)
      if (j >> i & 1)
        select[i] |= U(1) << j;
  vector<vector<pair<int, U>>> Q(S.edges.size());
  for (int j = 0; j < (int)E.size(); j++) {
    int present = 0;
    for (auto [h, b] : E[j].bits) {
      present |= 1 << b;
      Q[h].emplace_back(j, select[b]);
    }
    for (int i = 0; i < 6; i++)
      if (!(present >> i & 1))
        E[j].rhs &= ~select[i];
  }
  vector<U> O;
  auto dfs = [&](auto &&self, int h, U p) -> void {
    if (pc(p) > k)
      return;
    if (h == (int)Q.size()) {
      if (S.assigns(p))
        O.push_back(p);
      return;
    }
    for (int v = 0; v < 2; v++) {
      vector<U> save;
      bool pass = true;
      for (auto [j, b] : Q[h]) {
        save.push_back(E[j].rhs);
        E[j].rhs &= v ? b : ~b;
        if (!E[j].rhs) {
          pass = false;
          break;
        }
      }
      if (pass)
        self(self, h + 1, p | (U(v) << h));
      for (int i = 0; i < (int)save.size(); i++)
        E[Q[h][i].first].rhs = save[i];
    }
  };
  dfs(dfs, 0, 0);
  sort(O.begin(), O.end(),
       [](U a, U b) { return pc(a) != pc(b) ? pc(a) < pc(b) : a < b; });

  return O;
}
using Set = bitset<1024>;
struct Cliques {
  int m;
  vector<Set> G;
  vector<U> O, W;
  vector<vector<Byte>> P;
  Cliques(int m, const vector<U> &v)
      : m(m), G(m), O(v), W(m * m), P(m, vector<Byte>(v.size(), 1)) {}
  bool dfs(Set live, Set old, const V &chosen, U z) {
    Set both = live | old;
    if (both.none()) {
      for (int j = 0; j < (int)O.size(); j++)
        if (!(O[j] & z)) {
          bool ok = true;
          for (int x : chosen)
            if (!P[x][j]) {
              ok = false;
              break;
            }
          if (ok)
            return true;
        }
      return false;
    }
    int pivot = both._Find_first();
    auto count = (G[pivot] & live).count();
    for (int i = both._Find_next(pivot); i < m; i = both._Find_next(i)) {
      auto h = (G[i] & live).count();
      if (h > count) {
        count = h;
        pivot = i;
      }
    }
    Set D = live & ~G[pivot];
    for (int x = D._Find_first(); x < m; x = D._Find_next(x)) {
      U w = z | W[x * m + x];
      for (int y : chosen)
        w |= W[min(x, y) * m + max(x, y)];
      V next = chosen;
      next.push_back(x);
      if (!dfs(live & G[x], old & G[x], next, w))
        return false;
      live.reset(x);
      old.set(x);
    }
    return true;
  }
};
bool certify(Family &F, Grow &grid, const vector<Quad> &C) {
  Support S(F.n, C);
  auto O = candidates(F, S, C.size());
  if (O.empty())
    return false;
  int n = F.n, f = grid.L.f, g = grid.L.g, m = f * f;
  auto &L = grid.L;
  auto &R = grid.R;
  V valid(m, 1);
  Cliques H(m, O);
  vector<U> coord(n * (n - 1) / 2);
  for (int k : S.edges)
    coord[k] = U(1) << S.idx[k];
  int h = 0;
  for (int k = 2; k < n; k++)
    for (int j = 1; j < k; j++)
      for (int i = 0; i < j; i++, h++) {
        int a = ix(i, j), b = ix(i, k), c = ix(j, k);
        if (S.idx[a] < 0 && S.idx[b] < 0 && S.idx[c] < 0)
          continue;
        V bits;
        for (U z : O)
          bits.push_back((bool(z & coord[a])) + 2 * bool(z & coord[b]) +
                         4 * bool(z & coord[c]));
        for (int x = 0; x < f; x++)
          for (int y = 0; y < f; y++) {
            int p = ok4[L.one[h][x]][R.one[h][y]];
            if (!(p & 1))
              valid[x * f + y] = 0;
            if (valid[x * f + y] && p != 255)
              for (int w = 0; w < (int)O.size(); w++)
                if (!(p >> bits[w] & 1))
                  H.P[x * f + y][w] = 0;
          }
      }
  Set live;
  for (int x = 0; x < m; x++)
    if (valid[x])
      live.set(x);
  for (int i = 0; i < g; i++)
    for (int j = 0; j < g; j++) {
      int x = L.x[i] * f + R.x[j], y = L.y[i] * f + R.y[j];
      if (x > y || !valid[x] || !valid[y])
        continue;
      U z = 0;
      bool good = true;
      for (int k : S.edges) {
        int p = ok4[L.two[k][i]][R.two[k][j]];
        if (!(p & 1)) {
          good = false;
          break;
        }
        if (!(p & 2))
          z |= coord[k];
      }
      if (!good)
        continue;
      if (x == y)
        H.W[x * m + x] |= z;
      else {
        H.G[x].set(y);
        H.G[y].set(x);
        H.W[x * m + y] |= z;
      }
    }
  return H.dfs(live, {}, V{}, 0);
}
int main(int argc, char **argv) {
  init4();
  int K = argc > 1 ? atoi(argv[1]) : 5;
  component_only = argc > 2 && string(argv[2]) == "component";
  assert(5 <= K && K <= 6);
  // Two unordered bad four-leaf shapes, with both trees on the same labels.
  enqueue(4, "(0,(1,(2,3)))", "(((0,2),1),3)");
  enqueue(4, "((0,3),(1,2))", "((0,2),(1,3))");
  long long total = 0;
  for (int n = 4; n <= 2 * K + 2; n++) {
    int checked = 0;
    for (auto &[id, P] : pending[n]) {
      Family F(n, P);
      assert(!F.bad.empty() && (component_only || int(F.bad.size()) <= K));
      auto cc = F.components();
      assert(!cc.empty());
      if (none_of(cc.begin(), cc.end(),
                  [&](const auto &c) { return int(c.size()) <= K; }))
        continue;
      Grow grid(F);
      for (auto &C : cc) {
        if (int(C.size()) > K)
          continue;
        {
          if (!certify(F, grid, C)) {
            cerr << "unresolved " << P.first << " " << P.second << endl;
            return 1;
          }
          checked++;
        }
        if (int(C.size()) < K)
          grid.run(C, K);
      }
    }
    total += checked;
    cerr << n << " examples " << pending[n].size() << " checked " << checked
         << " total " << total << endl;
  }
}
