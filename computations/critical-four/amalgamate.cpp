#include "tables.hpp"
struct Graft {
  int n;
  V l, r, parent, origin, label;
  explicit Graft(const Tree &t)
      : n(t.n), l(t.l, t.l + t.nodes), r(t.r, t.r + t.nodes),
        parent(t.pa, t.pa + t.nodes), origin(t.nodes), label(t.nodes, -1) {
    iota(origin.begin(), origin.end(), 0);
    iota(label.begin(), label.begin() + n, 0);
    parent[t.root] = -1;
  }
  void insert(int x, int v) {
    int y = l.size(), z = y + 1, p = parent[x];
    if (p >= 0)
      (l[p] == x ? l[p] : r[p]) = z;
    parent[x] = z;
    parent.push_back(z);
    parent.push_back(p);
    int o = origin[x];
    origin.push_back(o);
    origin.push_back(o);
    label.push_back(v);
    label.push_back(-1);
    l.push_back(0);
    r.push_back(0);
    l.push_back(x);
    r.push_back(y);
  }
  string name(int x) const {
    return label[x] >= 0 ? to_string(label[x])
                         : "(" + name(l[x]) + "," + name(r[x]) + ")";
  }
  V codes(const Tree &t, const V &pos) const {
    int root = find(parent.begin(), parent.end(), -1) - parent.begin();
    vector<V> d(t.n + pos.size(), V(t.n + pos.size()));
    auto dfs = [&](auto &&self, int x, int h) -> V {
      if (label[x] >= 0)
        return {label[x]};
      V a = self(self, l[x], h + 1), b = self(self, r[x], h + 1);
      for (int i : a)
        for (int j : b)
          d[i][j] = d[j][i] = h;
      a.insert(a.end(), b.begin(), b.end());
      return a;
    };
    dfs(dfs, root, 0);
    auto out = [&](int a, int b, int c) {
      int i = d[b][c], j = d[a][c], k = d[a][b];
      return i > j && i > k ? 0 : j > k ? 1 : 2;
    };
    V ans;
    int f = t.nodes, m = pos.size();
    for (int j = 0; j < m; j++)
      for (int i = 0; i < j; i++) {
        int h = pos[j];
        if (pos[i] == h) {
          int o = out(bit(t.mask[h]), n + i, n + j);
          h = o == 0 ? f : o == 1 ? h : f + 1;
        }
        ans.push_back(pos[i] * (f + 2) + h);
      }
    for (int a = 0; a < n + m; a++)
      for (int b = max(a + 1, n); b < n + m; b++)
        for (int c = b + 1; c < n + m; c++)
          for (int e = c + 1; e < n + m; e++)
            ans.push_back(out(a, b, c) + 3 * out(a, b, e) + 9 * out(a, c, e) +
                          27 * out(b, c, e));
    return ans;
  }
};
using Side = vector<pair<V, string>>;
Side generate(const Tree &t, const V &P) {
  Side ans;
  auto go = [&](auto &&self, const Graft &a, int i) -> void {
    if (i == (int)P.size()) {
      ans.emplace_back(a.codes(t, P),
                       a.name(find(a.parent.begin(), a.parent.end(), -1) -
                              a.parent.begin()));
      return;
    }
    for (int x = 0; x < (int)a.l.size(); x++)
      if (a.origin[x] == P[i]) {
        Graft b = a;
        b.insert(x, t.n + i);
        self(self, b, i + 1);
      }
  };
  go(go, Graft(t), 0);
  return ans;
}
int main(int argc, char **argv) {
  init4();
  ifstream input(argv[1]), log(argv[2]);
  assert(input && log);
  vector<string> H;
  string line;
  while (getline(input, line))
    if (!line.empty())
      H.push_back(line);
  map<int, vector<V>> jobs;
  while (getline(log, line)) {
    if (line.empty())
      continue;
    istringstream in(line);
    int i;
    in >> i;
    assert(in && i >= 0 && i < (int)H.size());
    V v;
    int x;
    while (in >> x)
      v.push_back(x);
    assert(v.size() >= 5);
    jobs[i].push_back(v);
  }
  long long lists = 0, tried = 0, local = 0, passed = 0;
  for (auto &[j, job] : jobs) {
    Instance h(H[j]);
    Tree t(h.n, h.a), u(h.n, h.b);
    Tables T(h, true);
    for (auto &v : job) {
      int m = v.size(), g = T.f * (T.f + 2);
      lists++;
      V p, q;
      for (int x : v) {
        p.push_back(x / T.f);
        q.push_back(x % T.f);
      }
      auto L = generate(t, p), R = generate(u, q);
      for (auto &[a, s] : L)
        for (auto &[b, r] : R) {
          tried++;
          U z = T.full;
          vector<U> w(m, z);
          int k = 0;
          for (int y = 0; y < m; y++)
            for (int x = 0; x < y; x++, k++) {
              int h = v[x] * T.M + v[y], id = a[k] * g + b[k], c = 0;
              while (c < T.nb[h] && T.ids[h][c] != id)
                c++;
              assert(c < T.nb[h]);
              U val = T.B[h][c];
              z &= val;
              for (int i = 0; i < m; i++)
                if (i != x && i != y)
                  w[i] &= val;
            }
          if (z || count(w.begin(), w.end(), U(0)))
            continue;
          local++;
          while (k < (int)a.size() && (ok4[a[k]][b[k]] & 1))
            k++;
          if (k == (int)a.size()) {
            passed++;
            cout << j << " " << s << " " << r << "\n";
          }
        }
    }
  }
  cerr << "lists " << lists << " trees " << tried << " pair-pass " << local
       << " full-pass " << passed << endl;
}
