// Recompute the contents of every centre record using a spanning forest
// of the signed multigraph. This does not test completeness of generation.
#include "trees.hpp"
struct Arc {
  int a, b;
  U edge;
  bool sign;
};
struct Vertex {
  int parent;
  U path;
};
struct Check {
  U col[64]{}, target = 0, active = 0;
  Check(const vector<Arc> &edges, U exclude) {
    Vertex v[64];
    for (int i = 0; i < 64; i++)
      v[i] = {i, 0};
    U ref = 0;
    vector<U> cycles;
    for (auto [a, b, e, sign] : edges) {
      if (e & exclude)
        continue;
      active |= e;
      if (sign)
        ref |= e;
      U path = e;
      while (v[a].parent != a) {
        path ^= v[a].path;
        a = v[a].parent;
      }
      while (v[b].parent != b) {
        path ^= v[b].path;
        b = v[b].parent;
      }
      if (a == b)
        cycles.push_back(path);
      else
        v[a] = {b, path};
    }
    U h = 1;
    for (U s : cycles) {
      if (pc(s & ref) % 2)
        target |= h;
      for (U t = s; t; t &= t - 1)
        col[bit(t)] |= h;
      h <<= 1;
    }
  }
  bool at_most_two() const {
    if (!target)
      return true;
    for (U i = active; i; i &= i - 1) {
      U t = target ^ col[bit(i)];
      if (!t)
        return true;
      for (U j = i & (i - 1); j; j &= j - 1)
        if (t == col[bit(j)])
          return true;
    }
    return false;
  }
  vector<U> triples() const {
    vector<U> out;
    for (U i = active; i; i &= i - 1)
      for (U j = i & (i - 1); j; j &= j - 1) {
        U t = target ^ col[bit(i)] ^ col[bit(j)];
        for (U k = j & (j - 1); k; k &= k - 1)
          if (t == col[bit(k)])
            out.push_back(low(i) | low(j) | low(k));
      }
    return out;
  }
};
int main() {
  string line;
  int count = 0;
  while (getline(cin, line)) {
    if (line.empty())
      continue;
    istringstream in(line);
    int n, k;
    string a, b;
    in >> n >> a >> b >> k;
    assert(in && 5 <= n && n <= 11 && 1 <= k && k <= 64);
    Tree t(n, a), u(n, b);
    vector<Arc> edges;
    U star[16]{};
    for (int j = 1; j < n; j++)
      for (int i = 0; i < j; i++) {
        U z = e(i, j);
        star[i] |= z;
        star[j] |= z;
        edges.push_back({t.anc[i][j], 32 + u.anc[i][j], z,
                         (t.pos[i] < t.pos[j]) != (u.pos[i] < u.pos[j])});
      }
    Check c(edges, 0);
    assert(!c.at_most_two());
    vector<U> values(k);
    for (U &z : values)
      in >> z;
    assert(in && values == c.triples());
    for (int i = 0; i < n; i++)
      assert(Check(edges, star[i]).at_most_two());
    count++;
  }
  cerr << "audited " << count << " centre records" << endl;
}
