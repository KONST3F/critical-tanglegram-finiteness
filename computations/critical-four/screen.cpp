#include "tables.hpp"
#include <omp.h>
struct Test {
  U mask;
  vector<pair<int, int>> modes;
  int weight = 1;
};
struct Search {
  Tables T;
  int budget;
  vector<Test> Q;
  vector<int> chosen, types;
  vector<pair<int, int>> block;
  set<V> hits;
  long long nodes = 0, covers = 0, places = 0;

  Search(const Instance &H, int target) : T(H), budget(target - H.n) {
    map<U, int> idx;
    auto put = [&](U z, int a, int b) {
      if (!z || z == T.full)
        return;
      if (!idx.count(z)) {
        idx[z] = Q.size();
        Q.push_back({z});
      }
      Test &t = Q[idx[z]];
      t.modes.push_back({a, b});
      if (b >= 0)
        t.weight = 2;
    };
    for (int x = 0; x < T.M; x++)
      put(T.A[x], x, -1);
    for (int x = 0; x < T.M; x++)
      for (int y = x; y < T.M; y++) {
        int h = x * T.M + y;
        for (int j = 0; j < T.nb[h]; j++) {
          U z = T.B[h][j];
          if (z != (T.A[x] & T.A[y]))
            put(z, x, y);
        }
      }
  }
  // A deletion must leave at least one possible witness. Unassigned pairs use a
  // union relaxation.
  bool possible() {
    int n = types.size();
    vector<U> alive(n + 1, T.full);
    auto require = [&](U z, int a, int b) {
      if (!z)
        return false;
      for (int j = 0; j <= n; j++)
        if (j != a && j != b && (j < n || n <= budget)) {
          alive[j] &= z;
          if (!alive[j])
            return false;
        }
      return true;
    };
    for (int k = 0; k < (int)block.size(); k++)
      if (!require(Q[chosen[k]].mask, block[k].first, block[k].second))
        return false;
    for (int i = 0; i < n; i++)
      if (!require(T.A[types[i]], i, -1))
        return false;
    for (int i = 0; i < n; i++)
      for (int j = 0; j < i; j++)
        if (!require(T.J[types[i] * T.M + types[j]], i, j))
          return false;
    return true;
  }
  void place(int k, int slots) {
    if (int(types.size()) + slots <= budget)
      return;
    ++places;
    if (k == (int)chosen.size()) {
      V v = types;
      sort(v.begin(), v.end());
      hits.insert(v);
      return;
    }
    Test &t = Q[chosen[k]];
    int rest = slots - t.weight, n = types.size();
    for (auto [x, y] : t.modes) {
      if (n + 1 + (y >= 0) + rest <= budget)
        continue;
      for (int i = 0; i <= n; i++) {
        if (i < n && types[i] != x)
          continue;
        if (i == n)
          types.push_back(x);
        int h = types.size();
        for (int j = (y < 0 ? -1 : 0); j <= (y < 0 ? -1 : h); j++) {
          if (j == i || (j >= 0 && j < h && types[j] != y))
            continue;
          if (j == h)
            types.push_back(y);
          if ((int)types.size() + rest > budget) {
            block.emplace_back(i, j);
            if (possible())
              place(k + 1, rest);
            block.pop_back();
          }
          if (j == h)
            types.pop_back();
        }
        if (i == n)
          types.pop_back();
      }
    }
  }
  void cover(U alive, V &path, vector<bool> &skip, int w) {

    ++nodes;
    if (!alive) {
      if (w <= budget)
        return;
      covers++;
      chosen = path;
      sort(chosen.begin(), chosen.end(),
           [&](int a, int b) { return Q[a].modes.size() < Q[b].modes.size(); });
      place(0, w);
      return;
    }
    U b = low(alive);
    V done;
    for (int j = 0; j < (int)Q.size(); j++)
      if (!skip[j] && !(Q[j].mask & b)) {
        U next = alive & Q[j].mask;
        bool ok = true;
        for (int i : path) {
          U z = Q[j].mask;
          for (int k : path)
            if (k != i)
              z &= Q[k].mask;
          if (z == next) {
            ok = false;
            break;
          }
        }
        if (ok) {
          path.push_back(j);
          cover(next, path, skip, w + Q[j].weight);
          path.pop_back();
        }

        skip[j] = true;
        done.push_back(j);
      }
    for (int j : done)
      skip[j] = false;
  }
  void run() {
    V p;
    vector<bool> skip(Q.size());
    cover(T.full, p, skip, 0);
  }
};
int main(int argc, char **argv) {
  init4();
  int threads = argc > 1 ? atoi(argv[1]) : 3,
      target = argc > 2 ? atoi(argv[2]) : 16;
  vector<string> lines;
  string line;
  while (getline(cin, line))
    if (!line.empty())
      lines.push_back(line);
  long long total = 0, hit = 0, done = 0, maxsize = 0;
  auto start = chrono::steady_clock::now();
#pragma omp parallel for schedule(dynamic) num_threads(threads)
  for (int i = 0; i < (int)lines.size(); i++) {
    Instance H(lines[i]);
    Search s(H, target);
    s.run();
#pragma omp critical
    {

      if (s.hits.size()) {
        hit++;
        for (auto &v : s.hits) {
          cout << i;
          for (auto x : v)
            cout << " " << x;
          cout << "\n";
          total++;
          maxsize = max(maxsize, (long long)v.size() + H.n);
        }
      }
      done++;
      if (done % 2000 == 0 || done == (int)lines.size()) {
        cout.flush();
        cerr << "done " << done << "/" << lines.size() << " hit " << hit
             << " lists " << total << " max " << maxsize << " seconds "
             << chrono::duration<double>(chrono::steady_clock::now() - start)
                    .count()
             << endl;
      }
    }
  }
}
