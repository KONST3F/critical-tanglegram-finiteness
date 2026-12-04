#include "trees.hpp"
#include <omp.h>
using Clock = chrono::steady_clock;
struct Search {
  int n;
  const Tree &T;
  const Tree &R;
  const V &avail;
  int a[16]{}, b[16]{}, pred[16]{};
  U star[16]{};
  long long visits = 0, accepted = 0;
  ostringstream result;
  V order(int x) {
    if (x < n)
      return {x};
    V u = order(T.l[x]), v = order(T.r[x]), w;
    for (int j = 0; j < (int)max(u.size(), v.size()); j++) {
      if (j < (int)u.size())
        w.push_back(u[j]);
      if (j < (int)v.size())
        w.push_back(v[j]);
    }
    return w;
  }
  void start() {
    V seq = order(T.root);
    copy(seq.begin(), seq.end(), a);
    for (int x = n; x < T.nodes; x++)
      if (T.shape[T.l[x]] == T.shape[T.r[x]]) {
        int lo = bit(T.mask[T.l[x]]), mid = bit(T.mask[T.r[x]]);
        for (int j = 0; j < n; j++)
          if (T.mask[x] >> a[j] & 1) {
            int k = j + 1;
            while (a[k] != a[j] + mid - lo)
              k++;
            pred[k] |= 1 << j;
            break;
          }
      }
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++)
        if (i != j)
          star[i] |= e(i, j);
    dfs(0, 0, State{});
  }
  void dfs(int k, int used, const State &prev) {
    int choices = avail[used];
    for (int p = pred[k]; p; p &= p - 1)
      choices &= ~((2 << b[bit(p)]) - 1);
    for (; choices; choices &= choices - 1) {
      b[k] = bit(choices);
      int v = used | (1 << b[k]);
      State z = prev;
      add(z, T, R, a, b, k);
      int m = k + 1;
      visits++;
      if (m < n) {
        if (m >= 5 && !z.cheap(z.pairs, m <= n - 5 ? 1 : 2))
          continue;
        if (n >= 10 && m == n - 4) {
          bool ok = true;
          for (int i = 0; i < m; i++)
            if (!z.cheap(z.pairs & ~star[i], 1)) {
              ok = false;
              break;
            }
          if (!ok)
            continue;
        }
        dfs(m, v, z);
        continue;
      }
      if (z.cheap(z.pairs, 2))
        continue;
      bool ok = true;
      for (int i = 0; i < n; i++)
        if (!z.cheap(z.pairs & ~star[i], 2)) {
          ok = false;
          break;
        }
      if (!ok)
        continue;
      // Only a smallest 3-critical restriction of a hypothetical counterexample
      // is needed.
      if (n >= 10)
        for (int S = 1; S < (1 << n); S++)
          if (pc(S) == n - 5 && !z.cheap(inside(S), 1)) {
            ok = false;
            break;
          }
      if (!ok)
        continue;
      auto P = z.triples();
      if (P.empty())
        continue;
      V L(n), H(n);
      for (int i = 0; i < n; i++) {
        L[a[i]] = i;
        H[b[i]] = i;
      }
      result << n << " " << T.named(T.root, L) << " " << R.named(R.root, H)
             << " " << P.size();
      for (U p : P)
        result << " " << p;
      result << "\n";
      accepted++;
    }
  }
};
int main(int argc, char **argv) {
  int n = atoi(argv[1]);
  assert(n >= 5 && n <= 11);
  int threads = argc > 2 ? atoi(argv[2]) : 3;
  vector<string> S[12];
  S[1] = {"."};
  for (int i = 2; i <= n; i++)
    for (int j = 1; j <= i - j; j++)
      for (auto &a : S[j])
        for (auto &b : S[i - j])
          if (j != i - j || a <= b)
            S[i].push_back("(" + a + b + ")");
  vector<Tree> T;
  for (auto &s : S[n])
    T.emplace_back(n, s);
  vector<V> A(T.size(), V(1 << n));
  for (int i = 0; i < (int)T.size(); i++)
    for (int j = 0; j < 1 << n; j++)
      A[i][j] = T[i].avail(T[i].root, j);
  auto start = Clock::now();
  long long visits = 0, cnt = 0;
  int lo = argc > 3 ? atoi(argv[3]) : 0,
      hi = argc > 4 ? atoi(argv[4]) : T.size(), done = 0;
#pragma omp parallel for schedule(dynamic) num_threads(threads)
  for (int i = lo; i < hi; i++) {
    for (int j = i; j < (int)T.size(); j++) {
      Search s{n, T[i], T[j], A[j]};
      s.start();
#pragma omp critical
      {
        visits += s.visits;
        cnt += s.accepted;
        cout << s.result.str();
      }
    }
#pragma omp critical
    {
      if (++done % 10 == 0 || done == hi - lo) {
        cout.flush();
        cerr << "n=" << n << " shapes=" << done << "/" << hi - lo
             << " visits=" << visits << " accepted=" << cnt << " seconds="
             << chrono::duration<double>(Clock::now() - start).count() << endl;
      }
    }
  }
}
