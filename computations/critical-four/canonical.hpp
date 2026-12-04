#pragma once
#include "trees.hpp"
#include <map>
#include <set>
vector<V> orders(const Tree &t, int x) {
  if (x < t.n)
    return {{x}};
  auto A = orders(t, t.l[x]), B = orders(t, t.r[x]);
  vector<V> out;
  for (auto &a : A)
    for (auto &b : B) {
      if (t.shape[t.l[x]] <= t.shape[t.r[x]]) {
        V v = a;
        v.insert(v.end(), b.begin(), b.end());
        out.push_back(v);
      }
      if (t.shape[t.l[x]] >= t.shape[t.r[x]]) {
        V v = b;
        v.insert(v.end(), a.begin(), a.end());
        out.push_back(v);
      }
    }
  return out;
}
string canon(const Tree &t, int x, V &names) {
  if (x < t.n)
    return string(1, 'A' + names[x]);
  string a = canon(t, t.l[x], names), b = canon(t, t.r[x], names);
  if (a > b)
    swap(a, b);
  return "(" + a + b + ")";
}
string key(const Tree &t, const Tree &u) {
  string best = "~";
  V v(t.n);
  for (auto &p : orders(t, t.root)) {
    for (int i = 0; i < t.n; i++)
      v[p[i]] = i;
    best = min(best, canon(t, t.root, v) + canon(u, u.root, v));
  }
  return best;
}
