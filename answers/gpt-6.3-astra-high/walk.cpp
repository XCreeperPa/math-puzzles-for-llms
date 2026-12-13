#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
using namespace std;
const int S = 15, delta[] = {-10, 1, 10, -1, 0};
int goal[120], b[120], ok[120], c1[120], c2[120], nxt[120][5],
    dist[120][8][4][4];
int C1(int v, int w) { return c1[v] && !c1[w]; }
int C2(int v, int w) { return c2[v] && !c2[w]; }
// Direction indices 0..4 = L D R U W. Stored arrows use 1..4.
void init() {
  // index x*10+y+1
  for (int x = 0; x < 11; x++)
    for (int y = 0; y < 8; y++) {
      int v = x * 10 + y + 1;
      ok[v] = !(x == 4 && y != 2 && y != 4 ||
                x == 7 && (y == 2 || y == 3 || y == 5));
      c1[v] = v != 0 && (x < 4 || v == 43);
      c2[v] = v != 0 && (x <= 4 || v == 53 || v == 55);
    }
  for (int i : {43, 53, 25, 35, 55, 65, 57, 67})
    b[i] = 1;
  goal[92] = 1;
  goal[95] = 2;
  goal[97] = 4;
  memset(dist, 63, sizeof(dist));
  for (int v = 0; v < 110; v++)
    if (ok[v]) {
      dist[v][0][0][0] = 0;
      for (int i = 0; i < 5; i++) {
        int w = v + delta[i];
        if (w >= 0 && w < 110 && ok[w])
          nxt[v][i] = w;
      }
    }
  // Relaxed guide walks that meet the visit and cut requirements.
  for (int t = 0; t < 50; t++)
    for (int v = 0; v < 110; v++)
      if (ok[v])
        for (int w : nxt[v])
          if (w)
            for (int m = 0; m < 8; m++) {

              for (int a = 0; a <= 3; a++)
                for (int h = 0; h <= 3; h++)
                  dist[v][m][a][h] =
                      min(dist[v][m][a][h],
                          1 + dist[w][m & ~goal[w]][max(0, a - C1(v, w))]
                                  [max(0, h - C2(v, w))]);
            }
}

#include <cstdint>

using U = uint64_t;
int ix[120];
struct Bits {
  U a[4];
  void set(int x, int u) {
    if (x) {
      int i = ix[x];
      U &q = a[i / 21];
      int z = i % 21 * 3;
      q = (q & ~(7ULL << z)) | (U(u) << z);
    }
  }
  int get(int x) const {
    int i = ix[x];
    return (a[i / 21] >> (i % 21 * 3)) & 7;
  }
  void add(Bits g) {
    for (int i = 0; i < 4; i++)
      a[i] |= g.a[i];
  }
  bool check(Bits mask, Bits g) const {
    U f = 0;
    for (int i = 0; i < 4; i++)
      f |= (a[i] ^ g.a[i]) & mask.a[i];
    return !f;
  }
};
struct State {
  int p[3], taken, hit;
  Bits ar;
};
struct Entry {
  U key;
  Bits mask, ar;
};
const int M = 1 << 17;
thread_local Entry *mem;
thread_local char seq[200];
thread_local long long nodes, vis;
thread_local int prefix;
Bits gates;
// On failure, need is the set of input arrows sufficient to prove failure.
// Prefix splitting only constrains the first two paid actions, where
// no memo entries are written. t includes the final read step.
bool dfs(int v, int m, int t, State s, int k, Bits &need) {
  int a = 3 - s.taken, h = a;
  for (int j = 0; j < s.taken; j++) {
    int u = s.p[j];
    a += c1[u];
    h += c2[u];
  }
  if (dist[v][m][max(0, a - 2)][max(0, h - 2)] >= t)
    return false;
  int i1 = s.ar.get(43), i2 = s.ar.get(35), i3 = s.ar.get(53),
      i4 = s.ar.get(55);
  a -= (i1 == 3) + (i2 == 3);
  h -= (i3 > 1) + (i4 > 1);
  need = gates;
  if (dist[v][m][max(0, a)][max(0, h)] >= t)
    return false;
  vis++;
  U key =
      v +
      128 * (s.hit +
             8 * (m + 8 * (s.taken +
                           4 * (s.p[0] + 128 * (s.p[1] + 128ull * s.p[2])))));
  U hash = key;
  for (int j = 0; j < 3; j++)
    hash = hash * 8 + s.ar.get(s.p[j]);
  hash = hash * 4096 + i1 * 512 + i2 * 64 + i3 * 8 + i4;
  hash *= 0x9e3779b97f4a7c15ULL;
  Entry *bucket = mem + 4 * (hash >> (64 - 17)), *put = bucket;
  for (int j = 0; j < 4; j++) {
    Entry &e = bucket[j];
    if ((e.key >> 6) == key && (e.key & 63) >= t && s.ar.check(e.mask, e.ar)) {
      need = e.mask;
      return false;
    }
    if ((e.key & 63) < (put->key & 63))
      put = &e;
  }
  nodes++;
  // Existing particles act first. Any new particle acts last, from S.
  State base = s;
  for (int j = 0; j < s.taken; j++) {
    int u = s.p[j];
    if (!u)
      continue;
    need.set(u, 7);
    int z = base.ar.get(u);
    if (!z)
      continue;
    int w = nxt[u][z - 1];
    if (b[u])
      base.ar.set(u, 0);
    if (goal[w] & ~base.hit)
      base.hit |= goal[w], w = 0;
    base.p[j] = w;
  }
  for (int inj = 1; inj >= 0; inj--) {
    if (inj && (s.taken == 3 || s.p[0] == S || s.p[1] == S || s.p[2] == S))
      continue;
    State r = base;
    if (inj) {
      seq[k] = 'E';
      need.set(S, 7);
      int z = r.ar.get(S);
      r.p[r.taken++] = z ? nxt[S][z - 1] : S;
    }
    if (r.hit == 7) {
      seq[k + inj] = 'W';
      seq[k + inj + 1] = 0;
      return true;
    }
    if (t == 1)
      continue;
    for (int i : {2, 0, 3, 1, 4}) {
      int w = nxt[v][i];
      if (!w)
        continue;
      if (t > 32 && i != prefix % 5)
        continue;
      r.ar.set(v, i < 4 ? i + 1 : base.ar.get(v));
      seq[k + inj] = "LDRUW"[i];
      int q = prefix;
      prefix /= 5;
      Bits child = {};
      if (dfs(w, m & ~goal[w], t - 1, r, k + inj + 1, child))
        return true;
      prefix = q;
      // A new write is independent of the old value at v.
      if (i < 4)
        child.set(v, 0);
      need.add(child);
    }
  }
  if (t <= 32) {
    if ((put->key & 63) > t)
      put = bucket + ((hash >> 4) + nodes) % 4;
    *put = {key * 64 + t, need, s.ar};
  }
  return false;
}
int main() {
  init();
  int n = 0;
  for (int i = 1; i <= 108; i++)
    if (ok[i])
      ix[i] = ++n;
  for (int i : {43, 35, 53, 55})
    gates.set(i, 7);
  long long all = 0;
  int solutions = 0;
#pragma omp parallel num_threads(14) reduction(+ : all, solutions)
  {
    mem = new Entry[4 * M];
#pragma omp for schedule(dynamic)
    for (int j = 0; j < 25; j++) {
      memset(mem, 0, 4 * M * sizeof(Entry));
      State s = {};
      nodes = vis = 0;
      prefix = j;
      Bits q = {};
      bool f = dfs(S, 7, 34, s, 0, q);
      all += nodes;
      solutions += int(f);
#pragma omp critical
      {
        printf("%d %lld %lld %s\n", j, nodes, vis, f ? seq : "");
        fflush(stdout);
      }
    }
    delete[] mem;
  }
  printf("total %lld, successful prefixes %d\n", all, solutions);
  return solutions ? 1 : 0;
}
