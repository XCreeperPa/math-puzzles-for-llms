#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <vector>
// C++20. OpenMP only accelerates the independent matrix rows.
#include <cstdlib>
using namespace std;
using U = uint64_t;
struct P {
  double x, y;
  P operator+(P a) const { return {x + a.x, y + a.y}; }
  P operator-(P a) const { return {x - a.x, y - a.y}; }
  P operator*(double t) const { return {x * t, y * t}; }
  P operator*(P a) const { return {x * a.x - y * a.y, x * a.y + y * a.x}; }
  P conj() const { return {x, -y}; }
  double dot(P a) const { return x * a.x + y * a.y; }
  double cross(P a) const { return x * a.y - y * a.x; }
  double len() const { return sqrt(dot(*this)); }
};
const double eps = 1e-8;
struct Shape {
  vector<P> v, n;
  vector<double> h;
  void init(int id, int f) {
    if (id == 0)
      v = {{-2.5, -2.5}, {2.5, -2.5}, {2.5, 2.5}, {-2.5, 2.5}};
    if (id == 1)
      for (int i = 0; i < 32; i++) {
        double t = (i % 8) / 8.;
        P z = P{1 - t * t, 2 * t} * (2 / (1 + t * t));
        for (int j = 0; j < i / 8; j++)
          z = z * P{0, 1};
        v.push_back(z);
      }
    if (id == 2)
      v = {{-2.25, -1.5}, {3.75, -1.5}, {-.25, 1.5}, {-2.25, 1.5}};
    if (id == 3)
      v = {{-2.5, -1}, {2.5, -1}, {2.5, 1}, {-2.5, 1}};
    if (id == 4)
      v = {{-1.25, -1}, {2.75, -1}, {-1.25, 2}};
    if (id == 5)
      v = {{-1, -1}, {1, -1}, {1, 1}, {-1, 1}};
    if (f) {
      for (P &q : v)
        q = q.conj();
      reverse(v.begin(), v.end());
    }
    for (int i = 0; i < v.size(); i++) {
      P d = v[(i + 1) % v.size()] - v[i];
      P a = d * P{0, -1};
      a = a * (1 / a.len());
      n.push_back(a);
      h.push_back(a.dot(v[i]));
    }
  }
  double support(P u) const {
    double r = -10;
    for (auto a : v)
      r = max(r, a.dot(u));
    return r;
  }
  double low(P l, P r) const {
    double z = min(support(l), support(r));
    for (int i = 0; i < n.size(); i++)
      if (l.cross(n[i]) >= -eps && n[i].cross(r) >= -eps)
        z = min(z, h[i]);
    return z;
  }
} shapes[6][2];
struct Ang {
  int id, f;
  double l, r;
  P base, a, b, mid;
  P rot(double t) const {
    return base * P{1 - t * t, 2 * t} * (1 / (1 + t * t));
  }
  P mn, mx;
  Shape *s;
  void init() {
    s = &shapes[id][f];
    a = rot(l);
    b = rot(r);
    mid = rot((l + r) / 2);
    mn = {s->low(P{-1, 0} * b.conj(), P{-1, 0} * a.conj()),
          s->low(P{0, -1} * b.conj(), P{0, -1} * a.conj())};
    mx = {9 - s->low(b.conj(), a.conj()),
          9 - s->low(P{0, 1} * b.conj(), P{0, 1} * a.conj())};
    if (id == 1)
      mn = {2, 2}, mx = {7, 7};
    if (id == 0)
      mx = {min(4.5, mx.x), min(4.5, mx.y)};
  }
};
struct Cell {
  int id;
  P lo, hi;
};
bool clip(Cell &p, Ang &a) {
  p.lo.x = max(p.lo.x, a.mn.x - eps);
  p.lo.y = max(p.lo.y, a.mn.y - eps);
  p.hi.x = min(p.hi.x, a.mx.x + eps);
  p.hi.y = min(p.hi.y, a.mx.y + eps);
  if (a.id == 0) {
    p.lo.y = max(p.lo.y, p.lo.x);
    p.hi.x = min(p.hi.x, p.hi.y);
  }
  return p.hi.x >= p.lo.x && p.hi.y >= p.lo.y;
}
struct Line {
  double x, y, h;
  bool test(P mn, P mx) const {
    return x * (x > 0 ? mx.x : mn.x) + y * (y > 0 ? mx.y : mn.y) >= h;
  }
};
// Necessary separating-axis inequalities. The two arc endpoints
// bound the projection of a possible separating normal.
struct Test {
  vector<Line> ls;
  void half(Ang &a, Ang &b, double d) {
    for (int i = 0; i < a.s->n.size(); i++) {
      P n = a.s->n[i];
      P u = a.a * n, w = a.b * n;
      double h =
          a.s->h[i] + b.s->low(u * b.b.conj() * (-1), w * b.a.conj() * (-1));
      h *= sqrt((1 + u.dot(w)) / 2);
      h -= eps;
      ls.push_back({u.x * d, u.y * d, h});
      if (a.id != 1)
        ls.push_back({w.x * d, w.y * d, h});
    }
  }
  void init(Ang &a, Ang &b) {
    half(a, b, 1);
    half(b, a, -1);
  }
  bool check(Cell a, Cell b) const {
    P mn = b.lo - a.hi, mx = b.hi - a.lo;
    for (auto l : ls)
      if (l.test(mn, mx))
        return true;
    return false;
  }
};
vector<Ang> as;
vector<Cell> cells[6];
int start[7];
void gen(int k, int divisions, double step) {
  start[k] = as.size();
  for (int f = 0; f <= int(k == 2 || k == 4); f++)
    for (int q = 0; q < (k == 2 || k == 4 ? 4 : k == 3 ? 2 : 1); q++)
      for (int j = 0; j < (k == 1 ? 1 : divisions); j++) {
        P base = {1, 0};
        for (int i = 0; i < q; i++)
          base = base * P{0, 1};
        Ang a{k, f, double(j) / divisions,
              k == 1 ? 0. : double(j + 1) / divisions, base};
        a.init();
        int id = as.size();
        as.push_back(a);
        int nx = max(1, (int)ceil((a.mx.x - a.mn.x) / step - 1e-9)),
            ny = max(1, (int)ceil((a.mx.y - a.mn.y) / step - 1e-9));
        double dx = (a.mx.x - a.mn.x + 4 * eps) / nx,
               dy = (a.mx.y - a.mn.y + 4 * eps) / ny;
        for (int xx = 0; xx < nx; xx++)
          for (int yy = 0; yy < ny; yy++) {
            double x = a.mn.x - 2 * eps + xx * dx,
                   y = a.mn.y - 2 * eps + yy * dy;
            Cell p{id, {x - eps, y - eps}, {x + dx + eps, y + dy}};
            if (clip(p, a))
              cells[k].push_back(p);
          }
      }
  printf("%d %zu\n", k, cells[k].size());
  fflush(stdout);
}
// Compatibility bitsets. For the identical triangles only the
// upper triangle of the matrix (including its diagonal) is needed.
struct Matrix {
  int w;
  vector<U> m;
  U *row(int i) { return m.data() + w * i; }
  void setup(int i, int j) {
    w = (cells[j].size() + 63) / 64;
    m.assign(w * cells[i].size(), 0);
#pragma omp parallel for num_threads(10) schedule(dynamic)
    for (int ai = start[i]; ai < start[i + 1]; ai++) {
      vector<Test> tt(start[j + 1] - start[j]);
      for (int aj = start[j]; aj < start[j + 1]; aj++)
        tt[aj - start[j]].init(as[ai], as[aj]);
      for (int r = 0; r < cells[i].size(); r++)
        if (cells[i][r].id == ai) {
          U *u = row(r);
          Cell a = cells[i][r];
          for (int t = (i == j ? r : 0); t < cells[j].size(); t++) {
            Cell b = cells[j][t];
            if (tt[b.id - start[j]].check(a, b))
              u[t / 64] |= 1ULL << (t % 64);
          }
        }
    }
  }
} M[6][6];
#include <bit>
struct List {
  int n, w[2048];
  U vals[2048];
  void set(int k) {
    n = (cells[k].size() + 63) / 64;
    for (int i = 0; i < n; i++)
      w[i] = i, vals[i] = ~0ULL;
  }
  void filter(List &p, U *x) {
    n = 0;
    for (int i = 0; i < p.n; i++) {
      U z = p.vals[i] & x[p.w[i]];
      if (z) {
        w[n] = p.w[i];
        vals[n++] = z;
      }
    }
  }
  bool any(U *x) {
    for (int i = 0; i < n; i++)
      if (vals[i] & x[w[i]])
        return true;
    return false;
  }
};
#define EACH(a, l)                                                             \
  for (int ix##a = 0; ix##a < (l).n; ix##a++)                                  \
    for (U z##a = (l).vals[ix##a], a = 0;                                      \
         z##a && (a = (l).w[ix##a] * 64 + countr_zero(z##a), true);            \
         z##a &= z##a - 1)
vector<char> mark[6];

// Coordinates of the two models, in the order A,E,D,C,F,G,B.
vector<P> model[2][7] = {{{{4, 4}, {9, 4}, {9, 9}, {4, 9}},
                          {{2, 7}},
                          {{0, 0}, {6, 0}, {2, 3}, {0, 3}},
                          {{2, 3}, {6, 0}, {7.2, 1.6}, {3.2, 4.6}},
                          {{6, 0}, {9, 0}, {9, 4}},
                          {{4, 4}, {7.2, 1.6}, {9, 4}},
                          {{0, 3}, {2, 3}, {2, 5}, {0, 5}}},
                         {{{2, 3}, {6, 0}, {9, 4}, {5, 7}},
                          {{2, 7}},
                          {{0, 0}, {6, 0}, {2, 3}, {0, 3}},
                          {{4, 7}, {9, 7}, {9, 9}, {4, 9}},
                          {{6, 0}, {9, 0}, {9, 4}},
                          {{5, 7}, {9, 4}, {9, 7}},
                          {{0, 3}, {2, 3}, {2, 5}, {0, 5}}}};
vector<U> mask[7];
U allowed(int i, Cell p) {
  Ang a = as[p.id];
  double tol = (i == 6 ? .104 : i == 1 ? .0035 : .008);
  U ans = 0;
  for (int u = 0; u < 32; u++) {
    int j = (i == 4 || i == 5) && (u & 1) ? 9 - i : i;
    auto &ref = model[u / 16][j];
    int n = int(ref.size());
    for (int r = 0; r < n; r++)
      for (int dir : {1, -1}) {
        bool fits = true;
        for (int k = 0; k < n && fits; k++) {
          P y = ref[(r + dir * k + n) % n];
          if (u & 2)
            y.x = 9 - y.x;
          if (u & 4)
            y.y = 9 - y.y;
          if (u & 8)
            swap(y.x, y.y);
          for (P z : {a.a, a.b}) {
            P d = y - (i == 1 ? P{0, 0} : z * a.s->v[k]);
            if (p.lo.x < d.x - tol || p.hi.x > d.x + tol ||
                p.lo.y < d.y - tol || p.hi.y > d.y + tol)
              fits = false;
          }
        }
        if (fits)
          ans |= 1ULL << u;
      }
  }
  return ans;
}
void prepare() {
  for (int i = 0; i < 7; i++) {
    int k = i < 5 ? i : i - 1;
    for (Cell p : cells[k])
      mask[i].push_back(allowed(i, p));
  }
}

void run(int lev) {
  if (lev == 8)
    prepare();
  long long count7 = 0, fail = 0;
  long long count6 = 0;
  for (int k = 0; k < 6; k++)
    mark[k].assign(cells[k].size(), 0);

  for (int a = 0; a < cells[0].size(); a++) {
    static List u[6], v[6], w[6], x[6], p[6], gg, bb;
    long long ag = 0;
    for (int k = 1; k < 6; k++) {
      u[k].set(k);
      v[k].filter(u[k], M[0][k].row(a));
    }
    EACH(e, v[1]) {

      for (int k = 2; k < 6; k++)
        w[k].filter(v[k], M[1][k].row(e));
      EACH(d, w[2]) {

        for (int k = 3; k < 6; k++)
          x[k].filter(w[k], M[2][k].row(d));
        if (!x[4].n || !x[5].n)
          continue;
        EACH(c, x[3]) {
          if (!x[5].any(M[3][5].row(c)))
            continue;
          p[4].filter(x[4], M[3][4].row(c));
          if (!p[4].n)
            continue;
          p[5].filter(x[5], M[3][5].row(c));
          EACH(f, p[4]) {
            if (!p[4].any(M[4][4].row(f)))
              continue;
            bb.filter(p[5], M[4][5].row(f));
            if (!bb.n)
              continue;
            gg.filter(p[4], M[4][4].row(f));
            EACH(g, gg) {
              static List bl;
              bl.filter(bb, M[4][5].row(g));
              if (bl.n) {
                ag++;
                mark[0][a] = mark[1][e] = mark[2][d] = mark[3][c] = mark[4][f] =
                    mark[4][g] = 1;
                U common = lev == 8 ? mask[0][a] & mask[1][e] & mask[2][d] &
                                          mask[3][c] & mask[4][f] & mask[5][g]
                                    : ~0ULL;
                EACH(b, bl) {
                  count7++;
                  mark[5][b] = 1;
                  if (lev == 8 && !(common & mask[6][b]))
                    fail++;
                }
              }
            }
          }
        }
      }
    }

    count6 += ag;
  }
  printf("level %d, six %lld, seven %lld ", lev, count6, count7);
  if (lev == 8)
    printf("uncovered %lld ", fail);
  if (fail)
    exit(1);
  for (auto &t : mark)
    printf("%d ", int(count(t.begin(), t.end(), 1)));
  puts("");
  fflush(stdout);
}
// Keep all participants of any clique and bisect their boxes.
void split() {
  vector<Ang> old;
  old.swap(as);
  for (int k = 0; k < 6; k++) {
    start[k] = as.size();
    vector<Cell> v;
    v.swap(cells[k]);
    int prev = -1, beg;
    for (int i = 0; i < v.size(); i++)
      if (mark[k][i]) {
        Cell p = v[i];
        if (p.id != prev) {
          prev = p.id;
          beg = as.size();
          Ang a = old[prev];
          double t = (a.l + a.r) / 2;
          Ang l = a, r = a;
          l.r = r.l = t;
          l.init();
          r.init();
          as.push_back(l);
          if (k != 1)
            as.push_back(r);
        }
        for (int j = beg; j < as.size(); j++) {
          P c = (p.lo + p.hi) * .5;
          for (int z = 0; z < 4; z++) {
            Cell q{j,
                   {z & 1 ? c.x : p.lo.x, z & 2 ? c.y : p.lo.y},
                   {z & 1 ? p.hi.x : c.x, z & 2 ? p.hi.y : c.y}};
            if (clip(q, as[j]))
              cells[k].push_back(q);
          }
        }
      }
    printf("%d/%d ", int(as.size()) - start[k], int(cells[k].size()));
    fflush(stdout);
    if (cells[k].size() > 100000)
      exit(2);
  }
  puts("");
}
int main() {
  for (int k = 0; k < 6; k++) {
    for (int f = 0; f < 2; f++)
      shapes[k][f].init(k, f);
    gen(k, k == 5 ? 9 : 16, k == 5 ? .36 : .29);
  }
  for (int lev = 0; lev < 9; lev++) {
    start[6] = as.size();
    for (int i = 0; i < 6; i++)
      for (int j = i + 1 - (i == 4); j < 6; j++)
        M[i][j].setup(i, j);
    run(lev);
    if (lev == 8)
      break;
    split();
  }
}
