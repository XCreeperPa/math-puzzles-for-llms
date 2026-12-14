#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
#include <omp.h>

namespace fs = std::filesystem;
using namespace std;
using i64 = int64_t;
using u64 = uint64_t;
using u16 = uint16_t;

#ifdef _MSC_VER
#include <intrin.h>
struct i128 {
    u64 lo; i64 hi;
    static i128 from(i64 v) { return {(u64)v, v < 0 ? -1LL : 0LL}; }
};
static inline bool le128(i128 a, i128 b) { return a.hi != b.hi ? a.hi < b.hi : a.lo <= b.lo; }
static inline i128 add128(i128 a, i128 b) {
    u64 lo = a.lo + b.lo;
    i64 hi = a.hi + b.hi + (lo < a.lo ? 1LL : 0LL);
    return {lo, hi};
}
static inline i128 mul128(i64 a, i64 b) {
    i64 hi; i64 lo = _mul128(a, b, &hi);
    return {(u64)lo, hi};
}
struct u128 {
    u64 lo, hi;
    static u128 from(u64 v) { return {v, 0}; }
};
static inline bool leu128(u128 a, u128 b) { return a.hi != b.hi ? a.hi < b.hi : a.lo <= b.lo; }
static inline u128 addu128(u128 a, u128 b) {
    u64 lo = a.lo + b.lo;
    u64 hi = a.hi + b.hi + (lo < a.lo ? 1ULL : 0ULL);
    return {lo, hi};
}
static inline u128 mulu128(u64 a, u64 b) {
    u64 hi; u64 lo = _umul128(a, b, &hi);
    return {lo, hi};
}
#endif

static constexpr i64 U = 100000000LL;
static const char* kName[6] = {".a", ".e", ".d", ".c", ".t", ".b"};
static const char* kCap[6]  = {"A", "E", "D", "C", "T", "B"};
static constexpr int varShape[7] = {0, 1, 2, 3, 4, 4, 5};

struct V {
    i64 x, y;
    V neg() const { return {-x, -y}; }
    V turn() const { return {-y, x}; }
    V flip(bool f) const { return {x, f ? -y : y}; }
    i64 dot(V w) const { return x * w.x + y * w.y; }
    i64 det(V w) const { return x * w.y - y * w.x; }
    V mul(V w) const { return {x * w.x - y * w.y, y * w.x + x * w.y}; }
    V div(i64 d) const {
        auto fdiv = [](i64 a, i64 b) -> i64 { i64 q = a / b, r = a % b; if (r < 0) q--; return q; };
        return {fdiv(x, d), fdiv(y, d)};
    }
    V smul(i64 s) const { return {x * s, y * s}; }
};

V baseV(int q) {
    if (q == 0) return {3, -4};
    if (q == 1) return {4, 3};
    if (q == 2) return {-3, 4};
    return {-4, -3};
}

struct Arc {
    int q; bool f; int i, d;
    V num(i64 j) const { i64 dd = d; return baseV(q).mul({dd*dd - j*j, 2*j*dd}); }
    i64 den(i64 j) const { i64 dd = d; return 5 * (dd*dd + j*j); }
    i64 last() const { return d == 2 ? i : i + 1; }
    V atEnd(i64 j, V p) const { return num(j).mul(p.flip(f)).div(den(j)); }
    pair<V,V> ends(V p) const { return {atEnd(i, p), atEnd(last(), p)}; }
    bool operator==(const Arc& o) const { return q==o.q && f==o.f && i==o.i && d==o.d; }
};

struct R {
    i64 xl, xh, yl, yh;
    bool good() const { return xl <= xh && yl <= yh; }
    R meet(const R& o) const { return {max(xl, o.xl), min(xh, o.xh), max(yl, o.yl), min(yh, o.yh)}; }
};

vector<V> getSamples(int k) {
    if (k == 1) {
        vector<V> os = {{200000000,0},{193846153,49230769},{176470588,94117647},
            {150684931,131506849},{120000000,160000000},{87640449,179775280},
            {56000000,192000000},{26548672,198230088}};
        vector<V> out;
        for (auto p : os) { out.push_back(p); out.push_back(p.turn()); out.push_back(p.neg()); out.push_back(p.turn().neg()); }
        return out;
    }
    auto rectPts = [](i64 x, i64 y) -> vector<V> { return {{x,y},{-x,y},{-x,-y},{x,-y},{x,0},{0,y},{-x,0},{0,-y}}; };
    vector<V> vs;
    if (k == 0) vs = rectPts(250, 250);
    else if (k == 3) vs = rectPts(250, 100);
    else if (k == 5) vs = rectPts(100, 100);
    else if (k == 2) vs = {{-225,-150},{375,-150},{-25,150},{-225,150},{-225,0},{0,-150},{63,84},{-25,150}};
    else if (k == 4) vs = {{-125,-100},{275,-100},{-125,200},{-125,0},{0,-100},{51,68}};
    for (auto &v : vs) v = v.smul(1000000);
    return vs;
}

vector<V> getDirs(int k) {
    if (k == 1) {
        vector<V> os = {{80,10},{78,30},{70,48},{58,63},{44,72},{30,78},{17,80},{5,80}};
        vector<V> out;
        for (auto p : os) { out.push_back(p); out.push_back(p.turn()); out.push_back(p.neg()); out.push_back(p.turn().neg()); }
        return out;
    }
    if (k == 2) return {{-5,0},{0,-5},{3,4},{0,5}};
    if (k == 4) return {{-5,0},{0,-5},{3,4}};
    return {{1,0},{0,1},{-1,0},{0,-1}};
}

i64 lowerFn(V n, pair<V,V> p) { return min(n.dot(p.first), n.dot(p.second)) - llabs(n.x) - llabs(n.y); }

struct ArcData {
    Arc a; R fr; i64 ox, oy;
    uint64_t bitStart = 0;
    vector<pair<V,V>> cloud;
    vector<V> rays;
    void init(int k, Arc arc) {
        a = arc;
        cloud.clear();
        for (auto v : getSamples(k)) cloud.push_back(a.ends(v));
        if (k == 1) { fr = {2*U, 7*U, 2*U, 7*U}; ox = fr.xl; oy = fr.yl; }
        else {
            auto wall = [&](V n) { i64 z = 0; for (auto &p : cloud) z = max(z, lowerFn(n, p)); return z; };
            fr = {wall({-1,0}), 9*U - wall({1,0}), wall({0,-1}), 9*U - wall({0,1})}; ox = fr.xl; oy = fr.yl;
        }
        rays.clear();
        i64 scale = (k == 4 || k == 2) ? 2000000 : (k == 1 ? 125000 : 10000000);
        for (auto v : getDirs(k)) { auto [x, y] = a.ends(v.smul(scale)); rays.push_back(x); rays.push_back(y); }
    }
};

struct FastLine {
    bool xp, yp;
    u64 x, y;
    u128 h;
    bool ok(u64 xpV, u64 xmV, u64 ypV, u64 ymV) const {
        u128 lhs = addu128(mulu128(xp ? xpV : xmV, x), mulu128(yp ? ypV : ymV, y));
        return leu128(h, lhs);
    }
};

static inline u64 toNat(i64 v) { return v > 0 ? (u64)v : 0ULL; }

struct RayStep { V m; int iv, iw; };
struct RayCert {
    vector<RayStep> upInit;
    int iv1 = 0, iw1 = 0;
    vector<RayStep> dnInit;
    int iv2 = 0, iw2 = 0;
};

struct LineRaw { V n; i64 h; };

static inline pair<i64,i64> pickLower(const vector<pair<V,V>>& ps, V n, V m, int idx) {
    if (idx < 0 || idx >= (int)ps.size()) return {0, 0};
    i64 x = lowerFn(n, ps[idx]), y = lowerFn(m, ps[idx]);
    if (x >= 0 && y >= 0) return {x, y};
    return {0, 0};
}

static inline int chooseIdx(V n, V m, const vector<pair<V,V>>& ps) {
    i64 best = 0; int bi = 0;
    for (int i = 0; i < (int)ps.size(); i++) {
        i64 x = lowerFn(n, ps[i]), y = lowerFn(m, ps[i]);
        if (x >= 0 && y >= 0 && x + y > best) { best = x + y; bi = i; }
    }
    return bi;
}

vector<V> halfRays(const vector<V>& rs) {
    vector<V> v; v.push_back({0, 10000000});
    for (auto r : rs) if (r.y > 0) v.push_back(r);
    sort(v.begin(), v.end(), [](V p, V q) { return p.det(q) > 0; });
    vector<V> u;
    for (auto r : v) if (u.empty() || u.back().det(r) != 0) u.push_back(r);
    return u;
}

FastLine toFastLine(const LineRaw& s) {
    FastLine f;
    f.xp = (s.n.x >= 0);
    f.yp = (s.n.y >= 0);
    f.x = (u64)llabs(s.n.x);
    f.y = (u64)llabs(s.n.y);
    i128 sum = add128(i128::from(s.h), mul128(900000000LL, (i64)(f.x + f.y)));
    if (sum.hi < 0) f.h = {0, 0};
    else f.h = {sum.lo, (u64)sum.hi};
    return f;
}

void buildCertAndFast(const ArcData& a1, const ArcData& a2, RayCert& rc, vector<FastLine>& fls) {
    rc.upInit.clear(); rc.dnInit.clear(); fls.clear();
    vector<V> rs = a1.rays;
    for (auto r : a2.rays) rs.push_back(r.neg());
    V ex = {10000000, 0};
    auto up = halfRays(rs);
    vector<V> rsNeg; rsNeg.reserve(rs.size());
    for (auto r : rs) rsNeg.push_back(r.neg());
    auto dn = halfRays(rsNeg);
    for (auto& r : dn) r = r.neg();

    auto runPath = [&](V startN, const vector<V>& ms, V endN, vector<RayStep>& outSteps, int& outIv, int& outIw) {
        V n = startN; i64 z = 200000000LL * U;
        for (auto m : ms) {
            int iv = chooseIdx(n, m, a1.cloud);
            int iw = chooseIdx(n.neg(), m.neg(), a2.cloud);
            outSteps.push_back({m, iv, iw});
            auto x = pickLower(a1.cloud, n, m, iv);
            auto y = pickLower(a2.cloud, n.neg(), m.neg(), iw);
            assert(n.det(m) > 0);
            fls.push_back(toFastLine({n, min(z, x.first + y.first)}));
            n = m; z = x.second + y.second;
        }
        int iv = chooseIdx(n, endN, a1.cloud);
        int iw = chooseIdx(n.neg(), endN.neg(), a2.cloud);
        outIv = iv; outIw = iw;
        auto x = pickLower(a1.cloud, n, endN, iv);
        auto y = pickLower(a2.cloud, n.neg(), endN.neg(), iw);
        assert(n.det(endN) > 0);
        fls.push_back(toFastLine({n, min(z, x.first + y.first)}));
        fls.push_back(toFastLine({endN, x.second + y.second}));
    };
    runPath(ex, up, ex.neg(), rc.upInit, rc.iv1, rc.iw1);
    runPath(ex.neg(), dn, ex, rc.dnInit, rc.iv2, rc.iw2);
}

static inline bool checkRectFailFast(const vector<FastLine>& ls, i64 dxMin, i64 dxMax, i64 dyMin, i64 dyMax) {
    u64 xp = toNat(dxMax + 900000000LL);
    u64 xm = toNat(-dxMin + 900000000LL);
    u64 yp = toNat(dyMax + 900000000LL);
    u64 ym = toNat(-dyMin + 900000000LL);
    for (auto& f : ls) if (f.ok(xp, xm, yp, ym)) return false;
    return true;
}

// BigBitset for padded Nat bitmasks & hex serialization
struct BigBits {
    vector<u64> w;
    void clear() { w.clear(); }
    void ensureWords(size_t n) { if (w.size() < n) w.resize(n, 0); }
    void trim() { while (!w.empty() && w.back() == 0) w.pop_back(); }
    bool isZero() const { for (u64 x : w) if (x) return false; return true; }
    void setBit(uint64_t b) {
        size_t wi = (size_t)(b >> 6);
        ensureWords(wi + 1);
        w[wi] |= 1ULL << (b & 63);
    }
    bool testBit(uint64_t b) const {
        size_t wi = (size_t)(b >> 6);
        return wi < w.size() && ((w[wi] >> (b & 63)) & 1ULL);
    }
    void setRange(uint64_t start, uint64_t len) {
        if (len == 0) return;
        uint64_t end = start + len;
        ensureWords((size_t)((end + 63) >> 6));
        for (uint64_t b = start; b < end; ) {
            size_t wi = (size_t)(b >> 6);
            uint64_t bit = b & 63;
            uint64_t take = min(64 - bit, end - b);
            u64 mask = (take == 64) ? ~0ULL : (((1ULL << take) - 1ULL) << bit);
            w[wi] |= mask;
            b += take;
        }
    }
    void orWith(const BigBits& o) {
        ensureWords(o.w.size());
        for (size_t i = 0; i < o.w.size(); i++) w[i] |= o.w[i];
    }
    void orShifted(const BigBits& o, uint64_t shift) {
        if (o.isZero()) return;
        size_t wsh = (size_t)(shift >> 6);
        unsigned bsh = (unsigned)(shift & 63);
        ensureWords(o.w.size() + wsh + 1);
        if (bsh == 0) {
            for (size_t i = 0; i < o.w.size(); i++) w[i + wsh] |= o.w[i];
        } else {
            for (size_t i = 0; i < o.w.size(); i++) {
                w[i + wsh] |= (o.w[i] << bsh);
                w[i + wsh + 1] |= (o.w[i] >> (64 - bsh));
            }
        }
        trim();
    }
    bool operator==(const BigBits& o) const {
        size_t n = max(w.size(), o.w.size());
        for (size_t i = 0; i < n; i++) {
            u64 a = i < w.size() ? w[i] : 0;
            u64 b = i < o.w.size() ? o.w[i] : 0;
            if (a != b) return false;
        }
        return true;
    }
    string toHex() const {
        size_t top = w.size();
        while (top > 0 && w[top - 1] == 0) top--;
        if (top == 0) return "0";
        char buf[32];
        string out = "0x";
        out.reserve(2 + top * 16);
        snprintf(buf, sizeof(buf), "%llx", (unsigned long long)w[top - 1]);
        out += buf;
        for (size_t i = top - 1; i > 0; i--) {
            snprintf(buf, sizeof(buf), "%016llx", (unsigned long long)w[i - 1]);
            out += buf;
        }
        return out;
    }
};

struct Col {
    int arcIdx, ix;
    i64 xl, xh, yl, yh;
    int iy0, len, cellStart;
    uint64_t base = 0;
    bool clippedX = false, clippedY = false;
    R box(i64 step, int t) const { return {xl, xh, yl + (i64)t * step, yh + (i64)t * step}; }
};
struct Cell { int arcIdx, colIdx, ix, iy, t; R box; };

struct BitMat {
    int n1 = 0, n2 = 0, w = 0;
    vector<u64> bits;
    u64* row(int i) { return bits.data() + (size_t)i * w; }
    const u64* row(int i) const { return bits.data() + (size_t)i * w; }
    void initAllOne(int a, int b) {
        n1 = a; n2 = b; w = (b + 63) / 64;
        bits.assign((size_t)n1 * w, ~0ULL);
        if (b % 64 != 0) {
            u64 tail = (1ULL << (b % 64)) - 1ULL;
            for (int i = 0; i < n1; i++) row(i)[w - 1] = tail;
        }
    }
    void clearBit(int i, int j) { row(i)[j >> 6] &= ~(1ULL << (j & 63)); }
    bool getBit(int i, int j) const { return (row(i)[j >> 6] >> (j & 63)) & 1ULL; }
};

struct BitSet {
    int w = 0; vector<u64> d;
    int popcount() const { int c = 0; for (int i = 0; i < w; i++) c += std::popcount(d[i]); return c; }
    bool test(int i) const { return (d[i >> 6] >> (i & 63)) & 1ULL; }
};

struct ShapeLevel {
    vector<ArcData> arcs;
    vector<Col> cols;
    vector<Cell> cells;
    vector<vector<int>> colsByArc;
    uint64_t totalBits = 0;
};

void buildColsAndLayout(ShapeLevel& sl, i64 stepX, i64 stepY, uint64_t pad) {
    sl.cols.clear();
    sort(sl.cells.begin(), sl.cells.end(), [](const Cell& a, const Cell& b) {
        if (a.arcIdx != b.arcIdx) return a.arcIdx < b.arcIdx;
        if (a.ix != b.ix) return a.ix < b.ix;
        return a.iy < b.iy;
    });
    int n = (int)sl.cells.size(), i = 0;
    while (i < n) {
        int ai = sl.cells[i].arcIdx, ix = sl.cells[i].ix, j = i;
        while (j < n && sl.cells[j].arcIdx == ai && sl.cells[j].ix == ix) j++;
        i64 ox = sl.arcs[ai].ox, oy = sl.arcs[ai].oy;
        R fr = sl.arcs[ai].fr;
        i64 xl = max(ox + (i64)ix * stepX, fr.xl), xh = min(ox + (i64)(ix + 1) * stepX, fr.xh);
        bool cX = (xl > ox + (i64)ix * stepX) || (xh < ox + (i64)(ix + 1) * stepX);
        int p = i;
        while (p < j) {
            i64 uyl = oy + (i64)sl.cells[p].iy * stepY, uyh = oy + (i64)(sl.cells[p].iy + 1) * stepY;
            bool isClipY = (sl.cells[p].box.yl > uyl || sl.cells[p].box.yh < uyh);
            int q = p + 1;
            if (!isClipY) {
                while (q < j && (q - p) < (int)(pad + 1) && sl.cells[q].iy == sl.cells[q - 1].iy + 1) {
                    i64 qyl = oy + (i64)sl.cells[q].iy * stepY, qyh = oy + (i64)(sl.cells[q].iy + 1) * stepY;
                    if (sl.cells[q].box.yl > qyl || sl.cells[q].box.yh < qyh) break;
                    q++;
                }
            }
            int colIdx = (int)sl.cols.size();
            Col c;
            c.arcIdx = ai; c.ix = ix; c.xl = xl; c.xh = xh;
            c.yl = isClipY ? sl.cells[p].box.yl : uyl;
            c.yh = isClipY ? sl.cells[p].box.yh : uyh;
            c.iy0 = sl.cells[p].iy; c.len = q - p; c.cellStart = p;
            c.clippedX = cX; c.clippedY = isClipY;
            sl.cols.push_back(c);
            for (int t = 0; t < c.len; t++) { sl.cells[p + t].colIdx = colIdx; sl.cells[p + t].t = t; }
            p = q;
        }
        i = j;
    }
    sl.colsByArc.assign(sl.arcs.size(), {});
    for (int ci = 0; ci < (int)sl.cols.size(); ci++) sl.colsByArc[sl.cols[ci].arcIdx].push_back(ci);
    uint64_t curBit = 0;
    for (int ai = 0; ai < (int)sl.arcs.size(); ai++) {
        sl.arcs[ai].bitStart = curBit;
        for (int ci : sl.colsByArc[ai]) {
            sl.cols[ci].base = curBit + pad;
            curBit = sl.cols[ci].base + (uint64_t)sl.cols[ci].len;
        }
    }
    sl.totalBits = curBit;
}

// Bytecode recording
struct BCWriter {
    vector<u16> words;
    void emit(u16 w) { words.push_back(w); }
    void emitZero(int v) { emit((u16)(1 | (v << 3))); }
    void emitSplit(int u) { emit((u16)(2 | (u << 3))); }
    void emitEndSplit() { emit(0); }
    void emitSetCol(int cIdx) {
        if (cIdx < 8192) emit((u16)(3 | (cIdx << 3)));
        else { emit(7); assert(cIdx < 65536); emit((u16)cIdx); }
    }
    void emitDead(int t, int v) { emit((u16)(4 | (t << 3) | (v << 8))); }
    void emitDeadRange(int tLo, int tHi, int v) { emit((u16)(5 | (tLo << 3) | (tHi << 8) | (v << 13))); }
    void emitStep(int t, int targets) { emit((u16)(6 | (t << 3) | (targets << 8))); }
    vector<BigBits> toChunks512() const {
        vector<BigBits> out;
        for (size_t i = 0; i < words.size(); i += 32) {
            BigBits bb;
            bb.w.assign(8, 0);
            size_t cnt = min((size_t)32, words.size() - i);
            for (size_t j = 0; j < cnt; j++) {
                bb.w[j >> 2] |= ((u64)words[i + j]) << ((j & 3) * 16);
            }
            bb.trim();
            out.push_back(std::move(bb));
        }
        return out;
    }
};

struct GeoWriter {
    vector<u64> words;
    void push(u64 w) { words.push_back(w); }
    vector<BigBits> toChunks512() const {
        vector<BigBits> out;
        for (size_t i = 0; i < words.size(); i += 8) {
            BigBits bb;
            bb.w.assign(8, 0);
            size_t cnt = min((size_t)8, words.size() - i);
            for (size_t j = 0; j < cnt; j++) bb.w[j] = words[i + j];
            bb.trim();
            out.push_back(std::move(bb));
        }
        return out;
    }
};

static int scanBranchLoopMax(const vector<u16>& words, size_t& pos, int depth, int& maxBr) {
    assert(depth >= 0);
    int steps = 0;
    while (true) {
        assert(pos < words.size());
        u16 w = words[pos++];
        steps++;
        int op = w & 7;
        if (op == 0) break;
        if (op == 3) {
        } else if (op == 7) {
            assert(pos < words.size());
            pos++;
        } else if (op == 4 || op == 5) {
        } else if (op == 6) {
            assert(pos < words.size());
            u16 nw = words[pos++];
            int nop = nw & 7;
            if (nop == 1) {
            } else if (nop == 2) {
                scanBranchLoopMax(words, pos, depth - 1, maxBr);
            } else {
                assert(false);
            }
        } else {
            assert(false);
        }
    }
    if (steps > maxBr) maxBr = steps;
    return steps;
}

static int computeMaxBrFuel(const vector<u16>& words) {
    size_t pos = 0;
    int maxBr = 1;
    scanBranchLoopMax(words, pos, 8, maxBr);
    assert(pos == words.size());
    return maxBr + 2;
}

struct Target { i64 x, y, c, s; bool f; };
Target goalA(bool two) { return two ? Target{550,350,4,-3,false} : Target{650,650,5,0,false}; }
Target goalC(bool two) { return two ? Target{650,800,5,0,false} : Target{460,230,4,-3,false}; }
Target goalG(bool two) { return two ? Target{775,600,-5,0,false} : Target{680,315,-4,3,true}; }
Target goalF() { return {800,125,0,5,false}; }
Target goalD() { return {225,150,5,0,false}; }
Target goalB() { return {100,400,5,0,false}; }
Target goalE() { return {200,700,5,0,false}; }

bool closeDir(Target t, Arc a, i64 m, i64 j) {
    V u = a.num(j);
    return le128(mul128((2*m-1)*5, a.den(j)), mul128(2*m, t.c*u.x + t.s*u.y));
}
bool nearBox(Target t, i64 e, i64 m, Arc a, R r) {
    return a.f == t.f && t.x*1000000 - e <= r.xl && r.xh <= t.x*1000000 + e &&
           t.y*1000000 - e <= r.yl && r.yh <= t.y*1000000 + e &&
           closeDir(t, a, m, a.i) && closeDir(t, a, m, a.last());
}

// Geo structures matching KernelCore.lean
struct BoxRectC { i64 rx0, rx1, ry0, ry1; };
struct UniStripC { i64 dx, uyLo, uyHi; };
struct StripCmdC { uint64_t c2Base; int c2Skip; bool useClip; int clipId; i64 lo, hi; };
struct TargetArcCertC {
    int a2Idx;
    int a2Skip;
    RayCert rayCert;
    vector<UniStripC> uniStrips;
    vector<BoxRectC> clipRects;
    vector<pair<int, vector<StripCmdC>>> colSlices;
    long long costWeight = 0;
};
struct SourceArcCertC {
    int a1Idx;
    int a1Skip;
    vector<int> srcColIdxs;
    vector<TargetArcCertC> targets;
    long long costWeight = 0;
};

struct UnsatSubChunkC {
    vector<BigBits> chunks512;
    BigBits expectedCov;
    long long ands = 0;
    int brFuel = 0;
};
struct ProofNode {
    bool isStep = false;
    UnsatSubChunkC sub;
    int colIdx = 0, t = 0, targets = 0, uNext = 0;
    array<BigBits, 7> sNext;
    BigBits covNext;
    BigBits bitCov;
    vector<ProofNode> children;
    long long ands = 0;
    const BigBits& cov() const { return isStep ? bitCov : sub.expectedCov; }
};
struct UnsatChunkC {
    vector<ProofNode> nodes;
    BigBits expectedCov;
    long long ands = 0;
};
struct UnsatStepC {
    string name;
    int u = 0;
    bool symFG = true;
    array<int, 7> modes{}; // 0=all, 1=keep, 2=dead, 3=keepF, 4=deadF, 5=deadG
    bool trivialZero = false;
    int zeroVar = 0;
    vector<UnsatChunkC> chunks;
};

// Emit T16<string> LSB-first
void writeT16Nat(ostream& os, const vector<string>& vals, int depth, size_t base, size_t stride, int indent) {
    if (depth == 0) {
        if (base < vals.size() && vals[base] != "0") os << ".leaf " << vals[base];
        else os << ".leaf 0";
        return;
    }
    bool allZero = true;
    for (size_t idx = base; idx < vals.size(); idx += stride) {
        if (vals[idx] != "0") { allZero = false; break; }
    }
    if (allZero) { os << ".leaf 0"; return; }
    os << ".node\n";
    for (int k = 0; k < 16; k++) {
        os << string(indent + 2, ' ') << "(";
        writeT16Nat(os, vals, depth - 1, base + (size_t)k * stride, stride * 16, indent + 2);
        os << ")";
        if (k < 15) os << "\n";
    }
}

void writeT16Generic(ostream& os, const vector<string>& vals, const string& defVal, int depth, size_t base, size_t stride) {
    if (depth == 0) {
        if (base < vals.size()) os << ".leaf (" << vals[base] << ")";
        else os << ".leaf (" << defVal << ")";
        return;
    }
    bool allDef = true;
    for (size_t idx = base; idx < vals.size(); idx += stride) {
        if (vals[idx] != defVal) { allDef = false; break; }
    }
    if (allDef) { os << ".leaf (" << defVal << ")"; return; }
    os << ".node";
    for (int k = 0; k < 16; k++) {
        os << " (";
        writeT16Generic(os, vals, defVal, depth - 1, base + (size_t)k * stride, stride * 16);
        os << ")";
    }
}

int treeDepth(size_t n) {
    if (n <= 1) return 0;
    int d = 0; size_t cap = 1;
    while (cap < n) { cap *= 16; d++; }
    return d;
}

string fmtInt(i64 x) {
    if (x < 0) return "(" + to_string(x) + ")";
    return to_string(x);
}
string fmtBool(bool b) { return b ? "true" : "false"; }
string fmtArc(const Arc& a) {
    return "⟨" + to_string(a.q) + "," + fmtBool(a.f) + "," + to_string(a.i) + "," + to_string(a.d) + "⟩";
}
string fmtCol(const Col& c, const Arc& a) {
    return "⟨" + fmtArc(a) + "," + fmtInt(c.xl) + "," + fmtInt(c.xh) + "," +
           fmtInt(c.yl) + "," + fmtInt(c.yh) + "," + fmtInt(c.ix) + "," + fmtInt(c.iy0) + "," +
           to_string(c.len) + "," + to_string(c.base) + "⟩";
}
string fmtV(V v) { return "⟨" + fmtInt(v.x) + "," + fmtInt(v.y) + "⟩"; }

// Exact Lean mirror of verifySourceArcLoop + buildArcSlice for C++ self-check!
BigBits evalGeoPairInCpp(int k1, int k2, i64 stepX, i64 stepY, uint64_t pad,
                         const ShapeLevel& sl1, const ShapeLevel& sl2,
                         const vector<SourceArcCertC>& certs,
                         const vector<BigBits>& expectedTrees,
                         BigBits& outCov) {
    outCov.clear();
    for (const auto& sc : certs) {
        int curA1 = sc.a1Idx;
        assert(curA1 >= 0 && curA1 < (int)sl1.arcs.size());
        const ArcData& g1 = sl1.arcs[curA1];
        int ns = (int)sc.srcColIdxs.size();
        vector<BigBits> accs(ns);
        int curA2 = 0;
        uint64_t minArcBit = 0;
        for (const auto& tc : sc.targets) {
            curA2 += tc.a2Skip;
            assert(curA2 == tc.a2Idx && curA2 < (int)sl2.arcs.size());
            const ArcData& g2 = sl2.arcs[curA2];
            assert(minArcBit <= g2.bitStart);
            // Recompute FastLines from RayCert exactly like certFList!
            vector<FastLine> fls;
            {
                V ex = {10000000, 0};
                auto runP = [&](V n, const vector<RayStep>& init, V endN, int ivE, int iwE) {
                    i64 z = 200000000LL * U;
                    for (auto& st : init) {
                        auto x = pickLower(g1.cloud, n, st.m, st.iv);
                        auto y = pickLower(g2.cloud, n.neg(), st.m.neg(), st.iw);
                        assert(n.det(st.m) > 0);
                        fls.push_back(toFastLine({n, min(z, x.first + y.first)}));
                        n = st.m; z = x.second + y.second;
                    }
                    auto x = pickLower(g1.cloud, n, endN, ivE);
                    auto y = pickLower(g2.cloud, n.neg(), endN.neg(), iwE);
                    assert(n.det(endN) > 0);
                    fls.push_back(toFastLine({n, min(z, x.first + y.first)}));
                    fls.push_back(toFastLine({endN, x.second + y.second}));
                };
                runP(ex, tc.rayCert.upInit, ex.neg(), tc.rayCert.iv1, tc.rayCert.iw1);
                runP(ex.neg(), tc.rayCert.dnInit, ex, tc.rayCert.iv2, tc.rayCert.iw2);
            }
            i64 dox = g2.ox - g1.ox, doy = g2.oy - g1.oy;
            for (const auto& u : tc.uniStrips) {
                i64 rx0 = dox + (u.dx - 1)*stepX, rx1 = dox + (u.dx + 1)*stepX;
                i64 ry0 = doy + (u.uyLo - 1)*stepY, ry1 = doy + (u.uyHi + 1)*stepY;
                assert(rx0 >= -900000000LL && ry0 >= -900000000LL && ry1 >= -900000000LL);
                bool ok = checkRectFailFast(fls, rx0, rx1, ry0, ry1);
                assert(ok);
            }
            bool hasClip = !tc.clipRects.empty();
            if (hasClip) {
                for (const auto& r : tc.clipRects) {
                    assert(r.rx0 >= -900000000LL && r.rx1 >= -900000000LL && r.ry0 >= -900000000LL && r.ry1 >= -900000000LL);
                    bool ok = checkRectFailFast(fls, r.rx0, r.rx1, r.ry0, r.ry1);
                    assert(ok);
                }
            }
            const auto& cols2Idx = sl2.colsByArc[curA2];
            int prevLocal = -1;
            for (const auto& [locIdx, cmds] : tc.colSlices) {
                assert(locIdx > prevLocal && locIdx < ns);
                prevLocal = locIdx;
                const Col& c1 = sl1.cols[sc.srcColIdxs[locIdx]];
                int pos2 = 0, uPos = 0;
                uint64_t minB = 0;
                BigBits slice;
                for (const auto& cmd : cmds) {
                    pos2 += cmd.c2Skip;
                    assert(pos2 < (int)cols2Idx.size());
                    const Col& c2 = sl2.cols[cols2Idx[pos2]];
                    assert(c2.base == cmd.c2Base);
                    assert(c2.base >= pad && c2.base - pad >= g2.bitStart && c2.base - pad >= minB);
                    if (!cmd.useClip) {
                        i64 dx = (i64)c2.ix - c1.ix;
                        while (uPos < (int)tc.uniStrips.size() && tc.uniStrips[uPos].dx < dx) uPos++;
                        assert(uPos < (int)tc.uniStrips.size() && tc.uniStrips[uPos].dx == dx);
                        i64 dIy = (i64)c2.iy0 - c1.iy0;
                        assert(tc.uniStrips[uPos].uyLo <= cmd.lo + dIy && cmd.hi + dIy <= tc.uniStrips[uPos].uyHi);
                    } else {
                        assert(hasClip && cmd.clipId < (int)tc.clipRects.size());
                        const auto& r = tc.clipRects[cmd.clipId];
                        assert(r.rx0 <= c2.xl - c1.xh && c2.xh - c1.xl <= r.rx1);
                        assert(r.ry0 <= (c2.yl - c1.yh) + cmd.lo * stepY && (c2.yh - c1.yl) + cmd.hi * stepY <= r.ry1);
                    }
                    assert(-(i64)pad <= cmd.lo && cmd.lo <= cmd.hi && cmd.hi < c2.len);
                    uint64_t startPos = (uint64_t)((i64)c2.base + cmd.lo);
                    assert(startPos >= g2.bitStart);
                    slice.setRange(startPos - g2.bitStart, (uint64_t)(cmd.hi - cmd.lo + 1));
                    minB = c2.base + (uint64_t)c2.len;
                    pos2++;
                }
                accs[locIdx].orShifted(slice, g2.bitStart);
            }
            minArcBit = cols2Idx.empty() ? g2.bitStart : (sl2.cols[cols2Idx.back()].base + (uint64_t)sl2.cols[cols2Idx.back()].len);
            curA2++;
        }
        for (int j = 0; j < ns; j++) {
            int cIdx = sc.srcColIdxs[j];
            assert(accs[j] == expectedTrees[cIdx]);
            outCov.setBit((uint64_t)cIdx);
        }
    }
    return outCov;
}

// Global per-level working data
BitMat M[6][6];

int solveAndRecord(const array<ShapeLevel, 6>& cur, array<BitSet, 7>& S, int assignedMask, bool symFG,
                   BCWriter& bc, vector<char> colUsed[6][6], vector<char> arcPairUsed[6][6],
                   const int naGlob[6], long long& andsOut) {
    for (int v = 0; v < 7; v++) if (!(assignedMask & (1 << v)) && S[v].popcount() == 0) {
        bc.emitZero(v);
        return 1 << v;
    }
    int u = -1;
    for (int v = 0; v < 7; v++) if (!(assignedMask & (1 << v)) && S[v].popcount() == 1) { u = v; break; }
    if (u == -1) {
        double bestScore = 1e18; static constexpr double wt[4] = {1.0, 1.1, 1.0, 1.3};
        for (int v = 0; v < 4; v++) if (!(assignedMask & (1 << v))) {
            double sc = S[v].popcount() * wt[v];
            if (sc < bestScore) { bestScore = sc; u = v; }
        }
    }
    if (u == -1) {
        int remCnt = 0;
        for (int v = 0; v < 7; v++) if (!(assignedMask & (1 << v))) remCnt++;
        assert(remCnt >= 2);
        if (remCnt == 2) {
            int bcCnt = 1e9;
            for (int v = 0; v < 7; v++) if (!(assignedMask & (1 << v))) {
                int c = S[v].popcount(); if (c < bcCnt) { bcCnt = c; u = v; }
            }
        } else {
            double bs = 1e18;
            for (int v = 4; v < 7; v++) if (!(assignedMask & (1 << v))) {
                double sc = S[v].popcount() * (v == 6 ? 1.5 : 1.0);
                if (sc < bs) { bs = sc; u = v; }
            }
        }
    }
    bc.emitSplit(u);
    int ku = varShape[u], usedMask = (1 << u);
    int nextAssigned = assignedMask | (1 << u);
    int rem[6], nRem = 0;
    for (int v = 0; v < 7; v++) if (!(nextAssigned & (1 << v))) rem[nRem++] = v;
    sort(rem, rem + nRem, [&](int a, int b) { return S[a].popcount() < S[b].popcount(); });

    auto markKillsLocal = [&](int kv, int idx, const BitSet& sv) {
        int a1 = cur[ku].cells[idx].arcIdx;
        int na2 = naGlob[kv];
        const u64* row = M[ku][kv].row(idx);
        for (int wi = 0; wi < sv.w; wi++) {
            u64 killed = sv.d[wi] & ~row[wi];
            while (killed) {
                int j = (wi << 6) + countr_zero(killed);
                killed &= killed - 1;
                int a2 = cur[kv].cells[j].arcIdx;
                arcPairUsed[ku][kv][(size_t)a1 * na2 + a2] = 1;
            }
        }
    };

    const auto& cols = cur[ku].cols;
    for (int ci = 0; ci < (int)cols.size(); ci++) {
        const Col& col = cols[ci];
        int live[64], nLive = 0;
        for (int t = 0; t < col.len; t++) {
            int idx = col.cellStart + t;
            if (S[u].test(idx)) live[nLive++] = t;
        }
        if (nLive == 0) continue;
        bc.emitSetCol(ci);

        int pos = 0;
        while (pos < nLive) {
            int t0 = live[pos], idx0 = col.cellStart + t0;
            int bestEnd = -1, bestV = -1;
            if (nLive - pos >= 2) {
                for (int ri = 0; ri < nRem; ri++) {
                    int v = rem[ri], kv = varShape[v];
                    if (symFG && ((u == 4 && v == 5) || (u == 5 && v == 4))) continue;
                    const u64* r0 = M[ku][kv].row(idx0);
                    int wv = S[v].w; bool hit0 = false;
                    for (int j = 0; j < wv; j++) if (S[v].d[j] & r0[j]) { hit0 = true; break; }
                    if (hit0) continue;
                    int end = pos;
                    for (int q = pos + 1; q < nLive; q++) {
                        int idxq = col.cellStart + live[q];
                        const u64* rq = M[ku][kv].row(idxq);
                        bool hitq = false;
                        for (int j = 0; j < wv; j++) if (S[v].d[j] & rq[j]) { hitq = true; break; }
                        if (!hitq) end = q; else break;
                    }
                    if (end > bestEnd) { bestEnd = end; bestV = v; }
                }
            }
            if (bestEnd > pos) {
                int tHi = live[bestEnd];
                bc.emitDeadRange(t0, tHi, bestV);
                andsOut++;
                usedMask |= (1 << bestV);
                colUsed[ku][varShape[bestV]][ci] = 1;
                markKillsLocal(varShape[bestV], idx0, S[bestV]);
                markKillsLocal(varShape[bestV], col.cellStart + tHi, S[bestV]);
                pos = bestEnd + 1;
                continue;
            }
            int killedBy = -1;
            for (int ri = 0; ri < nRem; ri++) {
                int v = rem[ri], kv = varShape[v];
                const u64* row = M[ku][kv].row(idx0);
                int wv = S[v].w; bool any = false;
                if (symFG && u == 4 && v == 5) {
                    int sw = idx0 >> 6;
                    if (sw < wv && (S[v].d[sw] & row[sw] & (~0ULL << (idx0 & 63)))) any = true;
                    for (int j = sw + 1; !any && j < wv; j++) if (S[v].d[j] & row[j]) any = true;
                } else if (symFG && u == 5 && v == 4) {
                    int ew = idx0 >> 6; u64 lm = (idx0&63)==63 ? ~0ULL : ((1ULL<<((idx0&63)+1))-1);
                    for (int j = 0; !any && j < ew; j++) if (S[v].d[j] & row[j]) any = true;
                    if (!any && ew < wv && (S[v].d[ew] & row[ew] & lm)) any = true;
                } else {
                    for (int j = 0; j < wv; j++) if (S[v].d[j] & row[j]) { any = true; break; }
                }
                if (!any) { killedBy = v; break; }
            }
            if (killedBy != -1) {
                bc.emitDead(t0, killedBy);
                andsOut++;
                usedMask |= (1 << killedBy);
                colUsed[ku][varShape[killedBy]][ci] = 1;
                markKillsLocal(varShape[killedBy], idx0, S[killedBy]);
                pos++; continue;
            }
            array<BitSet, 7> nextS = S;
            for (int ri = 0; ri < nRem; ri++) {
                int v = rem[ri], kv = varShape[v];
                const u64* row = M[ku][kv].row(idx0);
                int wv = nextS[v].w;
                if (symFG && u == 4 && v == 5) {
                    int sw = idx0 >> 6; for (int j = 0; j < sw; j++) nextS[v].d[j] = 0;
                    if (sw < wv) nextS[v].d[sw] &= row[sw] & (~0ULL << (idx0 & 63));
                    for (int j = sw + 1; j < wv; j++) nextS[v].d[j] &= row[j];
                } else if (symFG && u == 5 && v == 4) {
                    int ew = idx0 >> 6; u64 lm = (idx0&63)==63 ? ~0ULL : ((1ULL<<((idx0&63)+1))-1);
                    for (int j = 0; j < ew; j++) nextS[v].d[j] &= row[j];
                    if (ew < wv) nextS[v].d[ew] &= row[ew] & lm;
                    for (int j = ew + 1; j < wv; j++) nextS[v].d[j] = 0;
                } else {
                    for (int j = 0; j < wv; j++) nextS[v].d[j] &= row[j];
                }
            }
            size_t stepWordPos = bc.words.size();
            bc.emitStep(t0, 0); // patched after subUsed is known!
            int subUsed = solveAndRecord(cur, nextS, nextAssigned, symFG, bc, colUsed, arcPairUsed, naGlob, andsOut);
            int targets = 0;
            for (int ri = 0; ri < nRem; ri++) {
                int v = rem[ri];
                if (subUsed & (1 << v)) {
                    targets |= (1 << v);
                    andsOut++;
                    colUsed[ku][varShape[v]][ci] = 1;
                    markKillsLocal(varShape[v], idx0, S[v]);
                }
            }
            bc.words[stepWordPos] = (u16)(6 | (t0 << 3) | (targets << 8));
            usedMask |= subUsed;
            pos++;
        }
    }
    bc.emitEndSplit();
    return usedMask;
}

// Exact Lean mirror of checkBC + checkBCBranches on PADDED BigBits for C++ self-verification!
struct PaddedVM {
    const array<ShapeLevel, 6>& cur;
    const vector<BigBits> (*killTrees)[6];
    bool symFG;
    const vector<BigBits>& chunks;
    size_t chunkIdx = 0;
    int remWords = 0;
    BigBits curChunk;
    u16 pop() {
        if (remWords == 0) {
            if (chunkIdx >= chunks.size()) return 0;
            curChunk = chunks[chunkIdx++];
            remWords = 32;
        }
        u16 w = (curChunk.w.empty() ? 0 : (u16)(curChunk.w[0] & 65535ULL));
        // shift right 16
        for (size_t i = 0; i < curChunk.w.size(); i++) {
            curChunk.w[i] >>= 16;
            if (i + 1 < curChunk.w.size()) curChunk.w[i] |= (curChunk.w[i + 1] << 48);
        }
        curChunk.trim();
        remWords--;
        return w;
    }
    static BigBits bitAnd(const BigBits& a, const BigBits& b) {
        BigBits r; size_t n = min(a.w.size(), b.w.size()); r.w.resize(n);
        for (size_t i = 0; i < n; i++) r.w[i] = a.w[i] & b.w[i];
        r.trim(); return r;
    }
    static inline u64 getShlWord(const BigBits& a, size_t i, size_t wsh, unsigned bsh) {
        if (i < wsh) return 0;
        size_t si = i - wsh;
        u64 lo = (si < a.w.size()) ? a.w[si] : 0;
        if (bsh == 0) return lo;
        u64 hi = (si > 0 && si - 1 < a.w.size()) ? a.w[si - 1] : 0;
        return (lo << bsh) | (hi >> (64 - bsh));
    }
    static bool subsetShifted(const BigBits& sv, const BigBits& tc, uint64_t sh) {
        size_t wsh = (size_t)(sh >> 6);
        unsigned bsh = (unsigned)(sh & 63);
        for (size_t i = 0; i < sv.w.size(); i++) {
            u64 s = sv.w[i];
            if (!s) continue;
            u64 k = getShlWord(tc, i, wsh, bsh);
            if ((s & k) != s) return false;
        }
        return true;
    }
    static bool subsetShiftedRange(const BigBits& sv, const BigBits& tc, uint64_t sh1, uint64_t sh2) {
        size_t w1 = (size_t)(sh1 >> 6), w2 = (size_t)(sh2 >> 6);
        unsigned b1 = (unsigned)(sh1 & 63), b2 = (unsigned)(sh2 & 63);
        for (size_t i = 0; i < sv.w.size(); i++) {
            u64 s = sv.w[i];
            if (!s) continue;
            u64 k = getShlWord(tc, i, w1, b1) & getShlWord(tc, i, w2, b2);
            if ((s & k) != s) return false;
        }
        return true;
    }
    static BigBits bitSubShifted(const BigBits& sv, const BigBits& tc, uint64_t sh) {
        BigBits r; r.w.resize(sv.w.size());
        size_t wsh = (size_t)(sh >> 6);
        unsigned bsh = (unsigned)(sh & 63);
        for (size_t i = 0; i < sv.w.size(); i++) {
            u64 s = sv.w[i];
            r.w[i] = s ? (s & ~getShlWord(tc, i, wsh, bsh)) : 0;
        }
        r.trim(); return r;
    }
    static BigBits bitShl(const BigBits& a, uint64_t sh) {
        BigBits r; r.orShifted(a, sh); return r;
    }
    BigBits applySym(int u, int v, uint64_t idx, const BigBits& mask) const {
        if (!symFG) return mask;
        if (u == 4 && v == 5) {
            BigBits r = mask;
            size_t sw = (size_t)(idx >> 6);
            for (size_t i = 0; i < min(sw, r.w.size()); i++) r.w[i] = 0;
            if (sw < r.w.size()) r.w[sw] &= (~0ULL << (idx & 63));
            r.trim(); return r;
        }
        if (u == 5 && v == 4) {
            BigBits r = mask;
            size_t ew = (size_t)(idx >> 6);
            if (ew < r.w.size()) {
                u64 lm = (idx & 63) == 63 ? ~0ULL : ((1ULL << ((idx & 63) + 1)) - 1ULL);
                r.w[ew] &= lm;
                r.w.resize(ew + 1);
            }
            r.trim(); return r;
        }
        return mask;
    }
    bool checkBC(const array<BigBits, 7>& s, uint64_t brFuel, int depth) {
        assert(depth > 0);
        u16 w = pop();
        int op = w & 7;
        if (op == 1) {
            int v = (w >> 3) & 7; assert(v <= 6);
            return s[v].isZero();
        } else if (op == 2) {
            int u = (w >> 3) & 7; assert(u <= 6);
            BigBits acc;
            bool ok = checkBranches(u, s, 0, 0, 0, acc, brFuel, depth - 1);
            if (!ok) return false;
            return bitAnd(s[u], acc) == s[u];
        }
        return false;
    }
    bool checkBranches(int u, const array<BigBits, 7>& s, int colIdx, uint64_t cBase, int cLen, BigBits& acc, uint64_t brFuel, int depth) {
        uint64_t fuel = brFuel;
        while (true) {
            assert(fuel > 0);
            fuel--;
            u16 w = pop();
            int op = w & 7;
            if (op == 0) return true;
            if (op == 3 || op == 7) {
                colIdx = (op == 3) ? (w >> 3) : (int)pop();
                int ku = varShape[u];
                assert(colIdx < (int)cur[ku].cols.size());
                cBase = cur[ku].cols[colIdx].base;
                cLen = cur[ku].cols[colIdx].len;
            } else if (op == 4) {
                int t = (w >> 3) & 31, v = (w >> 8) & 7;
                assert(t < cLen && v <= 6 && v != u);
                uint64_t idx = cBase + (uint64_t)t;
                const BigBits& tc = killTrees[varShape[u]][varShape[v]][colIdx];
                if (symFG && ((u == 4 && v == 5) || (u == 5 && v == 4))) {
                    BigBits sv = applySym(u, v, idx, s[v]);
                    if (!subsetShifted(sv, tc, (uint64_t)t)) return false;
                } else {
                    if (!subsetShifted(s[v], tc, (uint64_t)t)) return false;
                }
                acc.setBit(idx);
            } else if (op == 5) {
                int tLo = (w >> 3) & 31, tHi = (w >> 8) & 31, v = (w >> 13) & 7;
                assert(tLo <= tHi && tHi < cLen && v <= 6 && v != u);
                const BigBits& tc = killTrees[varShape[u]][varShape[v]][colIdx];
                if (!subsetShiftedRange(s[v], tc, (uint64_t)tLo, (uint64_t)tHi)) return false;
                acc.setRange(cBase + (uint64_t)tLo, (uint64_t)(tHi - tLo + 1));
            } else if (op == 6) {
                int t = (w >> 3) & 31, targets = (w >> 8) & 127;
                assert(t < cLen);
                uint64_t idx = cBase + (uint64_t)t;
                array<BigBits, 7> s2 = s;
                for (int v = 0; v < 7; v++) if ((targets & (1 << v)) && v != u) {
                    const BigBits& tc = killTrees[varShape[u]][varShape[v]][colIdx];
                    if (symFG && ((u == 4 && v == 5) || (u == 5 && v == 4))) {
                        BigBits sv = applySym(u, v, idx, s[v]);
                        s2[v] = bitSubShifted(sv, tc, (uint64_t)t);
                    } else {
                        s2[v] = bitSubShifted(s[v], tc, (uint64_t)t);
                    }
                }
                if (!checkBC(s2, brFuel, depth)) return false;
                acc.setBit(idx);
            } else {
                return false;
            }
        }
    }
};

static int pickVar(const array<BitSet, 7>& S, int assignedMask) {
    for (int v = 0; v < 7; v++) if (!(assignedMask & (1 << v)) && S[v].popcount() == 1) return v;
    int u = -1;
    double bestScore = 1e18; static constexpr double wt[4] = {1.0, 1.1, 1.0, 1.3};
    for (int v = 0; v < 4; v++) if (!(assignedMask & (1 << v))) {
        double sc = S[v].popcount() * wt[v];
        if (sc < bestScore) { bestScore = sc; u = v; }
    }
    if (u != -1) return u;
    int remCnt = 0;
    for (int v = 0; v < 7; v++) if (!(assignedMask & (1 << v))) remCnt++;
    assert(remCnt >= 2);
    if (remCnt == 2) {
        int bcCnt = 1e9;
        for (int v = 0; v < 7; v++) if (!(assignedMask & (1 << v))) {
            int c = S[v].popcount(); if (c < bcCnt) { bcCnt = c; u = v; }
        }
    } else {
        double bs = 1e18;
        for (int v = 4; v < 7; v++) if (!(assignedMask & (1 << v))) {
            double sc = S[v].popcount() * (v == 6 ? 1.5 : 1.0);
            if (sc < bs) { bs = sc; u = v; }
        }
    }
    return u;
}

static BigBits toPaddedBitSet(const array<ShapeLevel, 6>& cur, int k, const BitSet& bs) {
    BigBits bb;
    int n = (int)cur[k].cells.size();
    for (int wi = 0; wi < bs.w; wi++) {
        for (u64 m = bs.d[wi]; m; m &= m - 1) {
            int idx = (wi << 6) + countr_zero(m);
            if (idx < n) {
                const Cell& c = cur[k].cells[idx];
                bb.setBit(cur[k].cols[c.colIdx].base + (uint64_t)c.t);
            }
        }
    }
    bb.trim();
    return bb;
}

static int buildProofNodesRec(
    const array<ShapeLevel, 6>& cur,
    int u, const array<BitSet, 7>& S, const array<BigBits, 7>& SPad,
    int assignedMask, bool symFG,
    long long maxSubAnd, int maxTopSteps,
    vector<char> locCol[6][6], vector<char> locArc[6][6], const int naGlob[6],
    vector<ProofNode>& outNodes, BigBits& outCov, long long& outAnds)
{
    int ku = varShape[u];
    int nextAssigned = assignedMask | (1 << u);
    int rem[6], nRem = 0;
    for (int v = 0; v < 7; v++) if (!(nextAssigned & (1 << v))) rem[nRem++] = v;
    sort(rem, rem + nRem, [&](int a, int b) { return S[a].popcount() < S[b].popcount(); });

    auto markK = [&](int kv, int idx, const BitSet& sv) {
        int a1 = cur[ku].cells[idx].arcIdx, na2 = naGlob[kv];
        const u64* row = M[ku][kv].row(idx);
        for (int wi = 0; wi < sv.w; wi++) {
            u64 killed = sv.d[wi] & ~row[wi];
            while (killed) {
                int j = (wi << 6) + countr_zero(killed); killed &= killed - 1;
                locArc[ku][kv][(size_t)a1 * na2 + cur[kv].cells[j].arcIdx] = 1;
            }
        }
    };

    struct InlineBr { int ci; vector<u16> words; BigBits cov; long long ands = 0; };
    vector<InlineBr> inlines;
    vector<ProofNode> stepNodes;
    int usedMask = (1 << u);

    int nColsU = (int)cur[ku].cols.size();
    for (int ci = 0; ci < nColsU; ci++) {
        const Col& col = cur[ku].cols[ci];
        int live[64], nLive = 0;
        for (int t = 0; t < col.len; t++)
            if (S[u].test(col.cellStart + t)) live[nLive++] = t;
        if (nLive == 0) continue;

        int pos = 0;
        while (pos < nLive) {
            int t0 = live[pos], idx0 = col.cellStart + t0;
            int bestEnd = -1, bestV = -1;
            if (nLive - pos >= 2) {
                for (int ri = 0; ri < nRem; ri++) {
                    int v = rem[ri], kv = varShape[v];
                    if (symFG && ((u==4 && v==5) || (u==5 && v==4))) continue;
                    const u64* r0 = M[ku][kv].row(idx0);
                    int wv = S[v].w; bool hit0 = false;
                    for (int j = 0; j < wv; j++) if (S[v].d[j] & r0[j]) { hit0 = true; break; }
                    if (hit0) continue;
                    int end = pos;
                    for (int q = pos + 1; q < nLive; q++) {
                        const u64* rq = M[ku][kv].row(col.cellStart + live[q]);
                        bool hitq = false;
                        for (int j = 0; j < wv; j++) if (S[v].d[j] & rq[j]) { hitq = true; break; }
                        if (!hitq) end = q; else break;
                    }
                    if (end > bestEnd) { bestEnd = end; bestV = v; }
                }
            }
            if (bestEnd > pos) {
                int tHi = live[bestEnd];
                InlineBr br; br.ci = ci; br.ands = 1;
                BCWriter bc; bc.emitDeadRange(t0, tHi, bestV);
                br.words = std::move(bc.words);
                br.cov.setRange(col.base + (uint64_t)t0, (uint64_t)(tHi - t0 + 1));
                br.cov.trim();
                inlines.push_back(std::move(br));
                usedMask |= (1 << bestV);
                locCol[ku][varShape[bestV]][ci] = 1;
                markK(varShape[bestV], idx0, S[bestV]);
                markK(varShape[bestV], col.cellStart + tHi, S[bestV]);
                pos = bestEnd + 1; continue;
            }
            int killedBy = -1;
            for (int ri = 0; ri < nRem; ri++) {
                int v = rem[ri], kv = varShape[v];
                const u64* row = M[ku][kv].row(idx0);
                int wv = S[v].w; bool any = false;
                if (symFG && u == 4 && v == 5) {
                    int sw = idx0 >> 6;
                    if (sw < wv && (S[v].d[sw] & row[sw] & (~0ULL << (idx0 & 63)))) any = true;
                    for (int j = sw + 1; !any && j < wv; j++) if (S[v].d[j] & row[j]) any = true;
                } else if (symFG && u == 5 && v == 4) {
                    int ew = idx0 >> 6; u64 lm = (idx0&63)==63 ? ~0ULL : ((1ULL<<((idx0&63)+1))-1);
                    for (int j = 0; !any && j < ew; j++) if (S[v].d[j] & row[j]) any = true;
                    if (!any && ew < wv && (S[v].d[ew] & row[ew] & lm)) any = true;
                } else {
                    for (int j = 0; j < wv; j++) if (S[v].d[j] & row[j]) { any = true; break; }
                }
                if (!any) { killedBy = v; break; }
            }
            if (killedBy != -1) {
                InlineBr br; br.ci = ci; br.ands = 1;
                BCWriter bc; bc.emitDead(t0, killedBy);
                br.words = std::move(bc.words);
                br.cov.setBit(col.base + (uint64_t)t0);
                br.cov.trim();
                inlines.push_back(std::move(br));
                usedMask |= (1 << killedBy);
                locCol[ku][varShape[killedBy]][ci] = 1;
                markK(varShape[killedBy], idx0, S[killedBy]);
                pos++; continue;
            }
            array<BitSet, 7> nextS = S;
            for (int ri = 0; ri < nRem; ri++) {
                int v = rem[ri], kv = varShape[v];
                const u64* row = M[ku][kv].row(idx0);
                int wv = nextS[v].w;
                if (symFG && u == 4 && v == 5) {
                    int sw = idx0 >> 6; for (int j=0;j<sw;j++) nextS[v].d[j]=0;
                    if (sw < wv) nextS[v].d[sw] &= row[sw] & (~0ULL << (idx0 & 63));
                    for (int j=sw+1;j<wv;j++) nextS[v].d[j] &= row[j];
                } else if (symFG && u == 5 && v == 4) {
                    int ew = idx0 >> 6; u64 lm = (idx0&63)==63 ? ~0ULL : ((1ULL<<((idx0&63)+1))-1);
                    for (int j=0;j<ew;j++) nextS[v].d[j] &= row[j];
                    if (ew < wv) nextS[v].d[ew] &= row[ew] & lm;
                    for (int j=ew+1;j<wv;j++) nextS[v].d[j]=0;
                } else {
                    for (int j=0;j<wv;j++) nextS[v].d[j] &= row[j];
                }
            }
            // Dry-run solveAndRecord to measure AND count (marks used cols/arcs cleanly if <= maxSubAnd)
            BCWriter bc;
            long long bAnds = 0;
            bc.emitStep(t0, 0);
            int subUsed = solveAndRecord(cur, nextS, nextAssigned, symFG, bc, locCol, locArc, naGlob, bAnds);
            if (bAnds <= maxSubAnd) {
                int targets = 0;
                for (int ri = 0; ri < nRem; ri++) {
                    int v = rem[ri];
                    if (subUsed & (1 << v)) {
                        targets |= (1 << v); bAnds++;
                        locCol[ku][varShape[v]][ci] = 1;
                        markK(varShape[v], idx0, S[v]);
                    }
                }
                bc.words[0] = (u16)(6 | (t0 << 3) | (targets << 8));
                InlineBr br; br.ci = ci; br.ands = bAnds;
                br.words = std::move(bc.words);
                br.cov.setBit(col.base + (uint64_t)t0);
                br.cov.trim();
                inlines.push_back(std::move(br));
                usedMask |= subUsed;
            } else {
                // Recursive .step split! Narrow all rem vars so sNext is 100% exact before recursing!
                ProofNode sn;
                sn.isStep = true;
                sn.colIdx = ci;
                sn.t = t0;
                sn.targets = 0;
                sn.sNext = SPad;
                for (int ri = 0; ri < nRem; ri++) {
                    int v = rem[ri];
                    sn.targets |= (1 << v);
                    sn.sNext[v] = toPaddedBitSet(cur, varShape[v], nextS[v]);
                    locCol[ku][varShape[v]][ci] = 1;
                    markK(varShape[v], idx0, S[v]);
                }
                sn.uNext = pickVar(nextS, nextAssigned);
                sn.bitCov.setBit(col.base + (uint64_t)t0);
                sn.bitCov.trim();
                long long childAnds = 0;
                int childUsed = buildProofNodesRec(cur, sn.uNext, nextS, sn.sNext, nextAssigned, symFG,
                    maxSubAnd, maxTopSteps, locCol, locArc, naGlob, sn.children, sn.covNext, childAnds);
                sn.ands = childAnds + nRem;
                usedMask |= sn.targets | childUsed;
                stepNodes.push_back(std::move(sn));
            }
            pos++;
        }
    }

    // Pack inline branches into small UnsatSubChunkC leaves
    BCWriter curW;
    BigBits curCov;
    long long curAnds = 0;
    int curCi = -1;
    int curTopSteps = 0;
    auto flushSub = [&]() {
        if (curW.words.empty()) return;
        curW.emitEndSplit();
        ProofNode pn;
        pn.isStep = false;
        pn.sub.brFuel = computeMaxBrFuel(curW.words);
        pn.sub.chunks512 = curW.toChunks512();
        pn.sub.expectedCov = curCov; pn.sub.expectedCov.trim();
        pn.sub.ands = curAnds;
        pn.ands = curAnds;
        outCov.orWith(pn.sub.expectedCov);
        outAnds += curAnds;
        outNodes.push_back(std::move(pn));
        curW.words.clear(); curCov.clear(); curAnds = 0; curCi = -1; curTopSteps = 0;
    };
    for (const auto& br : inlines) {
        if (!curW.words.empty() && (curAnds + br.ands > maxSubAnd || curTopSteps >= maxTopSteps)) flushSub();
        if (br.ci != curCi) {
            curW.emitSetCol(br.ci);
            curCi = br.ci;
            curTopSteps++;
        }
        curW.words.insert(curW.words.end(), br.words.begin(), br.words.end());
        curCov.orWith(br.cov);
        curAnds += br.ands;
        curTopSteps++;
    }
    flushSub();
    for (auto& sn : stepNodes) {
        outCov.orWith(sn.bitCov);
        outAnds += sn.ands;
        outNodes.push_back(std::move(sn));
    }
    outCov.trim();
    return usedMask;
}

static void verifyProofNode(
    const array<ShapeLevel, 6>& cur, const vector<BigBits> (*killTrees)[6],
    bool symFG, int u, const array<BigBits, 7>& S_pad, const ProofNode& pn,
    long long& maxLeafAnds)
{
    if (!pn.isStep) {
        if (pn.sub.ands > maxLeafAnds) maxLeafAnds = pn.sub.ands;
        PaddedVM vm{cur, killTrees, symFG, pn.sub.chunks512};
        BigBits acc;
        bool ok = vm.checkBranches(u, S_pad, 0, 0, 0, acc, (uint64_t)pn.sub.brFuel, 8);
        assert(ok);
        assert(acc == pn.sub.expectedCov);
    } else {
        int ku = varShape[u];
        assert(pn.colIdx >= 0 && pn.colIdx < (int)cur[ku].cols.size());
        const Col& col = cur[ku].cols[pn.colIdx];
        assert(pn.t >= 0 && pn.t < col.len);
        uint64_t idx = col.base + (uint64_t)pn.t;
        BigBits expectedBit; expectedBit.setBit(idx); expectedBit.trim();
        assert(pn.bitCov == expectedBit);
        PaddedVM vm{cur, killTrees, symFG, {}};
        array<BigBits, 7> computed = S_pad;
        for (int v = 0; v < 7; v++) if ((pn.targets & (1 << v)) && v != u) {
            const BigBits& tc = killTrees[ku][varShape[v]][pn.colIdx];
            if (symFG && ((u == 4 && v == 5) || (u == 5 && v == 4))) {
                BigBits sv = vm.applySym(u, v, idx, S_pad[v]);
                computed[v] = PaddedVM::bitSubShifted(sv, tc, (uint64_t)pn.t);
            } else {
                computed[v] = PaddedVM::bitSubShifted(S_pad[v], tc, (uint64_t)pn.t);
            }
        }
        for (int v = 0; v < 7; v++) assert(computed[v] == pn.sNext[v]);
        BigBits cCov;
        for (const auto& ch : pn.children) {
            verifyProofNode(cur, killTrees, symFG, pn.uNext, pn.sNext, ch, maxLeafAnds);
            cCov.orWith(ch.cov());
        }
        cCov.trim();
        assert(cCov == pn.covNext);
        assert(PaddedVM::bitAnd(pn.sNext[pn.uNext], pn.covNext) == pn.sNext[pn.uNext]);
    }
}

static string emitProofNodeList(
    ostream& os, const vector<ProofNode>& nodes,
    int u, const string& stateExpr, bool symFG,
    const string& targetCovName, int& nextId);

static string emitProofNode(
    ostream& os, const ProofNode& pn,
    int u, const string& stateExpr, bool symFG,
    const string& covName, int& nextId)
{
    int id = nextId++;
    if (!pn.isStep) {
        os << "private def uSubBC_" << id << " : List Nat := List.flatten [\n";
        for (size_t j = 0; j < pn.sub.chunks512.size(); j += 128) {
            if (j > 0) os << ",\n";
            os << "  [";
            size_t en = min(j + 128, pn.sub.chunks512.size());
            for (size_t q = j; q < en; q++) {
                if (q > j) os << ",";
                os << pn.sub.chunks512[q].toHex();
            }
            os << "]";
        }
        os << "\n]\n";
        os << "private theorem uSubOk_" << id
           << " : checkBranchChunk lm " << fmtBool(symFG) << " " << u << " " << stateExpr
           << " " << pn.sub.brFuel << " uSubBC_" << id << " " << covName << " = true := by decide +kernel\n\n";
        return "(.single " + to_string(pn.sub.brFuel) + " uSubBC_" + to_string(id) + " " + covName + " uSubOk_" + to_string(id) + ")";
    } else {
        string stName = "uSt_" + to_string(id);
        os << "private def " << stName << " : State7 := ⟨"
           << pn.sNext[0].toHex() << "," << pn.sNext[1].toHex() << "," << pn.sNext[2].toHex() << ","
           << pn.sNext[3].toHex() << "," << pn.sNext[4].toHex() << "," << pn.sNext[5].toHex() << ","
           << pn.sNext[6].toHex() << "⟩\n";
        string covNextName = "uStepCov_" + to_string(id);
        os << "private def " << covNextName << " : Nat := " << pn.covNext.toHex() << "\n";
        os << "private theorem uStepChk_" << id
           << " : checkStepSplit lm " << fmtBool(symFG) << " " << u << " " << stateExpr
           << " " << pn.colIdx << " " << pn.t << " " << pn.targets << " " << pn.uNext
           << " " << stName << " " << covNextName << " " << covName << " = true := by decide +kernel\n\n";
        string childExpr = emitProofNodeList(os, pn.children, pn.uNext, stName, symFG, covNextName, nextId);
        return "(.step " + to_string(pn.colIdx) + " " + to_string(pn.t) + " " + to_string(pn.targets) + " "
               + to_string(pn.uNext) + " " + stName + " " + covNextName + " " + covName + " uStepChk_" + to_string(id) + " " + childExpr + ")";
    }
}

static string emitProofNodeList(
    ostream& os, const vector<ProofNode>& nodes,
    int u, const string& stateExpr, bool symFG,
    const string& targetCovName, int& nextId)
{
    assert(!nodes.empty());
    if (nodes.size() == 1) {
        return emitProofNode(os, nodes[0], u, stateExpr, symFG, targetCovName, nextId);
    }
    int listId = nextId++;
    vector<string> itemCovs(nodes.size());
    vector<string> itemExprs(nodes.size());
    for (size_t i = 0; i < nodes.size(); i++) {
        itemCovs[i] = "uNCov_" + to_string(listId) + "_" + to_string(i);
        os << "private def " << itemCovs[i] << " : Nat := " << nodes[i].cov().toHex() << "\n";
        itemExprs[i] = emitProofNode(os, nodes[i], u, stateExpr, symFG, itemCovs[i], nextId);
    }
    BigBits pref = nodes[0].cov();
    string expr = itemExprs[0];
    for (size_t i = 1; i < nodes.size(); i++) {
        pref.orWith(nodes[i].cov()); pref.trim();
        string prevName = (i == 1) ? itemCovs[0] : ("uNPref_" + to_string(listId) + "_" + to_string(i - 1));
        string curName = (i + 1 == nodes.size()) ? targetCovName : ("uNPref_" + to_string(listId) + "_" + to_string(i));
        if (i + 1 < nodes.size())
            os << "private def " << curName << " : Nat := " << pref.toHex() << "\n";
        string eqName = "uNEq_" + to_string(listId) + "_" + to_string(i);
        os << "private theorem " << eqName << " : Nat.beq (Nat.lor " << prevName << " " << itemCovs[i] << ") " << curName << " = true := by decide +kernel\n";
        expr = "(.union " + expr + " " + itemExprs[i] + " " + eqName + ")";
    }
    return expr;
}

struct RefStep { bool refX, refY, refAng; };
static constexpr int LAST_LEV = 15;
static constexpr RefStep REF_SCHED[LAST_LEV] = {
    {false, false, true},  // L0 -> L1 (ang)
    {true,  false, false}, // L1 -> L2 (x)
    {false, true,  false}, // L2 -> L3 (y)
    {false, false, true},  // L3 -> L4 (ang)
    {true,  false, false}, // L4 -> L5 (x)
    {false, true,  false}, // L5 -> L6 (y)
    {true,  true,  true},  // L6 -> L7
    {true,  true,  true},  // L7 -> L8
    {true,  true,  true},  // L8 -> L9
    {true,  true,  true},  // L9 -> L10
    {true,  true,  true},  // L10 -> L11
    {true,  true,  true},  // L11 -> L12
    {true,  true,  true},  // L12 -> L13
    {true,  true,  true},  // L13 -> L14
    {true,  true,  true},  // L14 -> L15
};

struct UnsatStepMeta {
    string name;
    int u;
    bool symFG;
    bool trivialZero;
    int zeroVar;
    int numChunks;
};
struct LevelExportInfo {
    int lev;
    i64 stepX, stepY;
    uint64_t pad;
    vector<pair<int,int>> usedPairs; // directed (k1, k2) with uCols > 0
    map<pair<int,int>, int> geoShardCount;
    vector<string> geoShardNames;
    vector<UnsatStepMeta> unsatStepShards;
    vector<string> unsatShardNames;
    bool hasRefine = false;
    bool refAngle = true;
};

int main(int argc, char** argv) {
    string outDir = "Seven\\Cert";
    bool verifyOnly = false;
    int maxLevelEmit = LAST_LEV;
    int onlyLevelEmit = -1;
    for (int i = 1; i < argc; i++) {
        if (string(argv[i]) == "--verify-only") verifyOnly = true;
        else if (string(argv[i]) == "--out" && i + 1 < argc) outDir = argv[++i];
        else if (string(argv[i]) == "--only-level" && i + 1 < argc) onlyLevelEmit = atoi(argv[++i]);
        else if (string(argv[i]) == "--max-level" && i + 1 < argc) maxLevelEmit = atoi(argv[++i]);
    }
    if (!verifyOnly) fs::create_directories(outDir);

    i64 stepX0 = 62976000LL, stepY0 = 62976000LL; int d0 = 7, d0B = 5;
    array<ShapeLevel, 6> cur;
    for (int k = 0; k < 6; k++) {
        int d = (k == 5 ? d0B : d0);
        if (k == 1) { ArcData ad; ad.init(k, {0, false, 1, 2}); cur[k].arcs.push_back(ad); }
        else {
            vector<pair<int,bool>> ch;
            if (k == 4) { for (bool f : {false, true}) for (int q = 0; q < 4; q++) ch.push_back({q, f}); }
            else if (k == 3) ch = {{0, false}, {1, false}};
            else ch = {{0, false}};
            for (auto [q, f] : ch) for (int i = 0; i < d; i++) {
                ArcData ad; ad.init(k, {q, f, i, d}); cur[k].arcs.push_back(ad);
            }
        }
        for (int ai = 0; ai < (int)cur[k].arcs.size(); ai++) {
            R fr = cur[k].arcs[ai].fr;
            i64 ox = cur[k].arcs[ai].ox, oy = cur[k].arcs[ai].oy;
            int nx = max(1, (int)((fr.xh - ox + stepX0 - 1) / stepX0));
            int ny = max(1, (int)((fr.yh - oy + stepY0 - 1) / stepY0));
            for (int ix = 0; ix < nx; ix++)
                for (int iy = 0; iy < ny; iy++) {
                    R b = {ox + (i64)ix * stepX0, min(ox + (i64)(ix + 1) * stepX0, fr.xh),
                           oy + (i64)iy * stepY0, min(oy + (i64)(iy + 1) * stepY0, fr.yh)};
                    if (b.xl <= b.xh && b.yl <= b.yh) cur[k].cells.push_back({ai, -1, ix, iy, 0, b});
                }
        }
        buildColsAndLayout(cur[k], stepX0, stepY0, 31);
    }

    array<ShapeLevel, 6> prevCur;
    array<vector<char>, 6> prevMark;
    i64 prevStepX = 0, prevStepY = 0;

    i64 curStepX = stepX0, curStepY = stepY0;
    vector<LevelExportInfo> allInfos;

    for (int lev = 0; lev <= LAST_LEV; lev++) {
        i64 stepX = curStepX, stepY = curStepY;
        double t0 = omp_get_wtime();

        // Compute tight pad for ALL levels (lev >= 0): max col len - 1 (at least 1, capped at 31)
        uint64_t pad = 31;
        {
            int maxLen = 1;
            for (int k = 0; k < 6; k++)
                for (auto& c : cur[k].cols) maxLen = max(maxLen, c.len);
            pad = (uint64_t)max(1, min(31, maxLen - 1));
            for (int k = 0; k < 6; k++) buildColsAndLayout(cur[k], stepX, stepY, pad);
        }

        // 1. Build EXACT DIRECTED M[k1][k2] using EXACT certFList + uniform/clip strips!
        for (int k1 = 0; k1 < 6; k1++) for (int k2 = 0; k2 < 6; k2++) {
            if (k1 == k2 && k1 != 4) continue;
            M[k1][k2].initAllOne((int)cur[k1].cells.size(), (int)cur[k2].cells.size());
            int na1 = (int)cur[k1].arcs.size(), na2 = (int)cur[k2].arcs.size();
            #pragma omp parallel for schedule(dynamic)
            for (int a1 = 0; a1 < na1; a1++) {
                if (cur[k1].colsByArc[a1].empty()) continue;
                for (int a2 = 0; a2 < na2; a2++) {
                    if (cur[k2].colsByArc[a2].empty()) continue;
                    RayCert rc; vector<FastLine> fls;
                    buildCertAndFast(cur[k1].arcs[a1], cur[k2].arcs[a2], rc, fls);
                    i64 dox = cur[k2].arcs[a2].ox - cur[k1].arcs[a1].ox;
                    i64 doy = cur[k2].arcs[a2].oy - cur[k1].arcs[a1].oy;
                    map<int, vector<pair<int,int>>> byDx;
                    for (int ci1 : cur[k1].colsByArc[a1]) for (int ci2 : cur[k2].colsByArc[a2])
                        byDx[cur[k2].cols[ci2].ix - cur[k1].cols[ci1].ix].push_back({ci1, ci2});
                    for (auto& [dx, pairs] : byDx) {
                        i64 urx0 = dox + (i64)(dx - 1) * stepX, urx1 = dox + (i64)(dx + 1) * stepX;
                        i64 uby0 = doy - stepY, uby1 = doy + stepY;
                        int actMin = 1e9, actMax = -1e9;
                        for (auto [ci1, ci2] : pairs) {
                            const Col& c1 = cur[k1].cols[ci1], &c2 = cur[k2].cols[ci2];
                            actMin = min(actMin, c2.iy0 - (c1.iy0 + c1.len - 1));
                            actMax = max(actMax, (c2.iy0 + c2.len - 1) - c1.iy0);
                        }
                        int uy_lo = 1e9, uy_hi = -1e9;
                        if (urx0 >= -900000000LL) {
                            for (int dy = actMin; dy <= actMax; dy++)
                                if (uby0 + (i64)dy*stepY >= -900000000LL && checkRectFailFast(fls, urx0, urx1, uby0 + (i64)dy*stepY, uby1 + (i64)dy*stepY)) { uy_lo = dy; break; }
                            if (uy_lo <= actMax) {
                                for (int dy = actMax; dy >= uy_lo; dy--)
                                    if (uby0 + (i64)dy*stepY >= -900000000LL && checkRectFailFast(fls, urx0, urx1, uby0 + (i64)dy*stepY, uby1 + (i64)dy*stepY)) { uy_hi = dy; break; }
                                if (!(uy_lo <= uy_hi && checkRectFailFast(fls, urx0, urx1, uby0 + (i64)uy_lo*stepY, uby1 + (i64)uy_hi*stepY))) {
                                    uy_lo = 1e9; uy_hi = -1e9;
                                }
                            }
                        }
                        map<array<i64,4>, vector<pair<int,int>>> clipGroups;
                        auto applyStrip = [&](int ci1, int ci2, int ylo, int yhi) {
                            const Col& c1 = cur[k1].cols[ci1], &c2 = cur[k2].cols[ci2];
                            for (int t1 = 0; t1 < c1.len; t1++)
                                for (int t2 = 0; t2 < c2.len; t2++) {
                                    int dy = (c2.iy0 + t2) - (c1.iy0 + t1);
                                    if (dy >= ylo && dy <= yhi) M[k1][k2].clearBit(c1.cellStart + t1, c2.cellStart + t2);
                                }
                        };
                        for (auto [ci1, ci2] : pairs) {
                            const Col& c1 = cur[k1].cols[ci1], &c2 = cur[k2].cols[ci2];
                            if (c1.clippedX || c1.clippedY || c2.clippedX || c2.clippedY || urx0 < -900000000LL) {
                                i64 rx0 = c2.xl - c1.xh, rx1 = c2.xh - c1.xl;
                                i64 d0 = (i64)(c2.iy0 - c1.iy0) * stepY;
                                i64 by0 = (c2.yl - c1.yh) - d0, by1 = (c2.yh - c1.yl) - d0;
                                if (urx0 < -900000000LL || rx0 > urx0 || rx1 < urx1 || by0 > uby0 || by1 < uby1)
                                    clipGroups[{rx0, rx1, by0, by1}].push_back({ci1, ci2});
                                else if (uy_lo <= uy_hi) applyStrip(ci1, ci2, uy_lo, uy_hi);
                            } else if (uy_lo <= uy_hi) applyStrip(ci1, ci2, uy_lo, uy_hi);
                        }
                        for (auto& [key, cpairs] : clipGroups) {
                            i64 rx0=key[0], rx1=key[1], by0=key[2], by1=key[3];
                            int cMin = 1e9, cMax = -1e9;
                            for (auto [ci1, ci2] : cpairs) {
                                const Col& c1 = cur[k1].cols[ci1], &c2 = cur[k2].cols[ci2];
                                cMin = min(cMin, c2.iy0 - (c1.iy0 + c1.len - 1));
                                cMax = max(cMax, (c2.iy0 + c2.len - 1) - c1.iy0);
                            }
                            int cy_lo = 1e9, cy_hi = -1e9;
                            for (int dy = cMin; dy <= cMax; dy++)
                                if (by0 + (i64)dy*stepY >= -900000000LL && checkRectFailFast(fls, rx0, rx1, by0 + (i64)dy*stepY, by1 + (i64)dy*stepY)) { cy_lo = dy; break; }
                            if (cy_lo <= cMax) {
                                for (int dy = cMax; dy >= cy_lo; dy--)
                                    if (by0 + (i64)dy*stepY >= -900000000LL && checkRectFailFast(fls, rx0, rx1, by0 + (i64)dy*stepY, by1 + (i64)dy*stepY)) { cy_hi = dy; break; }
                                if (cy_lo <= cy_hi && (cy_lo < uy_lo || cy_hi > uy_hi) &&
                                    checkRectFailFast(fls, rx0, rx1, by0 + (i64)cy_lo*stepY, by1 + (i64)cy_hi*stepY)) {
                                    for (auto [ci1, ci2] : cpairs) applyStrip(ci1, ci2, cy_lo, cy_hi);
                                    continue;
                                }
                            }
                            if (uy_lo <= uy_hi) {
                                for (auto [ci1, ci2] : cpairs) applyStrip(ci1, ci2, uy_lo, uy_hi);
                            }
                        }
                    }
                }
            }
        }

        // 2. Forward filter (using symmetric intersection of M[k1][k2] & M[k2][k1]^T so every survivor is valid in both directions!)
        // Wait: actually if a tuple fails M[k1][k2] in EITHER direction, it's impossible, so forward filter can require M[k1][k2] && M[k2][k1]^T!
        array<vector<char>, 6> mark;
        for (int k = 0; k < 6; k++) mark[k].assign(cur[k].cells.size(), 0);
        // Build temporary symmetric MSym for forward filter only
        BitMat MSym[6][6];
        for (int k1 = 0; k1 < 6; k1++) for (int k2 = k1; k2 < 6; k2++) {
            if (k1 == k2 && k1 != 4) continue;
            MSym[k1][k2] = M[k1][k2];
            int n1 = (int)cur[k1].cells.size(), n2 = (int)cur[k2].cells.size();
            if (k1 == k2) {
                for (int i = 0; i < n1; i++) for (int j = 0; j < n2; j++)
                    if (!M[k1][k2].getBit(j, i)) MSym[k1][k2].clearBit(i, j);
            } else {
                for (int i = 0; i < n1; i++) for (int j = 0; j < n2; j++)
                    if (!M[k2][k1].getBit(j, i)) MSym[k1][k2].clearBit(i, j);
            }
        }
        int nA = (int)cur[0].cells.size();
        int wE=MSym[0][1].w, wD=MSym[0][2].w, wC=MSym[0][3].w, wT=MSym[0][4].w, wB=MSym[0][5].w;
        #pragma omp parallel for schedule(dynamic, 1)
        for (int a = 0; a < nA; a++) {
            vector<u64> d1(wD), c1(wC), t1v(wT), b1(wB), c2(wC), t2v(wT), b2(wB), t3(wT), b3(wB), g4(wT), b4(wB);
            vector<char> lE(cur[1].cells.size(),0), lD(cur[2].cells.size(),0), lC(cur[3].cells.size(),0),
                         lT(cur[4].cells.size(),0), lB(cur[5].cells.size(),0);
            bool aHit = false;
            auto andAny = [](vector<u64>& out, const u64* x, const u64* y, int w) -> bool {
                u64 any = 0; for (int i = 0; i < w; i++) { u64 v = x[i] & y[i]; out[i] = v; any |= v; } return any != 0;
            };
            auto hitAny = [](const u64* x, const u64* y, int w) -> bool {
                for (int i = 0; i < w; i++) if (x[i] & y[i]) return true; return false;
            };
            for (int we = 0; we < wE; we++) for (u64 me = MSym[0][1].row(a)[we]; me; me &= me - 1) {
                int e = (we << 6) + countr_zero(me);
                if (!andAny(d1, MSym[0][2].row(a), MSym[1][2].row(e), wD)) continue;
                if (!andAny(c1, MSym[0][3].row(a), MSym[1][3].row(e), wC)) continue;
                if (!andAny(t1v, MSym[0][4].row(a), MSym[1][4].row(e), wT)) continue;
                if (!andAny(b1, MSym[0][5].row(a), MSym[1][5].row(e), wB)) continue;
                for (int wd = 0; wd < wD; wd++) for (u64 md = d1[wd]; md; md &= md - 1) {
                    int d = (wd << 6) + countr_zero(md);
                    if (!andAny(c2, c1.data(), MSym[2][3].row(d), wC)) continue;
                    if (!andAny(t2v, t1v.data(), MSym[2][4].row(d), wT)) continue;
                    if (!andAny(b2, b1.data(), MSym[2][5].row(d), wB)) continue;
                    for (int wc = 0; wc < wC; wc++) for (u64 mc = c2[wc]; mc; mc &= mc - 1) {
                        int c = (wc << 6) + countr_zero(mc);
                        if (!hitAny(b2.data(), MSym[3][5].row(c), wB)) continue;
                        if (!andAny(t3, t2v.data(), MSym[3][4].row(c), wT)) continue;
                        if (!andAny(b3, b2.data(), MSym[3][5].row(c), wB)) continue;
                        for (int wf = 0; wf < wT; wf++) for (u64 mf = t3[wf]; mf; mf &= mf - 1) {
                            int f = (wf << 6) + countr_zero(mf);
                            if (!andAny(g4, t3.data(), MSym[4][4].row(f), wT)) continue;
                            if (!andAny(b4, b3.data(), MSym[4][5].row(f), wB)) continue;
                            for (int wg = wf; wg < wT; wg++) {
                                u64 mg = g4[wg]; if (wg == wf) mg &= (~0ULL << (f & 63));
                                for (; mg; mg &= mg - 1) {
                                    int g = (wg << 6) + countr_zero(mg);
                                    const u64* rTB = MSym[4][5].row(g);
                                    bool bHit = false;
                                    for (int wb = 0; wb < wB; wb++) {
                                        u64 mb = b4[wb] & rTB[wb];
                                        if (mb) { bHit = true; for (; mb; mb &= mb - 1) lB[(wb << 6) + countr_zero(mb)] = 1; }
                                    }
                                    if (bHit) { aHit = true; lE[e]=lD[d]=lC[c]=lT[f]=lT[g]=1; }
                                }
                            }
                        }
                    }
                }
            }
            if (aHit) {
                #pragma omp critical
                {
                    mark[0][a] = 1;
                    for (size_t i=0;i<lE.size();i++) mark[1][i]|=lE[i];
                    for (size_t i=0;i<lD.size();i++) mark[2][i]|=lD[i];
                    for (size_t i=0;i<lC.size();i++) mark[3][i]|=lC[i];
                    for (size_t i=0;i<lT.size();i++) mark[4][i]|=lT[i];
                    for (size_t i=0;i<lB.size();i++) mark[5][i]|=lB[i];
                }
            }
        }

        // Final level (L15): compute keepF and keepG
        vector<char> markF, markG;
        if (lev == LAST_LEV) {
            markF.assign(cur[4].cells.size(), 0);
            markG.assign(cur[4].cells.size(), 0);
            for (int i = 0; i < (int)cur[4].cells.size(); i++) if (mark[4][i]) {
                const auto& c = cur[4].cells[i];
                Arc a = cur[4].arcs[c.arcIdx].a;
                if (nearBox(goalF(), 300000, 1000000, a, c.box)) markF[i] = 1;
                if (nearBox(goalG(false), 300000, 1000000, a, c.box) ||
                    nearBox(goalG(true), 300000, 1000000, a, c.box)) markG[i] = 1;
            }
        }

        // 3. Run UNSAT cascade & record bytecode chunks + colUsed/arcPairUsed!
        int naGlob[6];
        for (int k = 0; k < 6; k++) naGlob[k] = (int)cur[k].arcs.size();
        vector<char> colUsed[6][6], arcPairUsed[6][6];
        for (int k1 = 0; k1 < 6; k1++) for (int k2 = 0; k2 < 6; k2++) {
            colUsed[k1][k2].assign(cur[k1].cols.size(), 0);
            arcPairUsed[k1][k2].assign((size_t)naGlob[k1] * naGlob[k2], 0);
        }

        auto mkBS = [&](int k, int mode) -> BitSet {
            int n = (int)cur[k].cells.size();
            BitSet bs; bs.w = (n + 63) / 64; bs.d.assign(bs.w, 0);
            for (int i = 0; i < n; i++) {
                bool on = false;
                if (mode == 0) on = true;
                else if (mode == 1) on = mark[k][i];
                else if (mode == 2) on = !mark[k][i];
                else if (mode == 3) on = markF[i];
                else if (mode == 4) on = mark[4][i] && !markF[i];
                else if (mode == 5) on = mark[4][i] && !markG[i];
                if (on) bs.d[i >> 6] |= 1ULL << (i & 63);
            }
            return bs;
        };
        auto mkPaddedMask = [&](int k, int mode) -> BigBits {
            BigBits bb;
            int n = (int)cur[k].cells.size();
            for (int i = 0; i < n; i++) {
                bool on = false;
                if (mode == 0) on = true;
                else if (mode == 1) on = mark[k][i];
                else if (mode == 2) on = !mark[k][i];
                else if (mode == 3) on = markF[i];
                else if (mode == 4) on = mark[4][i] && !markF[i];
                else if (mode == 5) on = mark[4][i] && !markG[i];
                if (on) {
                    const Cell& cell = cur[k].cells[i];
                    bb.setBit(cur[k].cols[cell.colIdx].base + (uint64_t)cell.t);
                }
            }
            bb.trim();
            return bb;
        };

        auto solveCascadeStep = [&](const string& stepName, array<int, 7> modes, bool symFG, long long targetAndPerChunk) -> UnsatStepC {
            UnsatStepC res;
            res.name = stepName; res.modes = modes; res.symFG = symFG;
            array<BitSet, 7> S;
            array<BigBits, 7> SPad;
            for (int v = 0; v < 7; v++) {
                S[v] = mkBS(varShape[v], modes[v]);
                SPad[v] = mkPaddedMask(varShape[v], modes[v]);
            }
            for (int v = 0; v < 7; v++) {
                if (S[v].popcount() == 0) { res.trivialZero = true; res.zeroVar = v; res.u = v; return res; }
            }
            int u = -1;
            for (int v = 0; v < 7; v++) {
                if ((modes[v] == 4 || modes[v] == 5) && S[v].popcount() <= 100) { u = v; break; }
            }
            if (u == -1) {
                double bs = 1e18; static constexpr double wt[7] = {1.0, 1.1, 1.0, 1.3, 1.0, 1.0, 1.5};
                for (int v = 0; v < 7; v++) {
                    double sc = S[v].popcount() * wt[v];
                    if (sc < bs) { bs = sc; u = v; }
                }
            }
            res.u = u;
            int ku = varShape[u];
            int nColsU = (int)cur[ku].cols.size();
            const long long targetSubAnd = 2500LL;
            const int maxTopSteps = 600;
            struct TopBranch {
                int ci;
                vector<u16> words;
                BigBits cov;
                long long ands = 0;
            };
            vector<vector<TopBranch>> colBranches(nColsU);
            vector<vector<ProofNode>> colStepNodes(nColsU);
            #pragma omp parallel
            {
                vector<char> locCol[6][6], locArc[6][6];
                for (int a=0;a<6;a++) for (int b=0;b<6;b++) {
                    locCol[a][b].assign(cur[a].cols.size(), 0);
                    locArc[a][b].assign((size_t)naGlob[a]*naGlob[b], 0);
                }
                #pragma omp for schedule(dynamic, 1)
                for (int ci = 0; ci < nColsU; ci++) {
                    const Col& col = cur[ku].cols[ci];
                    int live[64], nLive = 0;
                    for (int t = 0; t < col.len; t++)
                        if (S[u].test(col.cellStart + t)) live[nLive++] = t;
                    if (nLive == 0) continue;
                    auto markK = [&](int kv, int idx, const BitSet& sv) {
                        int a1 = cur[ku].cells[idx].arcIdx, na2 = naGlob[kv];
                        const u64* row = M[ku][kv].row(idx);
                        for (int wi = 0; wi < sv.w; wi++) {
                            u64 killed = sv.d[wi] & ~row[wi];
                            while (killed) {
                                int j = (wi << 6) + countr_zero(killed); killed &= killed - 1;
                                locArc[ku][kv][(size_t)a1 * na2 + cur[kv].cells[j].arcIdx] = 1;
                            }
                        }
                    };
                    int rem[6], nRem = 0;
                    for (int v = 0; v < 7; v++) if (v != u) rem[nRem++] = v;
                    sort(rem, rem + nRem, [&](int a, int b) { return S[a].popcount() < S[b].popcount(); });

                    int pos = 0;
                    while (pos < nLive) {
                        int t0 = live[pos], idx0 = col.cellStart + t0;
                        int bestEnd = -1, bestV = -1;
                        if (nLive - pos >= 2) {
                            for (int ri = 0; ri < nRem; ri++) {
                                int v = rem[ri], kv = varShape[v];
                                if (symFG && ((u==4 && v==5) || (u==5 && v==4))) continue;
                                const u64* r0 = M[ku][kv].row(idx0);
                                int wv = S[v].w; bool hit0 = false;
                                for (int j = 0; j < wv; j++) if (S[v].d[j] & r0[j]) { hit0 = true; break; }
                                if (hit0) continue;
                                int end = pos;
                                for (int q = pos + 1; q < nLive; q++) {
                                    const u64* rq = M[ku][kv].row(col.cellStart + live[q]);
                                    bool hitq = false;
                                    for (int j = 0; j < wv; j++) if (S[v].d[j] & rq[j]) { hitq = true; break; }
                                    if (!hitq) end = q; else break;
                                }
                                if (end > bestEnd) { bestEnd = end; bestV = v; }
                            }
                        }
                        if (bestEnd > pos) {
                            int tHi = live[bestEnd];
                            TopBranch tb; tb.ci = ci; tb.ands = 1;
                            BCWriter bc; bc.emitDeadRange(t0, tHi, bestV);
                            tb.words = std::move(bc.words);
                            tb.cov.setRange(col.base + (uint64_t)t0, (uint64_t)(tHi - t0 + 1));
                            tb.cov.trim();
                            colBranches[ci].push_back(std::move(tb));
                            locCol[ku][varShape[bestV]][ci] = 1;
                            markK(varShape[bestV], idx0, S[bestV]);
                            markK(varShape[bestV], col.cellStart + tHi, S[bestV]);
                            pos = bestEnd + 1; continue;
                        }
                        int killedBy = -1;
                        for (int ri = 0; ri < nRem; ri++) {
                            int v = rem[ri], kv = varShape[v];
                            const u64* row = M[ku][kv].row(idx0);
                            int wv = S[v].w; bool any = false;
                            if (symFG && u == 4 && v == 5) {
                                int sw = idx0 >> 6;
                                if (sw < wv && (S[v].d[sw] & row[sw] & (~0ULL << (idx0 & 63)))) any = true;
                                for (int j = sw + 1; !any && j < wv; j++) if (S[v].d[j] & row[j]) any = true;
                            } else if (symFG && u == 5 && v == 4) {
                                int ew = idx0 >> 6; u64 lm = (idx0&63)==63 ? ~0ULL : ((1ULL<<((idx0&63)+1))-1);
                                for (int j = 0; !any && j < ew; j++) if (S[v].d[j] & row[j]) any = true;
                                if (!any && ew < wv && (S[v].d[ew] & row[ew] & lm)) any = true;
                            } else {
                                for (int j = 0; j < wv; j++) if (S[v].d[j] & row[j]) { any = true; break; }
                            }
                            if (!any) { killedBy = v; break; }
                        }
                        if (killedBy != -1) {
                            TopBranch tb; tb.ci = ci; tb.ands = 1;
                            BCWriter bc; bc.emitDead(t0, killedBy);
                            tb.words = std::move(bc.words);
                            tb.cov.setBit(col.base + (uint64_t)t0);
                            tb.cov.trim();
                            colBranches[ci].push_back(std::move(tb));
                            locCol[ku][varShape[killedBy]][ci] = 1;
                            markK(varShape[killedBy], idx0, S[killedBy]);
                            pos++; continue;
                        }
                        array<BitSet, 7> nextS = S;
                        for (int ri = 0; ri < nRem; ri++) {
                            int v = rem[ri], kv = varShape[v];
                            const u64* row = M[ku][kv].row(idx0);
                            int wv = nextS[v].w;
                            if (symFG && u == 4 && v == 5) {
                                int sw = idx0 >> 6; for (int j=0;j<sw;j++) nextS[v].d[j]=0;
                                if (sw < wv) nextS[v].d[sw] &= row[sw] & (~0ULL << (idx0 & 63));
                                for (int j=sw+1;j<wv;j++) nextS[v].d[j] &= row[j];
                            } else if (symFG && u == 5 && v == 4) {
                                int ew = idx0 >> 6; u64 lm = (idx0&63)==63 ? ~0ULL : ((1ULL<<((idx0&63)+1))-1);
                                for (int j=0;j<ew;j++) nextS[v].d[j] &= row[j];
                                if (ew < wv) nextS[v].d[ew] &= row[ew] & lm;
                                for (int j=ew+1;j<wv;j++) nextS[v].d[j]=0;
                            } else {
                                for (int j=0;j<wv;j++) nextS[v].d[j] &= row[j];
                            }
                        }
                        BCWriter bc;
                        long long bAnds = 0;
                        bc.emitStep(t0, 0);
                        int subUsed = solveAndRecord(cur, nextS, 1 << u, symFG, bc, locCol, locArc, naGlob, bAnds);
                        if (bAnds <= targetSubAnd) {
                            int targets = 0;
                            for (int ri = 0; ri < nRem; ri++) {
                                int v = rem[ri];
                                if (subUsed & (1 << v)) {
                                    targets |= (1 << v); bAnds++;
                                    locCol[ku][varShape[v]][ci] = 1;
                                    markK(varShape[v], idx0, S[v]);
                                }
                            }
                            bc.words[0] = (u16)(6 | (t0 << 3) | (targets << 8));
                            TopBranch tb; tb.ci = ci; tb.ands = bAnds;
                            tb.words = std::move(bc.words);
                            tb.cov.setBit(col.base + (uint64_t)t0);
                            tb.cov.trim();
                            colBranches[ci].push_back(std::move(tb));
                        } else {
                            ProofNode sn;
                            sn.isStep = true;
                            sn.colIdx = ci;
                            sn.t = t0;
                            sn.targets = 0;
                            sn.sNext = SPad;
                            for (int ri = 0; ri < nRem; ri++) {
                                int v = rem[ri];
                                sn.targets |= (1 << v);
                                sn.sNext[v] = toPaddedBitSet(cur, varShape[v], nextS[v]);
                                locCol[ku][varShape[v]][ci] = 1;
                                markK(varShape[v], idx0, S[v]);
                            }
                            sn.uNext = pickVar(nextS, 1 << u);
                            sn.bitCov.setBit(col.base + (uint64_t)t0);
                            sn.bitCov.trim();
                            long long childAnds = 0;
                            buildProofNodesRec(cur, sn.uNext, nextS, sn.sNext, 1 << u, symFG,
                                targetSubAnd, maxTopSteps, locCol, locArc, naGlob, sn.children, sn.covNext, childAnds);
                            sn.ands = childAnds + nRem;
                            colStepNodes[ci].push_back(std::move(sn));
                        }
                        pos++;
                    }
                }
                #pragma omp critical
                {
                    for (int a=0;a<6;a++) for (int b=0;b<6;b++) {
                        for (size_t i=0;i<locCol[a][b].size();i++) colUsed[a][b][i] |= locCol[a][b][i];
                        for (size_t i=0;i<locArc[a][b].size();i++) arcPairUsed[a][b][i] |= locArc[a][b][i];
                    }
                }
            }
            // Pack inline TopBranches into tiny leaves (<=2.5k ANDs, <=600 top steps) + collect .step ProofNodes!
            vector<ProofNode> allNodes;
            BCWriter curW;
            BigBits curCov;
            long long curAnds = 0;
            int curCi = -1;
            int curTopSteps = 0;
            auto flushSub = [&]() {
                if (curW.words.empty()) return;
                curW.emitEndSplit();
                ProofNode pn;
                pn.isStep = false;
                pn.sub.brFuel = computeMaxBrFuel(curW.words);
                pn.sub.chunks512 = curW.toChunks512();
                pn.sub.expectedCov = curCov; pn.sub.expectedCov.trim();
                pn.sub.ands = curAnds;
                pn.ands = curAnds;
                allNodes.push_back(std::move(pn));
                curW.words.clear(); curCov.clear(); curAnds = 0; curCi = -1; curTopSteps = 0;
            };
            for (int ci = 0; ci < nColsU; ci++) {
                for (const auto& tb : colBranches[ci]) {
                    if (!curW.words.empty() && (curAnds + tb.ands > targetSubAnd || curTopSteps >= maxTopSteps)) flushSub();
                    if (tb.ci != curCi) {
                        curW.emitSetCol(tb.ci);
                        curCi = tb.ci;
                        curTopSteps++;
                    }
                    curW.words.insert(curW.words.end(), tb.words.begin(), tb.words.end());
                    curCov.orWith(tb.cov);
                    curAnds += tb.ands;
                    curTopSteps++;
                }
            }
            flushSub();
            for (int ci = 0; ci < nColsU; ci++) {
                for (auto& sn : colStepNodes[ci]) allNodes.push_back(std::move(sn));
            }
            UnsatChunkC curFile;
            auto flushFile = [&]() {
                if (curFile.nodes.empty()) return;
                curFile.expectedCov.trim();
                res.chunks.push_back(std::move(curFile));
                curFile = UnsatChunkC{};
            };
            for (auto& pn : allNodes) {
                if (!curFile.nodes.empty() && curFile.ands + pn.ands > targetAndPerChunk) flushFile();
                curFile.expectedCov.orWith(pn.cov());
                curFile.ands += pn.ands;
                curFile.nodes.push_back(std::move(pn));
            }
            flushFile();
            return res;
        };

        long long targetChunkAnd = 80000LL;
        vector<UnsatStepC> steps;
        steps.push_back(solveCascadeStep("E", {0,2,0,0,0,0,0}, true, targetChunkAnd));
        steps.push_back(solveCascadeStep("A", {2,1,0,0,0,0,0}, true, targetChunkAnd));
        steps.push_back(solveCascadeStep("D", {1,1,2,0,0,0,0}, true, targetChunkAnd));
        steps.push_back(solveCascadeStep("C", {1,1,1,2,0,0,0}, true, targetChunkAnd));
        steps.push_back(solveCascadeStep("T", {1,1,1,1,2,0,0}, false, targetChunkAnd));
        steps.push_back(solveCascadeStep("B", {1,1,1,1,1,1,2}, true, targetChunkAnd));
        if (lev == LAST_LEV) {
            steps.push_back(solveCascadeStep("F", {1,1,1,1,4,1,1}, true, targetChunkAnd));
            steps.push_back(solveCascadeStep("G", {1,1,1,1,3,5,1}, true, targetChunkAnd));
            // Also ensure checkFinalNear has full killAC (0->3) and killAT (0->4) for all live A columns!
            for (int i = 0; i < (int)cur[0].cells.size(); i++) if (mark[0][i]) {
                int ci = cur[0].cells[i].colIdx;
                int a1 = cur[0].cells[i].arcIdx;
                colUsed[0][3][ci] = 1;
                colUsed[0][4][ci] = 1;
                for (int a2 = 0; a2 < naGlob[3]; a2++) arcPairUsed[0][3][(size_t)a1 * naGlob[3] + a2] = 1;
                for (int a2 = 0; a2 < naGlob[4]; a2++) arcPairUsed[0][4][(size_t)a1 * naGlob[4] + a2] = 1;
            }
        }

        // 4. Build EXACT killTrees (padded BigBits) AND SourceArcCertCs for every used directed pair (k1, k2)!
        vector<BigBits> killTrees[6][6];
        vector<SourceArcCertC> geoCerts[6][6];
        long long totalGeoRects = 0, totalGeoStrips = 0, totalUCols = 0;

        for (int k1 = 0; k1 < 6; k1++) for (int k2 = 0; k2 < 6; k2++) {
            if (k1 == k2 && k1 != 4) continue;
            int nCols1 = (int)cur[k1].cols.size();
            killTrees[k1][k2].resize(nCols1);
            int usedCnt = 0;
            for (int ci = 0; ci < nCols1; ci++) if (colUsed[k1][k2][ci]) usedCnt++;
            if (usedCnt == 0) continue;
            totalUCols += usedCnt;

            int na1 = naGlob[k1], na2 = naGlob[k2];
            vector<vector<SourceArcCertC>> perA1(na1);
            #pragma omp parallel for schedule(dynamic) reduction(+:totalGeoRects,totalGeoStrips)
            for (int a1 = 0; a1 < na1; a1++) {
                vector<int> allSrcCols;
                for (int ci1 : cur[k1].colsByArc[a1]) if (colUsed[k1][k2][ci1]) allSrcCols.push_back(ci1);
                if (allSrcCols.empty()) continue;

                const size_t MAX_SRC_COLS = 16;
                for (size_t off = 0; off < allSrcCols.size(); off += MAX_SRC_COLS) {
                    size_t endOff = min(off + MAX_SRC_COLS, allSrcCols.size());
                    vector<int> srcCols(allSrcCols.begin() + off, allSrcCols.begin() + endOff);
                    SourceArcCertC sc;
                    sc.a1Idx = a1;
                    sc.srcColIdxs = srcCols;
                    int ns = (int)srcCols.size();
                    vector<BigBits> builtMasks(ns);
                    int prevA2 = -1;

                    for (int a2 = 0; a2 < na2; a2++) {
                        if (cur[k2].colsByArc[a2].empty()) continue;
                        if (!arcPairUsed[k1][k2][(size_t)a1 * na2 + a2]) continue;

                        TargetArcCertC tc;
                        tc.a2Idx = a2;
                        vector<FastLine> fls;
                        buildCertAndFast(cur[k1].arcs[a1], cur[k2].arcs[a2], tc.rayCert, fls);
                        i64 dox = cur[k2].arcs[a2].ox - cur[k1].arcs[a1].ox;
                        i64 doy = cur[k2].arcs[a2].oy - cur[k1].arcs[a1].oy;

                        map<int, vector<pair<int,int>>> byDx;
                        const auto& cols2 = cur[k2].colsByArc[a2];
                        for (int li1 = 0; li1 < ns; li1++) {
                            const Col& c1 = cur[k1].cols[srcCols[li1]];
                            for (int li2 = 0; li2 < (int)cols2.size(); li2++) {
                                const Col& c2 = cur[k2].cols[cols2[li2]];
                                byDx[c2.ix - c1.ix].push_back({li1, li2});
                            }
                        }

                        struct PairStrip { int li2; bool useClip; int clipId; i64 lo, hi; };
                        vector<vector<PairStrip>> stripsByLi1(ns);

                        for (auto& [dx, pairs] : byDx) {
                            i64 urx0 = dox + (i64)(dx - 1) * stepX, urx1 = dox + (i64)(dx + 1) * stepX;
                            i64 uby0 = doy - stepY, uby1 = doy + stepY;
                            int actMin = 1e9, actMax = -1e9;
                            for (auto [li1, li2] : pairs) {
                                const Col& c1 = cur[k1].cols[srcCols[li1]], &c2 = cur[k2].cols[cols2[li2]];
                                actMin = min(actMin, c2.iy0 - (c1.iy0 + c1.len - 1));
                                actMax = max(actMax, (c2.iy0 + c2.len - 1) - c1.iy0);
                            }
                            int uy_lo = 1e9, uy_hi = -1e9;
                            if (urx0 >= -900000000LL) {
                                for (int dy = actMin; dy <= actMax; dy++)
                                    if (uby0 + (i64)dy*stepY >= -900000000LL && checkRectFailFast(fls, urx0, urx1, uby0 + (i64)dy*stepY, uby1 + (i64)dy*stepY)) { uy_lo = dy; break; }
                                if (uy_lo <= actMax) {
                                    for (int dy = actMax; dy >= uy_lo; dy--)
                                        if (uby0 + (i64)dy*stepY >= -900000000LL && checkRectFailFast(fls, urx0, urx1, uby0 + (i64)dy*stepY, uby1 + (i64)dy*stepY)) { uy_hi = dy; break; }
                                    if (!(uy_lo <= uy_hi && checkRectFailFast(fls, urx0, urx1, uby0 + (i64)uy_lo*stepY, uby1 + (i64)uy_hi*stepY))) {
                                        uy_lo = 1e9; uy_hi = -1e9;
                                    }
                                }
                            }
                            bool usedThisUni = false;
                            auto tryEmit = [&](int li1, int li2, bool useClip, int clipId, int ylo, int yhi) {
                                const Col& c1 = cur[k1].cols[srcCols[li1]], &c2 = cur[k2].cols[cols2[li2]];
                                i64 dIy = (i64)c2.iy0 - c1.iy0;
                                i64 lo = max<i64>(-(i64)(c1.len - 1), (i64)ylo - dIy);
                                i64 hi = min<i64>((i64)(c2.len - 1), (i64)yhi - dIy);
                                if (lo <= hi) {
                                    assert(lo >= -(i64)pad);
                                    stripsByLi1[li1].push_back({li2, useClip, clipId, lo, hi});
                                    if (!useClip) usedThisUni = true;
                                }
                            };
                            map<array<i64,4>, vector<pair<int,int>>> clipGroups;
                            for (auto [li1, li2] : pairs) {
                                const Col& c1 = cur[k1].cols[srcCols[li1]], &c2 = cur[k2].cols[cols2[li2]];
                                if (c1.clippedX || c1.clippedY || c2.clippedX || c2.clippedY || urx0 < -900000000LL) {
                                    i64 rx0 = c2.xl - c1.xh, rx1 = c2.xh - c1.xl;
                                    i64 d0 = (i64)(c2.iy0 - c1.iy0) * stepY;
                                    i64 by0 = (c2.yl - c1.yh) - d0, by1 = (c2.yh - c1.yl) - d0;
                                    if (urx0 < -900000000LL || rx0 > urx0 || rx1 < urx1 || by0 > uby0 || by1 < uby1)
                                        clipGroups[{rx0, rx1, by0, by1}].push_back({li1, li2});
                                    else if (uy_lo <= uy_hi) tryEmit(li1, li2, false, 0, uy_lo, uy_hi);
                                } else if (uy_lo <= uy_hi) tryEmit(li1, li2, false, 0, uy_lo, uy_hi);
                            }
                            for (auto& [key, cpairs] : clipGroups) {
                                i64 rx0=key[0], rx1=key[1], by0=key[2], by1=key[3];
                                int cMin = 1e9, cMax = -1e9;
                                for (auto [li1, li2] : cpairs) {
                                    const Col& c1 = cur[k1].cols[srcCols[li1]], &c2 = cur[k2].cols[cols2[li2]];
                                    cMin = min(cMin, c2.iy0 - (c1.iy0 + c1.len - 1));
                                    cMax = max(cMax, (c2.iy0 + c2.len - 1) - c1.iy0);
                                }
                                int cy_lo = 1e9, cy_hi = -1e9;
                                for (int dy = cMin; dy <= cMax; dy++)
                                    if (by0 + (i64)dy*stepY >= -900000000LL && checkRectFailFast(fls, rx0, rx1, by0 + (i64)dy*stepY, by1 + (i64)dy*stepY)) { cy_lo = dy; break; }
                                if (cy_lo <= cMax) {
                                    for (int dy = cMax; dy >= cy_lo; dy--)
                                        if (by0 + (i64)dy*stepY >= -900000000LL && checkRectFailFast(fls, rx0, rx1, by0 + (i64)dy*stepY, by1 + (i64)dy*stepY)) { cy_hi = dy; break; }
                                    if (cy_lo <= cy_hi && (cy_lo < uy_lo || cy_hi > uy_hi) &&
                                        checkRectFailFast(fls, rx0, rx1, by0 + (i64)cy_lo*stepY, by1 + (i64)cy_hi*stepY)) {
                                        bool anyHit = false;
                                        for (auto [li1, li2] : cpairs) {
                                            const Col& c1 = cur[k1].cols[srcCols[li1]], &c2 = cur[k2].cols[cols2[li2]];
                                            i64 dIy = (i64)c2.iy0 - c1.iy0;
                                            if (max<i64>(-(i64)(c1.len-1), (i64)cy_lo-dIy) <= min<i64>((i64)(c2.len-1), (i64)cy_hi-dIy)) { anyHit = true; break; }
                                        }
                                        if (anyHit) {
                                            int clipId = (int)tc.clipRects.size();
                                            tc.clipRects.push_back({rx0, rx1, by0 + (i64)cy_lo*stepY, by1 + (i64)cy_hi*stepY});
                                            for (auto [li1, li2] : cpairs) tryEmit(li1, li2, true, clipId, cy_lo, cy_hi);
                                            continue;
                                        }
                                    }
                                }
                                if (uy_lo <= uy_hi) {
                                    for (auto [li1, li2] : cpairs) tryEmit(li1, li2, false, 0, uy_lo, uy_hi);
                                }
                            }
                            if (usedThisUni) tc.uniStrips.push_back({dx, uy_lo, uy_hi});
                        }

                        bool anySlice = false;
                        uint64_t g2BitStart = cur[k2].arcs[a2].bitStart;
                        for (int li1 = 0; li1 < ns; li1++) {
                            auto& v = stripsByLi1[li1];
                            if (v.empty()) continue;
                            anySlice = true;
                            sort(v.begin(), v.end(), [](const PairStrip& a, const PairStrip& b) { return a.li2 < b.li2; });
                            vector<StripCmdC> cmds; cmds.reserve(v.size());
                            BigBits slice;
                            int prevLi2 = -1;
                            for (auto& ps : v) {
                                const Col& c2 = cur[k2].cols[cols2[ps.li2]];
                                cmds.push_back({c2.base, ps.li2 - (prevLi2 + 1), ps.useClip, ps.clipId, ps.lo, ps.hi});
                                uint64_t startPos = (uint64_t)((i64)c2.base + ps.lo);
                                slice.setRange(startPos - g2BitStart, (uint64_t)(ps.hi - ps.lo + 1));
                                prevLi2 = ps.li2;
                            }
                            builtMasks[li1].orShifted(slice, g2BitStart);
                            totalGeoStrips += (long long)cmds.size();
                            tc.colSlices.push_back({li1, std::move(cmds)});
                        }
                        if (!anySlice) continue;
                        tc.a2Skip = a2 - (prevA2 + 1);
                        prevA2 = a2;
                        long long rCnt = (long long)tc.uniStrips.size() + (long long)tc.clipRects.size();
                        totalGeoRects += rCnt;
                        tc.costWeight = (long long)fls.size() * 2 + rCnt * 20 + (long long)tc.colSlices.size() * 2;
                        sc.costWeight += tc.costWeight;
                        sc.targets.push_back(std::move(tc));
                    }
                    for (int li1 = 0; li1 < ns; li1++) {
                        builtMasks[li1].trim();
                        killTrees[k1][k2][srcCols[li1]] = std::move(builtMasks[li1]);
                    }
                    if (!sc.targets.empty()) {
                        perA1[a1].push_back(std::move(sc));
                    }
                }
            }
            for (int a1 = 0; a1 < na1; a1++) {
                for (auto& sc : perA1[a1]) geoCerts[k1][k2].push_back(std::move(sc));
            }
        }

        // 5. SELF-VERIFY EVERY GEO PAIR & EVERY UNSAT CHUNK & FINAL NEAR IN C++!
        // 5a. Self-verify Geo (parallelized over pairs!)
        vector<pair<int,int>> activePairs;
        for (int k1 = 0; k1 < 6; k1++) for (int k2 = 0; k2 < 6; k2++)
            if (!geoCerts[k1][k2].empty()) activePairs.push_back({k1, k2});
        #pragma omp parallel for schedule(dynamic, 1)
        for (int pi = 0; pi < (int)activePairs.size(); pi++) {
            auto [k1, k2] = activePairs[pi];
            BigBits cov;
            evalGeoPairInCpp(k1, k2, stepX, stepY, pad, cur[k1], cur[k2], geoCerts[k1][k2], killTrees[k1][k2], cov);
            for (int ci = 0; ci < (int)cur[k1].cols.size(); ci++) {
                if (!killTrees[k1][k2][ci].isZero()) assert(cov.testBit((uint64_t)ci));
            }
        }
        // 5b. Self-verify UNSAT ProofNodes (both leaves & recursive .step splits!)
        long long levAnd = 0, maxLeafAnd = 0, maxFileAnd = 0;
        for (const auto& st : steps) {
            if (st.trivialZero) {
                BigBits m = mkPaddedMask(varShape[st.zeroVar], st.modes[st.zeroVar]);
                assert(m.isZero());
                continue;
            }
            array<BigBits, 7> S0;
            for (int v = 0; v < 7; v++) S0[v] = mkPaddedMask(varShape[v], st.modes[v]);
            BigBits covAll;
            vector<const ProofNode*> flatNodes;
            for (const auto& ch : st.chunks) {
                if (ch.ands > maxFileAnd) maxFileAnd = ch.ands;
                for (const auto& pn : ch.nodes) flatNodes.push_back(&pn);
            }
            long long stepMaxLeaf = 0;
            #pragma omp parallel for schedule(dynamic, 1)
            for (int si = 0; si < (int)flatNodes.size(); si++) {
                long long locMax = 0;
                verifyProofNode(cur, killTrees, st.symFG, st.u, S0, *flatNodes[si], locMax);
                if (locMax > stepMaxLeaf) {
                    #pragma omp critical
                    { if (locMax > stepMaxLeaf) stepMaxLeaf = locMax; }
                }
            }
            if (stepMaxLeaf > maxLeafAnd) maxLeafAnd = stepMaxLeaf;
            for (const auto& ch : st.chunks) {
                covAll.orWith(ch.expectedCov);
                levAnd += ch.ands;
            }
            assert(PaddedVM::bitAnd(S0[st.u], covAll) == S0[st.u]);
        }

        // 5c. Self-verify Final Level checkFinalNear!
        if (lev == LAST_LEV) {
            BigBits keepA = mkPaddedMask(0, 1), keepE = mkPaddedMask(1, 1), keepD = mkPaddedMask(2, 1),
                    keepC = mkPaddedMask(3, 1), keepF = mkPaddedMask(4, 3), keepG = mkPaddedMask(4, 1),
                    keepB = mkPaddedMask(5, 1);
            // Actually keepG is mode where markG[i]==1
            keepG.clear();
            for (int i = 0; i < (int)cur[4].cells.size(); i++) if (markG[i]) {
                const Cell& c = cur[4].cells[i]; keepG.setBit(cur[4].cols[c.colIdx].base + c.t);
            }
            // Check E, B, D, F preds
            for (int i = 0; i < (int)cur[1].cells.size(); i++) if (mark[1][i]) assert(nearBox(goalE(), 500000, 1000000, cur[1].arcs[cur[1].cells[i].arcIdx].a, cur[1].cells[i].box));
            for (int i = 0; i < (int)cur[5].cells.size(); i++) if (mark[5][i]) assert(nearBox(goalB(), 3000000, 625, cur[5].arcs[cur[5].cells[i].arcIdx].a, cur[5].cells[i].box));
            for (int i = 0; i < (int)cur[2].cells.size(); i++) if (mark[2][i]) assert(nearBox(goalD(), 300000, 1000000, cur[2].arcs[cur[2].cells[i].arcIdx].a, cur[2].cells[i].box));
            for (int i = 0; i < (int)cur[4].cells.size(); i++) if (markF[i]) assert(nearBox(goalF(), 300000, 1000000, cur[4].arcs[cur[4].cells[i].arcIdx].a, cur[4].cells[i].box));
            BigBits badC0, badC1, badG0, badG1;
            for (int i = 0; i < (int)cur[3].cells.size(); i++) if (mark[3][i]) {
                const Cell& c = cur[3].cells[i]; Arc a = cur[3].arcs[c.arcIdx].a;
                uint64_t b = cur[3].cols[c.colIdx].base + c.t;
                if (!nearBox(goalC(false), 300000, 1000000, a, c.box)) badC0.setBit(b);
                if (!nearBox(goalC(true), 300000, 1000000, a, c.box)) badC1.setBit(b);
            }
            for (int i = 0; i < (int)cur[4].cells.size(); i++) if (markG[i]) {
                const Cell& c = cur[4].cells[i]; Arc a = cur[4].arcs[c.arcIdx].a;
                uint64_t b = cur[4].cols[c.colIdx].base + c.t;
                if (!nearBox(goalG(false), 300000, 1000000, a, c.box)) badG0.setBit(b);
                if (!nearBox(goalG(true), 300000, 1000000, a, c.box)) badG1.setBit(b);
            }
            for (int i = 0; i < (int)cur[0].cells.size(); i++) if (mark[0][i]) {
                const Cell& c = cur[0].cells[i]; Arc a = cur[0].arcs[c.arcIdx].a;
                BigBits kC = PaddedVM::bitShl(killTrees[0][3][c.colIdx], c.t);
                BigBits kT = PaddedVM::bitShl(killTrees[0][4][c.colIdx], c.t);
                bool ok0 = nearBox(goalA(false), 300000, 1000000, a, c.box) &&
                           (PaddedVM::bitAnd(badC0, kC) == badC0) && (PaddedVM::bitAnd(badG0, kT) == badG0);
                bool ok1 = nearBox(goalA(true), 300000, 1000000, a, c.box) &&
                           (PaddedVM::bitAnd(badC1, kC) == badC1) && (PaddedVM::bitAnd(badG1, kT) == badG1);
                assert(ok0 || ok1);
            }
        }

        printf("L%d VERIFIED (%.1fs) step=%lldx%lld pad=%llu AND=%lld maxLeaf=%lld maxFile=%lld uCols=%lld rects=%lld strips=%lld\n",
               lev, omp_get_wtime() - t0, (long long)stepX, (long long)stepY, (unsigned long long)pad,
               levAnd, maxLeafAnd, maxFileAnd, totalUCols, totalGeoRects, totalGeoStrips);
        fflush(stdout);

        // 6. Emit Lean files if requested!
        bool shouldEmit = !verifyOnly && lev <= maxLevelEmit && (onlyLevelEmit == -1 || onlyLevelEmit == lev);
        if (shouldEmit) {
            LevelExportInfo info;
            info.lev = lev; info.stepX = stepX; info.stepY = stepY; info.pad = pad;
            info.refAngle = (lev >= 1 ? REF_SCHED[lev - 1].refAng : true);
            string pfx = "L" + to_string(lev);

            // 6a. L{lev}_Dom.lean
            {
                ofstream os(outDir + "\\" + pfx + "_Dom.lean", ios::binary);
                os << "import Seven.KernelCore\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\nnoncomputable section\nnamespace Seven.Cert." << pfx << "\n\n";
                os << "def stepX : Nat := " << stepX << "\n";
                os << "def stepY : Nat := " << stepY << "\n";
                os << "def pad : Nat := " << pad << "\n\n";
                for (int k = 0; k < 6; k++) {
                    os << "def gs" << kCap[k] << " : List ArcGroup := [\n";
                    for (int ai = 0; ai < (int)cur[k].arcs.size(); ai++) {
                        const auto& ad = cur[k].arcs[ai];
                        os << "  ⟨" << fmtArc(ad.a) << "," << ad.ox << "," << ad.oy
                           << "," << ad.bitStart << ",[";
                        for (size_t j = 0; j < ad.cloud.size(); j++) {
                            if (j) os << ",";
                            os << "(" << fmtV(ad.cloud[j].first) << "," << fmtV(ad.cloud[j].second) << ")";
                        }
                        os << "],[";
                        const auto& cs = cur[k].colsByArc[ai];
                        for (size_t j = 0; j < cs.size(); j++) {
                            if (j) os << ",";
                            os << fmtCol(cur[k].cols[cs[j]], ad.a);
                        }
                        os << "]⟩" << (ai + 1 < (int)cur[k].arcs.size() ? ",\n" : "\n");
                    }
                    os << "]\n\n";
                    os << "def cols" << kCap[k] << " : List Col := allCols gs" << kCap[k] << "\n";
                    // colTree & blTree
                    vector<string> colStrs(cur[k].cols.size()), blStrs(cur[k].cols.size());
                    for (size_t ci = 0; ci < cur[k].cols.size(); ci++) {
                        const Col& c = cur[k].cols[ci];
                        colStrs[ci] = fmtCol(c, cur[k].arcs[c.arcIdx].a);
                        blStrs[ci] = to_string(c.base * 64ULL + (uint64_t)c.len);
                    }
                    int d = treeDepth(cur[k].cols.size());
                    os << "def colTree" << kCap[k] << " : T16 Col := ";
                    writeT16Generic(os, colStrs, "default", d, 0, 1);
                    os << "\n";
                    os << "def blTree" << kCap[k] << " : T16 Nat := ";
                    writeT16Nat(os, blStrs, 4, 0, 1, 0);
                    os << "\n";
                    BigBits allM = mkPaddedMask(k, 0), keepM = mkPaddedMask(k, 1), deadM = mkPaddedMask(k, 2);
                    os << "def all" << kCap[k] << " : Nat := " << allM.toHex() << "\n";
                    os << "def keep" << kCap[k] << " : Nat := " << keepM.toHex() << "\n";
                    os << "def dead" << kCap[k] << " : Nat := " << deadM.toHex() << "\n";
                    os << "theorem wf" << kCap[k] << " : checkGroupsWf " << kName[k] << " stepX stepY pad gs" << kCap[k] << " 0 = true := by decide +kernel\n";
                    os << "theorem colTreeOk" << kCap[k] << " : checkColTree colTree" << kCap[k] << " cols" << kCap[k] << " 0 = true := by decide +kernel\n";
                    os << "theorem blTreeOk" << kCap[k] << " : checkBLTree blTree" << kCap[k] << " cols" << kCap[k] << " 0 = true := by decide +kernel\n";
                    os << "theorem blZero" << kCap[k] << " : checkTreeZeroOutside 65536 ((1 <<< cols" << kCap[k] << ".length) - 1) blTree" << kCap[k] << " 0 1 = true := by decide +kernel\n";
                    os << "theorem allEq" << kCap[k] << " : Nat.beq (allBitsCols cols" << kCap[k] << " 0) all" << kCap[k] << " = true := by decide +kernel\n";
                    os << "theorem part" << kCap[k] << " : Nat.beq (Nat.lor keep" << kCap[k] << " dead" << kCap[k] << ") all" << kCap[k] << " = true := by decide +kernel\n";
                    if (lev == 0) {
                        os << "theorem init" << kCap[k] << " : checkInitCover " << kName[k] << " stepY gs" << kCap[k] << " = true := by decide +kernel\n";
                    }
                    os << "\n";
                }
                if (lev == LAST_LEV) {
                    BigBits keepF = mkPaddedMask(4, 3), deadF = mkPaddedMask(4, 4), deadG = mkPaddedMask(4, 5), keepG;
                    for (int i = 0; i < (int)cur[4].cells.size(); i++) if (markG[i]) {
                        const Cell& c = cur[4].cells[i]; keepG.setBit(cur[4].cols[c.colIdx].base + c.t);
                    }
                    os << "def keepF : Nat := " << keepF.toHex() << "\n";
                    os << "def deadF : Nat := " << deadF.toHex() << "\n";
                    os << "def keepG : Nat := " << keepG.toHex() << "\n";
                    os << "def deadG : Nat := " << deadG.toHex() << "\n";
                    os << "theorem partF : Nat.beq (Nat.lor keepF deadF) keepT = true := by decide +kernel\n";
                    os << "theorem partG : Nat.beq (Nat.lor keepG deadG) keepT = true := by decide +kernel\n\n";
                }
                os << "end Seven.Cert." << pfx << "\nend\n";
            }

            // 6b. L{lev}_Ref.lean (for lev >= 1)
            if (lev >= 1 && (onlyLevelEmit == -1 || lev == onlyLevelEmit)) {
                info.hasRefine = true;
                RefStep rs = REF_SCHED[lev - 1];
                string prevPfx = "L" + to_string(lev - 1);
                ofstream os(outDir + "\\" + pfx + "_Ref.lean", ios::binary);
                os << "import Seven.Cert." << prevPfx << "_Dom\n";
                os << "import Seven.Cert." << pfx << "_Dom\n\n";
                os << "set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n";
                os << "noncomputable section\nnamespace Seven.Cert." << pfx << "\n\n";
                for (int k = 0; k < 6; k++) {
                    map<array<int, 6>, pair<int,int>> cellLookup;
                    for (int ci = 0; ci < (int)cur[k].cols.size(); ci++) {
                        const Col& c = cur[k].cols[ci];
                        Arc a = cur[k].arcs[c.arcIdx].a;
                        for (int t = 0; t < c.len; t++) {
                            cellLookup[{a.q, a.f ? 1 : 0, a.i, a.d, c.ix, c.iy0 + t}] = {ci, t};
                        }
                    }
                    os << "def refCerts" << kCap[k] << " : List CellRefineCert := List.flatten [\n";
                    vector<string> refItems;
                    for (int ci = 0; ci < (int)prevCur[k].cols.size(); ci++) {
                        const Col& pc = prevCur[k].cols[ci];
                        const ArcData& padA = prevCur[k].arcs[pc.arcIdx];
                        for (int t = 0; t < pc.len; t++) {
                            if (!prevMark[k][pc.cellStart + t]) continue;
                            R b = pc.box(prevStepY, t);
                            i64 mx = rs.refX ? (padA.ox + (i64)(2 * pc.ix + 1) * stepX) : (b.xh + 1);
                            i64 my = rs.refY ? (padA.oy + (i64)(2 * (pc.iy0 + t) + 1) * stepY) : (b.yh + 1);
                            vector<Arc> chArcs;
                            if (!rs.refAng || k == 1) chArcs.push_back(padA.a);
                            else {
                                chArcs.push_back({padA.a.q, padA.a.f, 2*padA.a.i, 2*padA.a.d});
                                chArcs.push_back({padA.a.q, padA.a.f, 2*padA.a.i + 1, 2*padA.a.d});
                            }
                            string s = "⟨" + fmtInt(mx) + "," + fmtInt(my) + ",[";
                            bool firstQ = true;
                            for (const Arc& ca : chArcs) {
                                ArcData cad; cad.init(k, ca);
                                for (int q = 0; q < 4; q++) {
                                    R qb = (q == 0) ? R{b.xl, min(b.xh, mx), b.yl, min(b.yh, my)}
                                         : (q == 1) ? R{b.xl, min(b.xh, mx), max(b.yl, my), b.yh}
                                         : (q == 2) ? R{max(b.xl, mx), b.xh, b.yl, min(b.yh, my)}
                                                    : R{max(b.xl, mx), b.xh, max(b.yl, my), b.yh};
                                    R sub = qb.meet(cad.fr);
                                    if (!firstQ) s += ",";
                                    firstQ = false;
                                    if (!sub.good()) {
                                        s += "⟨0,0⟩";
                                    } else {
                                        int nix = rs.refX ? (2 * pc.ix + (q >> 1)) : pc.ix;
                                        int niy = rs.refY ? (2 * (pc.iy0 + t) + (q & 1)) : (pc.iy0 + t);
                                        auto it = cellLookup.find({ca.q, ca.f ? 1 : 0, ca.i, ca.d, nix, niy});
                                        assert(it != cellLookup.end());
                                        auto [nci, nt] = it->second;
                                        R cb = cur[k].cols[nci].box(stepY, nt);
                                        assert(cb.xl <= sub.xl && sub.xh <= cb.xh && cb.yl <= sub.yl && sub.yh <= cb.yh);
                                        s += "⟨" + to_string(nci) + "," + to_string(nt) + "⟩";
                                    }
                                }
                            }
                            s += "]⟩";
                            refItems.push_back(std::move(s));
                        }
                    }
                    for (size_t i = 0; i < refItems.size(); i += 128) {
                        if (i > 0) os << ",\n";
                        os << "  [";
                        size_t en = min(i + 128, refItems.size());
                        for (size_t j = i; j < en; j++) {
                            if (j > i) os << ",";
                            os << refItems[j];
                        }
                        os << "]";
                    }
                    os << "\n]\n";
                    os << "theorem refine" << kCap[k] << " : checkRefineCover " << kName[k]
                       << " " << fmtBool(rs.refAng)
                       << " " << prevPfx << ".stepY stepY " << prevPfx << ".keep" << kCap[k]
                       << " " << prevPfx << ".cols" << kCap[k] << " cols" << kCap[k] << ".length colTree" << kCap[k]
                       << " refCerts" << kCap[k] << " = true := by decide +kernel\n\n";
                }
                os << "end Seven.Cert." << pfx << "\nend\n";
            }

            // 6c. Per-pair L{lev}_M_{k1}_{k2}.lean + Geo shards!
            // Target weight per geo shard: ~1,500,000 (~30-45s single core at L0/L1), small levels merge multiple pairs!
            for (int k1 = 0; k1 < 6; k1++) for (int k2 = 0; k2 < 6; k2++) {
                if (geoCerts[k1][k2].empty()) continue;
                info.usedPairs.push_back({k1, k2});
                string mMod = pfx + "_M_" + to_string(k1) + "_" + to_string(k2);
                int nCols1 = (int)cur[k1].cols.size();
                int d = treeDepth(nCols1);
                vector<string> hexVals(nCols1);
                for (int ci = 0; ci < nCols1; ci++) hexVals[ci] = killTrees[k1][k2][ci].toHex();

                // Partition geoCerts[k1][k2] into balanced shards (~200k weight per file -> ~10-20s single core!)
                long long maxW = 200000LL;
                vector<vector<const SourceArcCertC*>> shards;
                vector<BigBits> shardCovs;
                {
                    vector<const SourceArcCertC*> curSh;
                    BigBits curCov;
                    long long curW = 0;
                    for (const auto& sc : geoCerts[k1][k2]) {
                        if (!curSh.empty() && curW + sc.costWeight > maxW) {
                            shards.push_back(std::move(curSh));
                            curCov.trim(); shardCovs.push_back(std::move(curCov));
                            curSh.clear(); curCov.clear(); curW = 0;
                        }
                        curSh.push_back(&sc);
                        for (int ci : sc.srcColIdxs) curCov.setBit((uint64_t)ci);
                        curW += sc.costWeight;
                    }
                    if (!curSh.empty()) {
                        shards.push_back(std::move(curSh));
                        curCov.trim(); shardCovs.push_back(std::move(curCov));
                    }
                }
                info.geoShardCount[{k1, k2}] = (int)shards.size();

                // Write L{lev}_M_{k1}_{k2}.lean (noncomputable section skips LCNF/IR!)
                {
                    ofstream os(outDir + "\\" + mMod + ".lean", ios::binary);
                    os << "import Seven.Cert." << pfx << "_Dom\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\nnoncomputable section\nnamespace Seven.Cert." << pfx << "\n\n";
                    os << "def m" << k1 << k2 << " : T16 Nat := ";
                    writeT16Nat(os, hexVals, d, 0, 1, 0);
                    os << "\n\n";
                    BigBits covAll;
                    for (size_t s = 0; s < shardCovs.size(); s++) {
                        os << "def geoCov_" << k1 << "_" << k2 << "_" << s << " : Nat := " << shardCovs[s].toHex() << "\n";
                        covAll.orWith(shardCovs[s]);
                    }
                    covAll.trim();
                    os << "def geoCovAll_" << k1 << "_" << k2 << " : Nat := " << covAll.toHex() << "\n";
                    os << "theorem zeroOk_" << k1 << "_" << k2 << " : checkTreeZeroOutside cols" << kCap[k1]
                       << ".length geoCovAll_" << k1 << "_" << k2 << " m" << k1 << k2 << " 0 1 = true := by decide +kernel\n";
                    if (shardCovs.size() > 1) {
                        os << "theorem covUnion_" << k1 << "_" << k2 << " : Nat.beq (";
                        for (size_t s = 0; s < shardCovs.size(); s++) {
                            if (s + 1 < shardCovs.size()) os << "Nat.lor geoCov_" << k1 << "_" << k2 << "_" << s << " (";
                            else os << "geoCov_" << k1 << "_" << k2 << "_" << s;
                        }
                        for (size_t s = 1; s < shardCovs.size(); s++) os << ")";
                        os << ") geoCovAll_" << k1 << "_" << k2 << " = true := by decide +kernel\n";
                    }
                    os << "\nend Seven.Cert." << pfx << "\nend\n";
                }

                // Write Geo shard files L{lev}_G_{k1}_{k2}_{s}.lean (pure-Nat GeoStream + tiny sub-theorems!)
                for (size_t s = 0; s < shards.size(); s++) {
                    string gMod = pfx + "_G_" + to_string(k1) + "_" + to_string(k2) + "_" + to_string(s);
                    info.geoShardNames.push_back(gMod);
                    ofstream os(outDir + "\\" + gMod + ".lean", ios::binary);
                    os << "import Seven.Cert." << mMod << "\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\nnoncomputable section\nnamespace Seven.Cert." << pfx << "\n\n";
                    // Partition shards[s] into tiny sub-batches (~12k weight -> ~0.5-1.5s, tiny WHNF RAM!)
                    vector<vector<const SourceArcCertC*>> subB;
                    vector<BigBits> subCovs;
                    {
                        vector<const SourceArcCertC*> curB;
                        BigBits curC;
                        long long curW = 0;
                        int lastA1 = -1;
                        const long long subMaxW = 12000LL;
                        for (const SourceArcCertC* sc : shards[s]) {
                            if (!curB.empty() && (curW + sc->costWeight > subMaxW || sc->a1Idx <= lastA1)) {
                                subB.push_back(std::move(curB));
                                curC.trim(); subCovs.push_back(std::move(curC));
                                curB.clear(); curC.clear(); curW = 0; lastA1 = -1;
                            }
                            curB.push_back(sc);
                            for (int ci : sc->srcColIdxs) curC.setBit((uint64_t)ci);
                            curW += sc->costWeight;
                            lastA1 = sc->a1Idx;
                        }
                        if (!curB.empty()) {
                            subB.push_back(std::move(curB));
                            curC.trim(); subCovs.push_back(std::move(curC));
                        }
                    }
                    for (size_t bi = 0; bi < subB.size(); bi++) {
                        string gCovName = (subB.size() == 1) ? ("geoCov_" + to_string(k1) + "_" + to_string(k2) + "_" + to_string(s)) : ("gCov_" + to_string(bi));
                        if (subB.size() > 1)
                            os << "private def " << gCovName << " : Nat := " << subCovs[bi].toHex() << "\n";
                        GeoWriter gw;
                        int prevA1 = -1;
                        for (size_t si = 0; si < subB[bi].size(); si++) {
                            const SourceArcCertC& sc = *subB[bi][si];
                            int a1Skip = sc.a1Idx - (prevA1 + 1);
                            assert(a1Skip >= 0 && a1Skip < 65536);
                            prevA1 = sc.a1Idx;
                            assert(sc.srcColIdxs.size() < 65536 && sc.targets.size() < 65536);
                            gw.push(((u64)a1Skip & 0xFFFFULL)
                                  | (((u64)sc.srcColIdxs.size() & 0xFFFFULL) << 16)
                                  | (((u64)sc.targets.size() & 0xFFFFULL) << 32));
                            for (int ci : sc.srcColIdxs) gw.push((u64)ci);
                            for (const auto& tc : sc.targets) {
                                assert(tc.a2Skip >= 0 && tc.a2Skip < 65536);
                                assert(tc.rayCert.upInit.size() < 256 && tc.rayCert.dnInit.size() < 256);
                                assert(tc.rayCert.iv1 >= 0 && tc.rayCert.iv1 < 64 && tc.rayCert.iw1 >= 0 && tc.rayCert.iw1 < 64);
                                assert(tc.rayCert.iv2 >= 0 && tc.rayCert.iv2 < 64 && tc.rayCert.iw2 >= 0 && tc.rayCert.iw2 < 64);
                                assert(tc.uniStrips.size() < 65536 && tc.clipRects.size() < 65536 && tc.colSlices.size() < 65536);
                                u64 h1 = ((u64)tc.a2Skip & 0xFFFFULL)
                                       | (((u64)tc.rayCert.upInit.size() & 0xFFULL) << 16)
                                       | (((u64)tc.rayCert.iv1 & 0x3FULL) << 24)
                                       | (((u64)tc.rayCert.iw1 & 0x3FULL) << 30)
                                       | (((u64)tc.rayCert.dnInit.size() & 0xFFULL) << 36)
                                       | (((u64)tc.rayCert.iv2 & 0x3FULL) << 44)
                                       | (((u64)tc.rayCert.iw2 & 0x3FULL) << 50);
                                u64 h2 = ((u64)tc.uniStrips.size() & 0xFFFFULL)
                                       | (((u64)tc.clipRects.size() & 0xFFFFULL) << 16)
                                       | (((u64)tc.colSlices.size() & 0xFFFFULL) << 32);
                                gw.push(h1);
                                gw.push(h2);
                                for (const auto& rs : tc.rayCert.upInit) {
                                    assert(rs.m.x >= -33554432LL && rs.m.x < 33554432LL);
                                    assert(rs.m.y >= -33554432LL && rs.m.y < 33554432LL);
                                    assert(rs.iv >= 0 && rs.iv < 64 && rs.iw >= 0 && rs.iw < 64);
                                    gw.push(((u64)(rs.m.x + 33554432LL) & 0x3FFFFFFULL)
                                          | (((u64)(rs.m.y + 33554432LL) & 0x3FFFFFFULL) << 26)
                                          | (((u64)rs.iv & 0x3FULL) << 52)
                                          | (((u64)rs.iw & 0x3FULL) << 58));
                                }
                                for (const auto& rs : tc.rayCert.dnInit) {
                                    assert(rs.m.x >= -33554432LL && rs.m.x < 33554432LL);
                                    assert(rs.m.y >= -33554432LL && rs.m.y < 33554432LL);
                                    assert(rs.iv >= 0 && rs.iv < 64 && rs.iw >= 0 && rs.iw < 64);
                                    gw.push(((u64)(rs.m.x + 33554432LL) & 0x3FFFFFFULL)
                                          | (((u64)(rs.m.y + 33554432LL) & 0x3FFFFFFULL) << 26)
                                          | (((u64)rs.iv & 0x3FULL) << 52)
                                          | (((u64)rs.iw & 0x3FULL) << 58));
                                }
                                for (const auto& u : tc.uniStrips) {
                                    assert(u.dx >= -32768 && u.dx < 32768);
                                    assert(u.uyLo >= -32768 && u.uyLo < 32768);
                                    assert(u.uyHi >= -32768 && u.uyHi < 32768);
                                    gw.push(((u64)(u.dx + 32768) & 0xFFFFULL)
                                          | (((u64)(u.uyLo + 32768) & 0xFFFFULL) << 16)
                                          | (((u64)(u.uyHi + 32768) & 0xFFFFULL) << 32));
                                }
                                for (const auto& r : tc.clipRects) {
                                    assert(r.rx0 + 900000000LL >= 0 && r.rx0 + 900000000LL < 4294967296LL);
                                    assert(r.rx1 + 900000000LL >= 0 && r.rx1 + 900000000LL < 4294967296LL);
                                    assert(r.ry0 + 900000000LL >= 0 && r.ry0 + 900000000LL < 4294967296LL);
                                    assert(r.ry1 + 900000000LL >= 0 && r.ry1 + 900000000LL < 4294967296LL);
                                    gw.push(((u64)(r.rx0 + 900000000LL) & 0xFFFFFFFFULL)
                                          | (((u64)(r.rx1 + 900000000LL) & 0xFFFFFFFFULL) << 32));
                                    gw.push(((u64)(r.ry0 + 900000000LL) & 0xFFFFFFFFULL)
                                          | (((u64)(r.ry1 + 900000000LL) & 0xFFFFFFFFULL) << 32));
                                }
                                for (const auto& [locIdx, cmds] : tc.colSlices) {
                                    assert(locIdx >= 0 && locIdx < 65536 && cmds.size() < 65536);
                                    gw.push(((u64)locIdx & 0xFFFFULL) | (((u64)cmds.size() & 0xFFFFULL) << 16));
                                    for (const auto& c : cmds) {
                                        assert(c.c2Skip >= 0 && c.c2Skip < 65536);
                                        assert(c.lo >= -32 && c.lo <= 31);
                                        assert(c.hi >= -32 && c.hi <= 31);
                                        assert(c.clipId >= 0 && c.clipId < 65536);
                                        gw.push(((u64)c.c2Skip & 0xFFFFULL)
                                              | (((u64)(c.lo + 32) & 0x3FULL) << 16)
                                              | (((u64)(c.hi + 32) & 0x3FULL) << 22)
                                              | ((c.useClip ? 1ULL : 0ULL) << 28)
                                              | (((u64)c.clipId & 0xFFFFULL) << 29));
                                    }
                                }
                            }
                        }
                        auto gChunks = gw.toChunks512();
                        os << "private def gStream_" << bi << " : List Nat := List.flatten [\n";
                        for (size_t j = 0; j < gChunks.size(); j += 128) {
                            if (j > 0) os << ",\n";
                            os << "  [";
                            size_t en = min(j + 128, gChunks.size());
                            for (size_t q = j; q < en; q++) {
                                if (q > j) os << ",";
                                os << gChunks[q].toHex();
                            }
                            os << "]";
                        }
                        os << "\n]\n";
                        os << "private theorem gOk_" << bi
                           << " : verifyGeoShard stepX stepY pad colTree" << kCap[k1]
                           << " gs" << kCap[k1] << " gs" << kCap[k2] << " m" << k1 << k2
                           << " " << subB[bi].size() << " gStream_" << bi << " " << gCovName << " = true := by decide +kernel\n\n";
                    }
                    if (subB.size() == 1) {
                        os << "theorem geoOk_" << k1 << "_" << k2 << "_" << s
                           << " : GeoShardsOk stepX stepY pad colTree" << kCap[k1]
                           << " gs" << kCap[k1] << " gs" << kCap[k2] << " m" << k1 << k2
                           << " geoCov_" << k1 << "_" << k2 << "_" << s << " :=\n"
                           << "  .single " << subB[0].size() << " gStream_0 geoCov_" << k1 << "_" << k2 << "_" << s << " gOk_0\n\n";
                    } else {
                        BigBits pref = subCovs[0];
                        for (size_t bi = 1; bi < subB.size(); bi++) {
                            pref.orWith(subCovs[bi]); pref.trim();
                            string prevName = (bi == 1) ? "gCov_0" : ("gPref_" + to_string(bi - 1));
                            string curName = (bi + 1 == subB.size()) ? ("geoCov_" + to_string(k1) + "_" + to_string(k2) + "_" + to_string(s)) : ("gPref_" + to_string(bi));
                            if (bi + 1 < subB.size())
                                os << "private def " << curName << " : Nat := " << pref.toHex() << "\n";
                            os << "private theorem gEq_" << bi << " : Nat.beq (Nat.lor " << prevName << " gCov_" << bi << ") " << curName << " = true := by decide +kernel\n";
                        }
                        string expr = "(.single " + to_string(subB[0].size()) + " gStream_0 gCov_0 gOk_0)";
                        for (size_t bi = 1; bi < subB.size(); bi++) {
                            expr = "(.union " + expr + " (.single " + to_string(subB[bi].size()) + " gStream_" + to_string(bi) + " gCov_" + to_string(bi) + " gOk_" + to_string(bi) + ") gEq_" + to_string(bi) + ")";
                        }
                        os << "theorem geoOk_" << k1 << "_" << k2 << "_" << s
                           << " : GeoShardsOk stepX stepY pad colTree" << kCap[k1]
                           << " gs" << kCap[k1] << " gs" << kCap[k2] << " m" << k1 << k2
                           << " geoCov_" << k1 << "_" << k2 << "_" << s << " :=\n  " << expr << "\n\n";
                    }
                    os << "end Seven.Cert." << pfx << "\nend\n";
                }
            }

            // 6d. L{lev}_LM.lean (bundles all M_{k1}_{k2} into LevelMats!)
            {
                ofstream os(outDir + "\\" + pfx + "_LM.lean", ios::binary);
                os << "import Seven.Cert." << pfx << "_Dom\n";
                for (auto [k1, k2] : info.usedPairs)
                    os << "import Seven.Cert." << pfx << "_M_" << k1 << "_" << k2 << "\n";
                os << "\nnoncomputable section\nnamespace Seven.Cert." << pfx << "\n\n";
                os << "def lm : LevelMats :=\n  ⟨blTreeA, blTreeE, blTreeD, blTreeC, blTreeT, blTreeB,\n";
                vector<pair<int,int>> all31 = {
                    {0,1},{0,2},{0,3},{0,4},{0,5},
                    {1,0},{1,2},{1,3},{1,4},{1,5},
                    {2,0},{2,1},{2,3},{2,4},{2,5},
                    {3,0},{3,1},{3,2},{3,4},{3,5},
                    {4,0},{4,1},{4,2},{4,3},{4,4},{4,5},
                    {5,0},{5,1},{5,2},{5,3},{5,4}
                };
                for (size_t i = 0; i < all31.size(); i++) {
                    auto [a, b] = all31[i];
                    bool used = !geoCerts[a][b].empty();
                    os << "   " << (used ? ("m" + to_string(a) + to_string(b)) : ".leaf 0")
                       << (i + 1 < all31.size() ? ",\n" : "⟩\n");
                }
                os << "\nend Seven.Cert." << pfx << "\nend\n";
            }

            // 6e. UNSAT shards!
            auto modeExpr = [&](int k, int mode) -> string {
                if (mode == 0) return string("all") + kCap[k];
                if (mode == 1) return string("keep") + kCap[k];
                if (mode == 2) return string("dead") + kCap[k];
                if (mode == 3) return "keepF";
                if (mode == 4) return "deadF";
                return "deadG";
            };
            for (const auto& st : steps) {
                info.unsatStepShards.push_back({st.name, st.u, st.symFG, st.trivialZero, st.zeroVar, (int)st.chunks.size()});
                string stateExpr = "⟨" + modeExpr(0, st.modes[0]) + "," + modeExpr(1, st.modes[1]) + "," +
                                   modeExpr(2, st.modes[2]) + "," + modeExpr(3, st.modes[3]) + "," +
                                   modeExpr(4, st.modes[4]) + "," + modeExpr(4, st.modes[5]) + "," +
                                   modeExpr(5, st.modes[6]) + "⟩";
                if (st.trivialZero) {
                    string uMod = pfx + "_U_" + st.name + "_0";
                    info.unsatShardNames.push_back(uMod);
                    ofstream os(outDir + "\\" + uMod + ".lean", ios::binary);
                    os << "import Seven.Cert." << pfx << "_Dom\n\nnoncomputable section\nnamespace Seven.Cert." << pfx << "\n\n";
                    os << "theorem unsatZero_" << st.name << " : " << modeExpr(varShape[st.zeroVar], st.modes[st.zeroVar])
                       << " = 0 := by decide +kernel\n\n";
                    os << "end Seven.Cert." << pfx << "\nend\n";
                    continue;
                }
                for (size_t ci = 0; ci < st.chunks.size(); ci++) {
                    const auto& ch = st.chunks[ci];
                    string uMod = pfx + "_U_" + st.name + "_" + to_string(ci);
                    info.unsatShardNames.push_back(uMod);
                    ofstream os(outDir + "\\" + uMod + ".lean", ios::binary);
                    os << "import Seven.Cert." << pfx << "_LM\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\nnoncomputable section\nnamespace Seven.Cert." << pfx << "\n\n";
                    string topCovName = "uCov_" + st.name + "_" + to_string(ci);
                    os << "def " << topCovName << " : Nat := " << ch.expectedCov.toHex() << "\n\n";
                    int nextId = 0;
                    string proofExpr = emitProofNodeList(os, ch.nodes, st.u, stateExpr, st.symFG, topCovName, nextId);
                    os << "theorem unsatOk_" << st.name << "_" << ci
                       << " : BranchChunksOk lm " << fmtBool(st.symFG) << " " << st.u << " " << stateExpr
                       << " " << topCovName << " :=\n  " << proofExpr << "\n\n";
                    os << "end Seven.Cert." << pfx << "\nend\n";
                }
                // Write step coverage union check in L{lev}_U_{st.name}_Union.lean
                {
                    string uMod = pfx + "_U_" + st.name + "_Union";
                    info.unsatShardNames.push_back(uMod);
                    ofstream os(outDir + "\\" + uMod + ".lean", ios::binary);
                    os << "import Seven.Cert." << pfx << "_Dom\n";
                    for (size_t ci = 0; ci < st.chunks.size(); ci++)
                        os << "import Seven.Cert." << pfx << "_U_" << st.name << "_" << ci << "\n";
                    os << "\nnoncomputable section\nnamespace Seven.Cert." << pfx << "\n\n";
                    os << "def uCovAll_" << st.name << " : Nat := ";
                    for (size_t ci = 0; ci < st.chunks.size(); ci++) {
                        if (ci + 1 < st.chunks.size()) os << "Nat.lor uCov_" << st.name << "_" << ci << " (";
                        else os << "uCov_" << st.name << "_" << ci;
                    }
                    for (size_t ci = 1; ci < st.chunks.size(); ci++) os << ")";
                    os << "\n";
                    os << "theorem uCovFull_" << st.name << " : Nat.beq (Nat.land "
                       << modeExpr(varShape[st.u], st.modes[st.u]) << " uCovAll_" << st.name << ") "
                       << modeExpr(varShape[st.u], st.modes[st.u]) << " = true := by decide +kernel\n\n";
                    os << "end Seven.Cert." << pfx << "\nend\n";
                }
            }

            // 6f. L15_Final.lean
            if (lev == LAST_LEV) {
                ofstream os(outDir + "\\L" + to_string(LAST_LEV) + "_Final.lean", ios::binary);
                os << "import Seven.Cert.L" << LAST_LEV << "_Dom\n";
                os << "import Seven.Cert.L" << LAST_LEV << "_M_0_3\n";
                os << "import Seven.Cert.L" << LAST_LEV << "_M_0_4\n\n";
                os << "noncomputable section\nnamespace Seven.Cert.L" << LAST_LEV << "\n\n";
                os << "theorem finalNearOk : checkFinalNear stepY colsA colsE colsD colsC colsT colsB "
                   << "keepA keepE keepD keepC keepF keepG keepB m03 m04 = true := by decide +kernel\n\n";
                os << "end Seven.Cert.L" << LAST_LEV << "\nend\n";
            }

            allInfos.push_back(std::move(info));
        }

        if (lev == LAST_LEV) break;

        // 7. Refine to lev + 1 according to REF_SCHED[lev]
        prevCur = cur;
        prevMark = mark;
        prevStepX = stepX;
        prevStepY = stepY;

        RefStep rs = REF_SCHED[lev];
        i64 nextStepX = rs.refX ? (stepX / 2) : stepX;
        i64 nextStepY = rs.refY ? (stepY / 2) : stepY;
        array<ShapeLevel, 6> nxt;
        for (int k = 0; k < 6; k++) {
            vector<int> arcMap(cur[k].arcs.size(), -1);
            bool splitAng = rs.refAng && (k != 1);
            for (int i = 0; i < (int)cur[k].cells.size(); i++) if (mark[k][i]) {
                int ai = cur[k].cells[i].arcIdx;
                if (arcMap[ai] == -1) {
                    arcMap[ai] = (int)nxt[k].arcs.size();
                    Arc a = cur[k].arcs[ai].a;
                    i64 pox = cur[k].arcs[ai].ox, poy = cur[k].arcs[ai].oy;
                    if (!splitAng) { ArcData ad; ad.init(k, a); ad.ox = pox; ad.oy = poy; nxt[k].arcs.push_back(ad); }
                    else {
                        ArcData ad1, ad2;
                        ad1.init(k, {a.q,a.f,2*a.i,2*a.d}); ad1.ox = pox; ad1.oy = poy;
                        ad2.init(k, {a.q,a.f,2*a.i+1,2*a.d}); ad2.ox = pox; ad2.oy = poy;
                        nxt[k].arcs.push_back(ad1); nxt[k].arcs.push_back(ad2);
                    }
                }
            }
            for (int i = 0; i < (int)cur[k].cells.size(); i++) if (mark[k][i]) {
                Cell c = cur[k].cells[i];
                int baseArc = arcMap[c.arcIdx], nca = splitAng ? 2 : 1;
                int ndx = rs.refX ? 2 : 1, ndy = rs.refY ? 2 : 1;
                for (int ca = 0; ca < nca; ca++) {
                    int nai = baseArc + ca; R fr = nxt[k].arcs[nai].fr;
                    i64 ox = nxt[k].arcs[nai].ox, oy = nxt[k].arcs[nai].oy;
                    for (int dx = 0; dx < ndx; dx++) for (int dy = 0; dy < ndy; dy++) {
                        int nix = rs.refX ? (2*c.ix + dx) : c.ix;
                        int niy = rs.refY ? (2*c.iy + dy) : c.iy;
                        R b = {max(ox + (i64)nix*nextStepX, fr.xl), min(ox + (i64)(nix+1)*nextStepX, fr.xh),
                               max(oy + (i64)niy*nextStepY, fr.yl), min(oy + (i64)(niy+1)*nextStepY, fr.yh)};
                        if (b.xl <= b.xh && b.yl <= b.yh) nxt[k].cells.push_back({nai, -1, nix, niy, 0, b});
                    }
                }
            }
            buildColsAndLayout(nxt[k], nextStepX, nextStepY, 31);
        }
        cur = std::move(nxt); curStepX = nextStepX; curStepY = nextStepY;
    }

    // Write manifest for the parallel Lean builder & gen_all.py
    if (!verifyOnly && onlyLevelEmit == -1 && maxLevelEmit == LAST_LEV) {
        ofstream mf(outDir + "\\manifest.txt", ios::binary);
        for (const auto& info : allInfos) {
            mf << "LEVEL " << info.lev << " " << info.stepX << " " << info.stepY << " "
               << info.pad << " " << (info.hasRefine ? 1 : 0) << " " << (info.refAngle ? 1 : 0) << "\n";
            for (auto [k1, k2] : info.usedPairs) {
                mf << "PAIR " << k1 << " " << k2 << " " << info.geoShardCount.at({k1, k2}) << "\n";
            }
            for (const auto& sm : info.unsatStepShards) {
                mf << "STEP " << sm.name << " " << sm.u << " " << (sm.symFG ? 1 : 0) << " "
                   << (sm.trivialZero ? 1 : 0) << " " << sm.zeroVar << " " << sm.numChunks << "\n";
            }
        }
    }
    printf("ALL DONE!\n");
    return 0;
}
