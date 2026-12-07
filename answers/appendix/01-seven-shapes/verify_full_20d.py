"""Standalone ZERO-TRUST exact-integer & exact-Fraction verifier for the
Full Unrestricted 20-Dimensional Seven-Shape Packing Classification Theorem.

THEOREM:
    Let seven closed shapes be placed inside [0, 9]^2 with pairwise disjoint interiors,
    allowing arbitrary real translations, arbitrary real rotations, and reflections:
      A: 5x5 square, B: 2x2 square, C: 5x2 rectangle,
      D: right trapezoid (bases 6 and 2, height 3),
      E: closed disk of radius 2,
      F, G: two congruent 3-4-5 right triangles.
    Then up to the 8 symmetries of the square [0, 9]^2 (D_4) and swapping F with G,
    there are EXACTLY TWO valid packings (Layout 1 and Layout 2), both isolated points
    in the 20-dimensional continuous configuration space.

ZERO-FLOAT END-TO-END VERIFICATION:
  1. Local Uniqueness (100% pure Python int/Fraction):
       Verifies local_certificate.json for Layout 1 (256 contact branches) on
       aniso(dw=1/200, dH+=1/30) and Layout 2 (512 contact branches) on
       aniso(dw=1/200, dH+=1/26).
  2. Stage 0 Exhaustiveness & 10-Branch Partition (exact Fraction + exact int64):
       Verifies ALL 481 Stage-0 inner-core polygons in pure Fraction, cross-checks
       forbidden bands against pure-Python arbitrary-precision exact_band,
       independently refutes all 842/1066 eliminated canonical A cells, and verifies
       the 10 branches form a 100% exhaustive cover of the 224 Stage-0 survivors.
  3. Full Branch Level-by-Level Refutation Replay (exact Fraction + exact int64):
       For EVERY branch and EVERY level (bins, scale, disk_q):
         - Builds & verifies EVERY candidate inner-core polygon in pure Fraction;
         - Cross-checks Minkowski-difference collision tables against pure-Python exact_band;
         - Independently verifies EVERY eliminated cell in C_r[k] \\ S_r[k] has NO
           7-piece completion (for both grid levels and sparse levels, with exact
           (A,E,D,C)->(B,F,G) completeness check where applicable);
         - Verifies F/G domain symmetry (C_r[F] == C_r[G] and S_r[F] == S_r[G]).
  4. Final Containment & F/G Mutual Exclusion (100% pure Python int/Fraction):
       Verifies all 4 EMPTY branches have an empty piece at final level;
       verifies all 6 CONTAINED branches have EVERY surviving pose strictly inside the
       corresponding verified local uniqueness box, AND verifies exact pure-int F/G
       mutual exclusion inside both the F-cluster and the G-cluster.
"""
import argparse
import json
import math
import pathlib
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q

import numpy as np
from numba import njit
from numba.typed import List

from exact_geom import (
    CENTER,
    MODELS,
    build_and_verify_poly,
    cell_pose_bounds_vs_ref,
    cs_q,
    exact_band,
    exact_pair_forbids_cells,
    hull_exact,
)
from verify_local import REF_LAYOUTS, verify_layout_cert

NAMES = ["A", "E", "D", "C", "F", "G", "B"]
BRANCH_ORDER = [
    "L1_a",
    "L1_b",
    "L2_m0",
    "L2_m1",
    "L2_t0",
    "L2_t1",
    "L2_a_c0",
    "L2_a_c1",
    "L2_b_c0",
    "L2_b_c1",
]


# ---------- Self-contained independent exact-integer kernels (ZERO floats) ----------

@njit(nogil=True)
def _pop64(x):
    u = np.uint64(x)
    u = u - ((u >> np.uint64(1)) & np.uint64(0x5555555555555555))
    u = (u & np.uint64(0x3333333333333333)) + ((u >> np.uint64(2)) & np.uint64(0x3333333333333333))
    return np.int64((((u + (u >> np.uint64(4))) & np.uint64(0x0F0F0F0F0F0F0F0F)) * np.uint64(0x0101010101010101)) >> np.uint64(56))


@njit(nogil=True)
def _build_bands(pts, counts, step_i, side_i):
    n = len(pts)
    res = np.zeros((n, n, 2 * side_i + 1, 2), dtype=np.int16)
    for a in range(n):
        for b in range(n):
            lim = res[a, b]
            lim[:, 0] = -side_i
            lim[:, 1] = side_i
            for side_idx in (0, 1):
                p, q = (a, b) if side_idx == 0 else (b, a)
                sgn = 1 if side_idx == 0 else -1
                for j in range(counts[p]):
                    x0, y0 = pts[p, j, 0], pts[p, j, 1]
                    x1, y1 = pts[p, (j + 1) % counts[p], 0], pts[p, (j + 1) % counts[p], 1]
                    nx, ny = sgn * (y1 - y0), sgn * (x0 - x1)
                    h = sgn * (nx * x0 + ny * y0)
                    mp = sgn * (nx * pts[q, 0, 0] + ny * pts[q, 0, 1])
                    for k in range(1, counts[q]):
                        v = sgn * (nx * pts[q, k, 0] + ny * pts[q, k, 1])
                        if v < mp:
                            mp = v
                    h -= mp
                    h -= step_i * (abs(nx) + abs(ny))
                    for dx in range(-side_i, side_i + 1):
                        r = h - step_i * nx * dx - 1
                        u = dx + side_i
                        if ny > 0:
                            val = r // (ny * step_i)
                            if val < lim[u, 1]:
                                lim[u, 1] = max(-side_i - 1, val)
                        elif ny < 0:
                            val = -(r // (-ny * step_i))
                            if val > lim[u, 0]:
                                lim[u, 0] = min(side_i + 1, val)
                        elif r < 0:
                            lim[u, 0] = side_i + 1
    return res


@njit(nogil=True)
def _filter_grid(dom, used, bands, o, x, y):
    s_i = (bands.shape[2] - 1) // 2
    nxt = dom.copy()
    for k in range(7):
        if used[k]:
            continue
        upd = np.empty_like(dom[k])
        f = 0
        for idx in range(len(dom[k])):
            po, px, bits, orig = dom[k][idx]
            lo, hi = bands[o, po, px - x + s_i]
            a0 = max(0, lo + y - orig)
            a1 = min(59, hi + y - orig)
            if a0 <= a1:
                bits &= ~(((np.int64(1) << (a1 - a0 + 1)) - 1) << a0)
            if bits:
                upd[f, 0], upd[f, 1], upd[f, 2], upd[f, 3] = po, px, bits, orig
                f += 1
        if f == 0:
            return False, nxt
        nxt[k] = upd[:f]
    return True, nxt


@njit(nogil=True)
def _ac_grid(dom_target, dom_source, bands):
    s_i = (bands.shape[2] - 1) // 2
    out = np.empty_like(dom_target)
    filled = 0
    for ti in range(len(dom_target)):
        o, xx, bits, origin = dom_target[ti]
        kept = np.int64(0)
        for si in range(len(dom_source)):
            so, sx, sbits, sorig = dom_source[si]
            lo, hi = bands[so, o, xx - sx + s_i]
            # A target height is unsupported by this source row only if
            # it falls in every translated forbidden interval. The
            # intersection depends only on the lowest and highest source heights.
            low_y = sorig + _pop64((sbits & -sbits) - 1)
            high = sbits
            for shift in (1, 2, 4, 8, 16, 32):
                high |= high >> shift
            high_y = sorig + _pop64(high) - 1
            a0 = max(0, lo + high_y - origin)
            a1 = min(59, hi + low_y - origin)
            if a0 <= a1:
                kept |= bits & ~(((np.int64(1) << (a1 - a0 + 1)) - 1) << a0)
            else:
                kept = bits
            if kept == bits:
                break
        if kept:
            out[filled, 0], out[filled, 1], out[filled, 2], out[filled, 3] = o, xx, kept, origin
            filled += 1
    return out[:filled]


@njit(nogil=True)
def _exists_grid(dom, used, bands, rem):
    if rem == 0:
        return True
    which, best = -1, 10**9
    for k in range(7):
        if not used[k]:
            cnt = 0
            for idx in range(len(dom[k])):
                cnt += _pop64(dom[k][idx, 2])
            if cnt < best:
                which, best = k, cnt
    if best == 0:
        return False
    if rem == 1:
        return True
    used[which] = True
    for idx in range(len(dom[which])):
        o, x, bits, orig = dom[which][idx]
        b = bits
        while b:
            bit = b & -b
            y = orig + _pop64(bit - 1)
            b -= bit
            ok, nxt = _filter_grid(dom, used, bands, o, x, y)
            if ok and _exists_grid(nxt, used, bands, rem - 1):
                used[which] = False
                return True
    used[which] = False
    return False


@njit(nogil=True)
def _has_completion_piece(dom, bands, pi, o, x, y):
    used = np.zeros(7, dtype=np.bool_)
    used[pi] = True
    ok, nxt = _filter_grid(dom, used, bands, o, x, y)
    return ok and _exists_grid(nxt, used, bands, 6)


@njit(nogil=True)
def _has_completion_ae(dom, bands, oA, xA, yA, oE, xE, yE):
    used = np.zeros(7, dtype=np.bool_)
    used[0] = True
    used[1] = True
    ok, nxt = _filter_grid(dom, used, bands, oA, xA, yA)
    if not ok:
        return False
    ok2, nxt2 = _filter_grid(nxt, used, bands, oE, xE, yE)
    return ok2 and _exists_grid(nxt2, used, bands, 5)


@njit(nogil=True)
def _filter_ae(dom, bands, oA, xA, yA, oE, xE, yE):
    used = np.zeros(7, dtype=np.bool_)
    used[0] = True
    used[1] = True
    ok, nxt = _filter_grid(dom, used, bands, oA, xA, yA)
    if not ok:
        return False, nxt
    return _filter_grid(nxt, used, bands, oE, xE, yE)


@njit(nogil=True)
def _has_completion_under_ae(d_ae, bands, pi, o, x, y):
    used = np.zeros(7, dtype=np.bool_)
    used[0] = True
    used[1] = True
    used[pi] = True
    ok, nxt = _filter_grid(d_ae, used, bands, o, x, y)
    return ok and _exists_grid(nxt, used, bands, 4)


@njit(nogil=True)
def _compat_grid(bands, o1, x1, y1, o2, x2, y2):
    s_i = (bands.shape[2] - 1) // 2
    lo, hi = bands[o1, o2, x2 - x1 + s_i]
    return not (lo <= y2 - y1 <= hi)


@njit(nogil=True)
def _in_rows(rows, o, x, y):
    orig = 60 * (y // 60)
    bit = np.int64(1) << (y - orig)
    for r in range(len(rows)):
        if rows[r, 0] == o and rows[r, 1] == x and rows[r, 3] == orig:
            return (rows[r, 2] & bit) != 0
    return False


@njit(nogil=True)
def _verify_bf_covered_for_aed(d_ae, bands, oD, xD, yD, allowed_b_rows, allowed_f_rows):
    """Independent completeness check: for fixed (A, E) in d_ae and fixed D=(oD,xD,yD),
    enumerate EVERY valid (C, B, F, G) completion and verify that B is in allowed_b_rows
    and F, G are in allowed_f_rows! Returns True iff 100% covered (zero missed solutions).
    """
    used = np.zeros(7, dtype=np.bool_)
    used[0] = True
    used[1] = True
    used[2] = True
    used[5] = True
    ok1, d1 = _filter_grid(d_ae, used, bands, oD, xD, yD)
    if not ok1:
        return True

    used[3] = True
    for idx_c in range(len(d1[3])):
        oC, xC, bitsC, origC = d1[3][idx_c]
        bc = bitsC
        while bc:
            bitc = bc & -bc
            yC = origC + _pop64(bitc - 1)
            bc -= bitc
            ok2, d2 = _filter_grid(d1, used, bands, oC, xC, yC)
            if not ok2:
                continue
            nb = 0
            for r in range(len(d2[6])):
                nb += _pop64(d2[6][r, 2])
            nf = 0
            for r in range(len(d2[4])):
                nf += _pop64(d2[4][r, 2])
            if nb == 0 or nf == 0:
                continue
            b_arr = np.empty((nb, 3), dtype=np.int64)
            b_in = np.empty(nb, dtype=np.bool_)
            any_b_out = False
            ib = 0
            for r in range(len(d2[6])):
                ob, xb, bitsb, origb = d2[6][r]
                bb = bitsb
                while bb:
                    bitb = bb & -bb
                    yb = origb + _pop64(bitb - 1)
                    b_arr[ib, 0], b_arr[ib, 1], b_arr[ib, 2] = ob, xb, yb
                    ins = _in_rows(allowed_b_rows, ob, xb, yb)
                    b_in[ib] = ins
                    if not ins:
                        any_b_out = True
                    ib += 1
                    bb -= bitb
            f_arr = np.empty((nf, 3), dtype=np.int64)
            f_in = np.empty(nf, dtype=np.bool_)
            any_f_out = False
            iff = 0
            for r in range(len(d2[4])):
                of, xf, bitsf, origf = d2[4][r]
                bf = bitsf
                while bf:
                    bitf = bf & -bf
                    yf = origf + _pop64(bitf - 1)
                    f_arr[iff, 0], f_arr[iff, 1], f_arr[iff, 2] = of, xf, yf
                    ins = _in_rows(allowed_f_rows, of, xf, yf)
                    f_in[iff] = ins
                    if not ins:
                        any_f_out = True
                    iff += 1
                    bf -= bitf
            if not any_b_out and not any_f_out:
                continue

            ff = np.zeros((nf, nf), dtype=np.bool_)
            any_ff = False
            for u in range(nf):
                ou, xu, yu = f_arr[u, 0], f_arr[u, 1], f_arr[u, 2]
                for v in range(u, nf):
                    if _compat_grid(bands, ou, xu, yu, f_arr[v, 0], f_arr[v, 1], f_arr[v, 2]):
                        ff[u, v] = True
                        ff[v, u] = True
                        any_ff = True
            if not any_ff:
                continue
            for i in range(nb):
                ob, xb, yb = b_arr[i, 0], b_arr[i, 1], b_arr[i, 2]
                bi_ok = b_in[i]
                f_ok = np.empty(nf, dtype=np.int64)
                m = 0
                any_fok_out = False
                for u in range(nf):
                    if _compat_grid(bands, ob, xb, yb, f_arr[u, 0], f_arr[u, 1], f_arr[u, 2]):
                        f_ok[m] = u
                        if not f_in[u]:
                            any_fok_out = True
                        m += 1
                if m == 0 or (bi_ok and not any_fok_out):
                    continue
                for p1 in range(m):
                    u = f_ok[p1]
                    for p2 in range(p1, m):
                        v = f_ok[p2]
                        if ff[u, v]:
                            if (not bi_ok) or (not f_in[u]) or (not f_in[v]):
                                return False
    return True


@njit(nogil=True)
def _build_sparse_compat(cells_a, cells_b, step_i, n_polys, diff_start, diff_len, diff_data):
    na, nb = len(cells_a), len(cells_b)
    mat = np.ones((na, nb), dtype=np.bool_)
    for i in range(na):
        oa, xa, ya = cells_a[i, 0], cells_a[i, 1], cells_a[i, 2]
        for j in range(nb):
            ob, xb, yb = cells_b[j, 0], cells_b[j, 1], cells_b[j, 2]
            pid = oa * n_polys + ob
            st = diff_start[pid]
            ln = diff_len[pid]
            u0 = (xb - xa - 1) * step_i
            u1 = (xb - xa + 1) * step_i
            v0 = (yb - ya - 1) * step_i
            v1 = (yb - ya + 1) * step_i
            forbids = True
            for e in range(st, st + ln):
                px = diff_data[e, 0]
                py = diff_data[e, 1]
                dx = diff_data[e, 2]
                dy = diff_data[e, 3]
                u = u1 if dy > 0 else u0
                v = v0 if dx > 0 else v1
                if dx * (v - py) - dy * (u - px) <= 0:
                    forbids = False
                    break
            if forbids:
                mat[i, j] = False
    return mat


@njit(nogil=True)
def _sp_bitcount(arr, nw):
    c = 0
    for w in range(nw):
        v = arr[w]
        if v:
            c += _pop64(v)
    return c


@njit(nogil=True)
def _sp_exists(dom_bits, dom_nw, used_mask, adj_bits, adj_off, adj_stride):
    if used_mask == 127:
        return True
    best_p, best_c = -1, 10**9
    for p in range(7):
        if not (used_mask & (1 << p)):
            c = _sp_bitcount(dom_bits[p], dom_nw[p])
            if c == 0:
                return False
            if c < best_c:
                best_p, best_c = p, c
    if _pop64(used_mask) == 6:
        return True
    n_used = used_mask | (1 << best_p)
    nw_b = dom_nw[best_p]
    max_nw = dom_bits.shape[1]
    nxt = np.empty((7, max_nw), dtype=np.uint64)
    for w in range(nw_b):
        word = dom_bits[best_p, w]
        while word:
            bit = word & -word
            idx = w * 64 + _pop64(bit - 1)
            word -= bit
            ok = True
            for q in range(7):
                if not (n_used & (1 << q)):
                    nw_q = dom_nw[q]
                    base_off = adj_off[best_p, q] + idx * adj_stride[best_p, q]
                    any_nz = np.uint64(0)
                    for u in range(nw_q):
                        v = dom_bits[q, u] & adj_bits[base_off + u]
                        nxt[q, u] = v
                        any_nz |= v
                    if any_nz == 0:
                        ok = False
                        break
            if ok and _sp_exists(nxt, dom_nw, n_used, adj_bits, adj_off, adj_stride):
                return True
    return False


@njit(nogil=True)
def _sp_has_completion(cur_bits, dom_nw, pi, idx, adj_bits, adj_off, adj_stride):
    max_nw = cur_bits.shape[1]
    nxt = np.empty((7, max_nw), dtype=np.uint64)
    for q in range(7):
        if q == pi:
            continue
        nw_q = dom_nw[q]
        base_off = adj_off[pi, q] + idx * adj_stride[pi, q]
        any_nz = np.uint64(0)
        for u in range(nw_q):
            v = cur_bits[q, u] & adj_bits[base_off + u]
            nxt[q, u] = v
            any_nz |= v
        if any_nz == 0:
            return False
    return _sp_exists(nxt, dom_nw, 1 << pi, adj_bits, adj_off, adj_stride)


# ---------- Pure-Fraction row helpers ----------


def _expand_rows(rows):
    out = []
    for o, x, bits, orig in rows:
        b = int(bits)
        while b:
            bit = b & -b
            y = orig + (bit.bit_length() - 1)
            b -= bit
            out.append((int(o), int(x), int(y)))
    return out


def _cells_to_rows(cells):
    by_ox = {}
    for o, x, y in cells:
        orig = 60 * (y // 60)
        by_ox[(o, x, orig)] = by_ox.get((o, x, orig), 0) | (1 << (y - orig))
    rows = [(o, x, bits, orig) for (o, x, orig), bits in sorted(by_ox.items())]
    return np.array(rows, dtype=np.int64) if rows else np.zeros((0, 4), dtype=np.int64)


def _check_distinct_pose_keys(used_polys):
    # The finite search stores (polygon ID, x, y) in place of (j, x, y).
    # Two angular bins of the same piece must remain distinguishable.
    keys = {(k, p) for (k, _), p in used_polys.items()}
    assert len(keys) == len(used_polys), "Distinct angular bins share an inner polygon"


def build_candidates_exact(bins: int, scale: int, disk_q: int, fine: int, parent, e_cond, poly_memo: dict):
    """Build complete exact candidate cell list C_r[k] & verified inner-core polygons for all 7 pieces."""
    step = fine // scale
    assert step * scale == fine
    side = 9 * scale
    pbins, pscale, pmap = parent

    cand_cells = {}
    used_polys = {}
    for k in NAMES:
        turns = 1 if k in "AB" else 2 if k == "C" else 4
        flips = [1] if k in "ABC" else [1, -1]
        n_var = turns * len(flips) if k != "E" else 1
        has_p = k in pmap
        if not has_p:
            allowed_j = [0] if k == "E" else list(range(bins * n_var))
            p_by_j = None
        else:
            assert bins % pbins == 0
            ratio = bins // pbins if k != "E" else 1
            p_by_j = {}
            for pj, px, py in pmap[k]:
                p_by_j.setdefault(pj, []).append((px, py))
            if k == "E":
                allowed_j = [0]
            else:
                aj = set()
                for pj in p_by_j:
                    pb, pv = divmod(pj, n_var)
                    for b in range(pb * ratio, (pb + 1) * ratio):
                        aj.add(b * n_var + pv)
                allowed_j = sorted(aj)

        clist = []
        for j in allowed_j:
            poly = build_and_verify_poly(k, j, bins, disk_q, fine, poly_memo)
            used_polys[(k, j)] = poly
            xs = [pt[0] for pt in poly]
            ys = [pt[1] for pt in poly]
            low_x = max(0, math.ceil(Q(-min(xs), step) - Q(1, 2)))
            high_x = min(side, math.floor(side - Q(max(xs), step) + Q(1, 2)))
            low_y = max(0, math.ceil(Q(-min(ys), step) - Q(1, 2)))
            high_y = min(side, math.floor(side - Q(max(ys), step) + Q(1, 2)))
            if has_p:
                ratio = bins // pbins if k != "E" else 1
                pj = 0 if k == "E" else ((j // n_var) // ratio) * n_var + (j % n_var)
                cand_xy = set()
                if bins == pbins and scale == pscale:
                    for px, py in p_by_j.get(pj, []):
                        if low_x <= px <= high_x and low_y <= py <= high_y:
                            cand_xy.add((px, py))
                else:
                    for px, py in p_by_j.get(pj, []):
                        x0 = max(low_x, math.ceil(Q(2 * px * scale - scale - pscale, 2 * pscale)))
                        x1 = min(high_x, math.floor(Q(2 * px * scale + scale + pscale, 2 * pscale)))
                        y0 = max(low_y, math.ceil(Q(2 * py * scale - scale - pscale, 2 * pscale)))
                        y1 = min(high_y, math.floor(Q(2 * py * scale + scale + pscale, 2 * pscale)))
                        for x in range(x0, x1 + 1):
                            for y in range(y0, y1 + 1):
                                if k == "A" and not (x <= y <= (side + 1) // 2):
                                    continue
                                if k == "E" and e_cond == "ge" and x < y:
                                    continue
                                if k == "E" and e_cond == "le" and x > y:
                                    continue
                                cand_xy.add((x, y))
                for x, y in sorted(cand_xy):
                    clist.append((j, x, y))
            else:
                for x in range(low_x, high_x + 1):
                    for y in range(low_y, high_y + 1):
                        if k == "A" and not (x <= y <= (side + 1) // 2):
                            continue
                        if k == "E" and e_cond == "ge" and x < y:
                            continue
                        if k == "E" and e_cond == "le" and x > y:
                            continue
                        clist.append((j, x, y))
        cand_cells[k] = clist
    return cand_cells, used_polys


def _native_checks(native, groups, bands, piece, workers, fixed=0, allowed=None, project=True):
    """Share one packed domain per group across batches of pinned cells."""
    from grid_replay import pack

    batches = []
    results = []
    for dom, cells in groups:
        result = np.empty(len(cells), dtype=np.uint8)
        results.append(result)
        if not len(cells):
            continue
        packed = pack(dom)
        tasks = np.empty((len(cells), 4), dtype=np.int64)
        tasks[:, 0] = piece
        tasks[:, 1:] = cells
        chunk = max(1, min(256, (len(cells) + 16*workers - 1) // (16*workers)))
        for start in range(0, len(cells), chunk):
            stop = min(start + chunk, len(cells))
            batches.append((packed, tasks[start:stop], result[start:stop]))

    def run(batch):
        packed, tasks, output = batch
        output[:] = native.check(packed, bands, tasks, fixed, allowed, project)

    with ThreadPoolExecutor(max_workers=workers) as ex:
        for _ in ex.map(run, batches):
            pass
    return results


def _check_grid_cells(dom, bands, pi, cells, workers, native):
    if not len(cells):
        return []
    if native is not None:
        return _native_checks(native, [(dom, cells)], bands, pi, workers)[0]
    _has_completion_piece(dom, bands, pi, *cells[0])
    with ThreadPoolExecutor(max_workers=workers) as ex:
        return list(ex.map(lambda c: _has_completion_piece(dom, bands, pi, *c), cells))


def _check_ae_pairs(dom, bands, candidates, workers, native):
    if native is None:
        if candidates:
            _has_completion_ae(dom, bands, *candidates[0][0], *candidates[0][1])
        with ThreadPoolExecutor(max_workers=workers) as ex:
            found = ex.map(lambda p: _has_completion_ae(dom, bands, *p[0], *p[1]), candidates)
            return [p for p, ok in zip(candidates, found) if ok]

    used = np.zeros(7, dtype=np.bool_)
    used[:2] = True
    by_a = {}
    for a, e in candidates:
        by_a.setdefault(a, []).append(e)
    starts, groups = [], []
    for a, es in by_a.items():
        ok, narrowed = _filter_grid(dom, used, bands, *a)
        if ok:
            starts.append(a)
            groups.append((narrowed, es))
    found = _native_checks(native, groups, bands, 1, workers, fixed=1)
    return [(a, e) for a, (_, es), flags in zip(starts, groups, found)
            for e, ok in zip(es, flags) if ok]


def verify_level_transition_grid(bins, scale, disk_q, fine, parent, smap, e_cond, poly_memo, workers,
                                 native=None, grid_search="auto"):
    """Independently verify EVERY eliminated cell C_r[k] \\ S_r[k] at grid level (scale <= 200)."""
    t0 = time.perf_counter()
    step = fine // scale
    side = 9 * scale
    cand_cells, used_polys = build_candidates_exact(bins, scale, disk_q, fine, parent, e_cond, poly_memo)
    _check_distinct_pose_keys(used_polys)
    assert cand_cells["F"] == cand_cells["G"]
    assert set(smap["F"]) == set(smap["G"])
    for k in NAMES:
        cset = set(cand_cells[k])
        for c in smap[k]:
            assert c in cset, f"Surviving cell {c} of {k} not in candidate set at ({bins}/{scale})"

    polys = sorted(set(used_polys.values()))
    poly_to_o = {p: i for i, p in enumerate(polys)}
    pts = np.zeros((len(polys), max(map(len, polys)), 2), dtype=np.int64)
    for i, p in enumerate(polys):
        pts[i, :len(p)] = p
    bands = _build_bands(pts, np.array(list(map(len, polys))), step, side)

    # Cross-check 60 deterministic entries against pure-Python exact_band
    for idx in range(min(60, len(polys) * len(polys))):
        oa = (idx * 37) % len(polys)
        ob = (idx * 91 + 13) % len(polys)
        dx = ((idx * 17) % (2 * side + 1)) - side
        lo_p, hi_p = exact_band(polys[oa], polys[ob], dx, step, side)
        lo_n, hi_n = int(bands[oa, ob, dx + side, 0]), int(bands[oa, ob, dx + side, 1])
        if lo_p > hi_p:
            assert lo_n > hi_n
        else:
            assert (lo_n, hi_n) == (lo_p, hi_p)

    dom = List()
    surv_oxy = []
    for k in NAMES:
        c_oxy = [(poly_to_o[used_polys[(k, j)]], x, y) for j, x, y in cand_cells[k]]
        dom.append(_cells_to_rows(c_oxy))
        surv_oxy.append({(poly_to_o[used_polys[(k, j)]], x, y) for j, x, y in smap[k]})

    # Sound initial AC against A
    for pj in range(1, 7):
        dom[pj] = _ac_grid(dom[pj], dom[0], bands)

    total_refuted = 0
    # Verify A(0) and E(1) refutations first
    for pi in (0, 1):
        cur_cells = _expand_rows(dom[pi])
        refute = [c for c in cur_cells if c not in surv_oxy[pi]]
        if scale == 10:
            print(f"      [({bins}/{scale})] Checking {len(refute)} {NAMES[pi]} cells ({time.perf_counter()-t0:.1f}s)", flush=True)
        bad = _check_grid_cells(dom, bands, pi, refute, workers, native)
        assert not any(bad), f"SOUNDNESS FAILURE at ({bins}/{scale}) {NAMES[pi]}!"
        total_refuted += len(refute)
        dom[pi] = _cells_to_rows([c for c in cur_cells if c in surv_oxy[pi]])
        for pj in range(7):
            if pj != pi:
                dom[pj] = _ac_grid(dom[pj], dom[pi], bands)
        if len(dom[pi]) == 0:
            # Proved empty right here!
            return dict(bins=bins, scale=scale, mode="grid", polys=len(polys), refuted=total_refuted, empty_at=NAMES[pi], seconds=round(time.perf_counter() - t0, 2))

    # Check if (A, E)-pair decomposition applies (exact logical equivalence!)
    a_surv = _expand_rows(dom[0])
    e_surv = _expand_rows(dom[1])
    if len(a_surv) * len(e_surv) <= 600 and (len(a_surv) > 1 or len(e_surv) > 1):
        side_b = (bands.shape[2] - 1) // 2
        ae_cands = []
        for a in a_surv:
            for e in e_surv:
                lo, hi = bands[a[0], e[0], e[1] - a[1] + side_b]
                if not (lo <= e[2] - a[2] <= hi):
                    ae_cands.append((a, e))
        surv_ae = _check_ae_pairs(dom, bands, ae_cands, workers, native)
        if not surv_ae:
            return dict(bins=bins, scale=scale, mode="grid-ae", polys=len(polys), refuted=total_refuted, empty_at="AE", seconds=round(time.perf_counter() - t0, 2))

        if scale <= 10:
            print(f"      [({bins}/{scale})] AE pairs: {len(ae_cands)} -> {len(surv_ae)} ({time.perf_counter()-t0:.1f}s)", flush=True)
        ae_doms = []
        for a, e in surv_ae:
            ok_ae, d_ae = _filter_ae(dom, bands, *a, *e)
            if ok_ae:
                ae_doms.append((a, e, d_ae))

        # Verify D(2) and C(3) under EVERY surviving (A, E) pair:
        # Test EVERY cell c in d_ae[pi]: if it has a completion under (A, E), assert c in surv_oxy[pi]
        # and keep c in d_ae[pi]; if not, it is proved dead for this (A, E) and soundly dropped!
        for pi in (2, 3):
            tp_pi = time.perf_counter()
            groups = [(d_ae, _expand_rows(d_ae[pi])) for _, _, d_ae in ae_doms]
            if native is not None:
                # Measured on the coarse mirrored corner branches: fixing
                # D/C first usually prunes more than merging their heights.
                project = grid_search == "rows" or not (e_cond == "le" and scale == 10)
                results = _native_checks(native, groups, bands, pi, workers, fixed=3, project=project)
            else:
                all_tasks = [(d, c) for d, cells in groups for c in cells]
                if all_tasks:
                    _has_completion_under_ae(all_tasks[0][0], bands, pi, *all_tasks[0][1])
                with ThreadPoolExecutor(max_workers=workers) as ex:
                    ok_flags = iter(ex.map(lambda item: _has_completion_under_ae(item[0], bands, pi, *item[1]), all_tasks))
                    results = [[next(ok_flags) for _ in cells] for _, cells in groups]
            kept_by_ae = [[] for _ in range(len(ae_doms))]
            n_ref_pi = 0
            for ae_idx, ((_, cells), found) in enumerate(zip(groups, results)):
                for c, ok_c in zip(cells, found):
                    if ok_c:
                        assert c in surv_oxy[pi], f"SOUNDNESS FAILURE at ({bins}/{scale}) {NAMES[pi]} under AE: {c} missed!"
                        kept_by_ae[ae_idx].append(c)
                    else:
                        n_ref_pi += 1
            total_refuted += n_ref_pi
            new_ae_doms = []
            for ae_idx, (a, e, d_ae) in enumerate(ae_doms):
                kept_here = kept_by_ae[ae_idx]
                if not kept_here:
                    continue
                d_ae[pi] = _cells_to_rows(kept_here)
                ok_d = True
                for pj in (2, 3, 4, 5, 6):
                    if pj != pi:
                        d_ae[pj] = _ac_grid(d_ae[pj], d_ae[pi], bands)
                        if len(d_ae[pj]) == 0:
                            ok_d = False
                            break
                if ok_d:
                    new_ae_doms.append((a, e, d_ae))
            ae_doms = new_ae_doms
            if scale <= 10:
                print(f"      [({bins}/{scale})] {NAMES[pi]}: tested={sum(len(cells) for _, cells in groups)}, refuted={n_ref_pi}, live_AE={len(ae_doms)} ({time.perf_counter()-tp_pi:.1f}s)", flush=True)
            if not ae_doms:
                return dict(bins=bins, scale=scale, mode="grid-ae", polys=len(polys), refuted=total_refuted, empty_at=NAMES[pi], seconds=round(time.perf_counter() - t0, 2))

        # Independently verify B(6) and F(4)=G(5) coverage across ALL surviving (A, E, D) triples!
        tp_bf = time.perf_counter()
        for _, _, d_ae in ae_doms:
            assert np.array_equal(d_ae[4], d_ae[5]), "F/G domain symmetry broken under AE!"
        allowed_b_rows = _cells_to_rows(sorted(surv_oxy[6]))
        allowed_f_rows = _cells_to_rows(sorted(surv_oxy[4]))
        groups = [(d_ae, _expand_rows(d_ae[2])) for _, _, d_ae in ae_doms]
        count_aed = sum(len(cells) for _, cells in groups)
        if native is not None:
            from grid_replay import pack

            allowed = [np.zeros((0, 4), dtype=np.int64) for _ in NAMES]
            allowed[4] = allowed[5] = allowed_f_rows
            allowed[6] = allowed_b_rows
            results = _native_checks(native, groups, bands, 2, workers, fixed=3, allowed=pack(allowed))
            assert not any(flags.any() for flags in results), f"SOUNDNESS FAILURE at ({bins}/{scale}) B/F coverage!"
        elif count_aed:
            tasks_aed = [(d, c) for d, cells in groups for c in cells]
            _verify_bf_covered_for_aed(tasks_aed[0][0], bands, *tasks_aed[0][1], allowed_b_rows, allowed_f_rows)
            with ThreadPoolExecutor(max_workers=workers) as ex:
                ok_list = list(ex.map(lambda item: _verify_bf_covered_for_aed(item[0], bands, *item[1], allowed_b_rows, allowed_f_rows), tasks_aed))
            assert all(ok_list), f"SOUNDNESS FAILURE at ({bins}/{scale}) B/F coverage!"
        if scale <= 10:
            print(f"      [({bins}/{scale})] B/F coverage: {count_aed} (A,E,D) triples verified ({time.perf_counter()-tp_bf:.1f}s)", flush=True)
        return dict(bins=bins, scale=scale, mode="grid-ae", polys=len(polys), refuted=total_refuted, aed_checked=count_aed, seconds=round(time.perf_counter() - t0, 2))

    # Standard grid refutation for D(2), C(3), B(6), F(4)[=G(5)]
    for pi in (2, 3, 6, 4):
        cur_cells = _expand_rows(dom[pi])
        refute = [c for c in cur_cells if c not in surv_oxy[pi]]
        bad = _check_grid_cells(dom, bands, pi, refute, workers, native)
        assert not any(bad), f"SOUNDNESS FAILURE at ({bins}/{scale}) {NAMES[pi]}!"
        total_refuted += len(refute)
        dom[pi] = _cells_to_rows([c for c in cur_cells if c in surv_oxy[pi]])
        if pi == 4:
            dom[5] = dom[4].copy()
        for pj in range(7):
            if pj != pi:
                dom[pj] = _ac_grid(dom[pj], dom[pi], bands)
        if len(dom[pi]) == 0:
            return dict(bins=bins, scale=scale, mode="grid", polys=len(polys), refuted=total_refuted, empty_at=NAMES[pi], seconds=round(time.perf_counter() - t0, 2))
    return dict(bins=bins, scale=scale, mode="grid", polys=len(polys), refuted=total_refuted, seconds=round(time.perf_counter() - t0, 2))


def verify_level_transition_sparse(bins, scale, disk_q, fine, parent, smap, e_cond, poly_memo, workers):
    """Independently verify EVERY eliminated cell C_r[k] \\ S_r[k] at sparse level (scale >= 400)."""
    t0 = time.perf_counter()
    step = fine // scale
    cand_cells, used_polys = build_candidates_exact(bins, scale, disk_q, fine, parent, e_cond, poly_memo)
    _check_distinct_pose_keys(used_polys)
    assert cand_cells["F"] == cand_cells["G"]
    assert set(smap["F"]) == set(smap["G"])
    for k in NAMES:
        cset = set(cand_cells[k])
        for c in smap[k]:
            assert c in cset, f"Surviving cell {c} of {k} not in candidate set at ({bins}/{scale})"

    polys = sorted(set(used_polys.values()))
    poly_to_o = {p: i for i, p in enumerate(polys)}
    cells_list = []
    surv_oxy = []
    for k in NAMES:
        cl = [(poly_to_o[used_polys[(k, j)]], x, y) for j, x, y in cand_cells[k]]
        cells_list.append(np.array(cl, dtype=np.int64) if cl else np.zeros((0, 3), dtype=np.int64))
        surv_oxy.append({(poly_to_o[used_polys[(k, j)]], x, y) for j, x, y in smap[k]})

    n_polys = len(polys)
    diff_start = np.zeros(n_polys * n_polys, dtype=np.int64)
    diff_len = np.zeros(n_polys * n_polys, dtype=np.int64)
    diff_edges_all = []
    used_o = [sorted(set(int(x) for x in cl[:, 0])) if len(cl) else [] for cl in cells_list]
    done_pairs = set()
    for pa in range(7):
        for pb in range(pa + 1, 7):
            for oa in used_o[pa]:
                for ob in used_o[pb]:
                    if (oa, ob) in done_pairs:
                        continue
                    done_pairs.add((oa, ob))
                    diff = hull_exact((ax - bx, ay - by) for ax, ay in polys[oa] for bx, by in polys[ob])
                    pid = oa * n_polys + ob
                    diff_start[pid] = len(diff_edges_all)
                    diff_len[pid] = len(diff)
                    for p, q in zip(diff, diff[1:] + diff[:1]):
                        diff_edges_all.append((p[0], p[1], q[0] - p[0], q[1] - p[1]))
    diff_data = np.array(diff_edges_all, dtype=np.int64) if diff_edges_all else np.zeros((0, 4), dtype=np.int64)

    compat = [[None] * 7 for _ in range(7)]
    for pa in range(7):
        for pb in range(pa + 1, 7):
            m = _build_sparse_compat(cells_list[pa], cells_list[pb], step, n_polys, diff_start, diff_len, diff_data)
            compat[pa][pb] = m
            compat[pb][pa] = m.T.copy()

    # Cross-check 40 sample entries against pure-Python exact_pair_forbids_cells!
    chk = 0
    for pa in range(7):
        for pb in range(pa + 1, 7):
            if len(cells_list[pa]) and len(cells_list[pb]) and chk < 40:
                ia = (chk * 13) % len(cells_list[pa])
                ib = (chk * 29) % len(cells_list[pb])
                oa, xa, ya = [int(v) for v in cells_list[pa][ia]]
                ob, xb, yb = [int(v) for v in cells_list[pb][ib]]
                forb_q = exact_pair_forbids_cells(polys[oa], polys[ob], xa, ya, xb, yb, step, step)
                assert bool(compat[pa][pb][ia, ib]) == (not forb_q)
                chk += 1

    # Exact AC-3 fixed point
    alive = [np.ones(len(cells_list[p]), dtype=np.bool_) for p in range(7)]
    changed = True
    while changed:
        changed = False
        for pa in range(7):
            for pb in range(7):
                if pa == pb:
                    continue
                if not np.any(alive[pb]):
                    if np.any(alive[pa]):
                        alive[pa][:] = False
                        changed = True
                    continue
                new_a = alive[pa] & compat[pa][pb][:, alive[pb]].any(axis=1)
                if not np.array_equal(new_a, alive[pa]):
                    alive[pa] = new_a
                    changed = True

    alive_idx = [np.flatnonzero(alive[p]) for p in range(7)]
    c_alive = [cells_list[p][alive_idx[p]] for p in range(7)]
    dom_nw = np.array([(len(c_alive[p]) + 63) // 64 for p in range(7)], dtype=np.int64)
    max_nw = max(int(dom_nw.max()), 1)

    adj_off = np.zeros((7, 7), dtype=np.int64)
    adj_stride = np.zeros((7, 7), dtype=np.int64)
    total_words = 0
    for pa in range(7):
        for pb in range(7):
            if pa == pb:
                continue
            adj_off[pa, pb] = total_words
            adj_stride[pa, pb] = int(dom_nw[pb])
            total_words += len(c_alive[pa]) * int(dom_nw[pb])
    adj_bits = np.zeros(max(total_words, 1), dtype=np.uint64)
    for pa in range(7):
        for pb in range(7):
            if pa == pb or len(c_alive[pa]) == 0 or len(c_alive[pb]) == 0:
                continue
            subm = compat[pa][pb][np.ix_(alive_idx[pa], alive_idx[pb])]
            nw_b = int(dom_nw[pb])
            pad = nw_b * 64 - subm.shape[1]
            if pad:
                subm = np.pad(subm, ((0, 0), (0, pad)), constant_values=False)
            packed = np.packbits(subm, axis=1, bitorder="little").view(np.uint64)
            st = int(adj_off[pa, pb])
            adj_bits[st : st + subm.shape[0] * nw_b] = packed.ravel()

    cur_bits = np.zeros((7, max_nw), dtype=np.uint64)
    for p in range(7):
        for i in range(len(c_alive[p])):
            cur_bits[p, i // 64] |= np.uint64(1) << np.uint64(i % 64)

    total_refuted = 0
    for pi in (0, 1, 2, 3, 6, 4):
        n_p = len(c_alive[pi])
        active_idxs = [i for i in range(n_p) if (cur_bits[pi, i // 64] >> np.uint64(i % 64)) & np.uint64(1)]
        refute_idxs = [i for i in active_idxs if (int(c_alive[pi][i, 0]), int(c_alive[pi][i, 1]), int(c_alive[pi][i, 2])) not in surv_oxy[pi]]
        if refute_idxs:
            _sp_has_completion(cur_bits, dom_nw, pi, refute_idxs[0], adj_bits, adj_off, adj_stride)
            with ThreadPoolExecutor(max_workers=workers) as ex:
                bad = list(ex.map(lambda idx: _sp_has_completion(cur_bits, dom_nw, pi, idx, adj_bits, adj_off, adj_stride), refute_idxs))
            assert not any(bad), f"SPARSE SOUNDNESS FAILURE at ({bins}/{scale}) {NAMES[pi]}!"
        total_refuted += len(refute_idxs)
        kept_idxs = [i for i in active_idxs if i not in set(refute_idxs)]
        cur_bits[pi, :] = np.uint64(0)
        for idx in kept_idxs:
            cur_bits[pi, idx // 64] |= np.uint64(1) << np.uint64(idx % 64)
        nw_pi = int(dom_nw[pi])
        for q in range(7):
            if q == pi:
                continue
            for qi in range(len(c_alive[q])):
                if not ((cur_bits[q, qi // 64] >> np.uint64(qi % 64)) & np.uint64(1)):
                    continue
                st = int(adj_off[q, pi]) + qi * nw_pi
                if not np.any(adj_bits[st : st + nw_pi] & cur_bits[pi, :nw_pi]):
                    cur_bits[q, qi // 64] &= ~(np.uint64(1) << np.uint64(qi % 64))
        if pi == 4:
            cur_bits[5, :] = cur_bits[4, :]
    return dict(bins=bins, scale=scale, mode="sparse", polys=len(polys), refuted=total_refuted, seconds=round(time.perf_counter() - t0, 2))


def compute_ref_specs_exact(layout_idx: int, mirror_xy: bool):
    base_lay = REF_LAYOUTS[layout_idx - 1]
    if mirror_xy:
        coords = {
            k: (v[1], v[0]) if k == "E" else [(p[1], p[0]) for p in reversed(v)]
            for k, v in base_lay.items()
        }
        piv_B = (Q(3), Q(7)) if layout_idx == 1 else (Q(6), Q(7))
        ray_sign_B = -1 if layout_idx == 1 else 1
    else:
        coords = base_lay
        piv_B = (Q(7), Q(3)) if layout_idx == 1 else (Q(7), Q(6))
        ray_sign_B = 1 if layout_idx == 1 else -1

    specs = {}
    for k in NAMES:
        if k == "E":
            specs[k] = ([(Q(0), 1, 0, 0, coords["E"][0], coords["E"][1])], coords["E"], 0)
            continue
        cx, cy = CENTER[k]
        base = [(x - cx, y - cy) for x, y in MODELS[k]]
        target_set = set(coords[k])
        turns = 1 if k in "AB" else 2 if k == "C" else 4
        flips = [1] if k in "ABC" else [1, -1]
        cands = []
        for t_ref in (Q(0), Q(1, 3), Q(1, 2), Q(1)):
            c, s = cs_q(t_ref)
            rot = [(c * x - s * y, s * x + c * y) for x, y in base]
            for fi, f in enumerate(flips):
                q = [(f * x, y) for x, y in rot]
                for tr in range(turns):
                    ax = sum(p[0] for p in coords[k]) / len(coords[k]) - sum(p[0] for p in q) / len(q)
                    ay = sum(p[1] for p in coords[k]) / len(coords[k]) - sum(p[1] for p in q) / len(q)
                    if {(x + ax, y + ay) for x, y in q} == target_set:
                        cands.append((t_ref, f, tr, fi * turns + tr, ax, ay))
                    q = [(-y, x) for x, y in q]
        assert cands
        loc_c = piv_B if k == "B" else (
            sum(p[0] for p in coords[k]) / len(coords[k]),
            sum(p[1] for p in coords[k]) / len(coords[k]),
        )
        specs[k] = (cands, loc_c, ray_sign_B if k == "B" else 0)
    return specs


def verify_branch_final_exact(bdata, poly_memo: dict):
    bname = bdata["branch"]
    fine = int(bdata["fine"])
    status = bdata["status"]
    last = bdata["levels"][-1]
    bins, scale, disk_q = int(last["bins"]), int(last["scale"]), int(last["disk_q"])
    step = fine // scale
    smap = {k: [tuple(int(v) for v in c) for c in last["surviving"][k]] for k in NAMES}

    if status == "EMPTY":
        assert any(len(smap[k]) == 0 for k in NAMES)
        return dict(status="EMPTY", final_level=[bins, scale])

    assert status == "CONTAINED"
    lidx = int(bdata["layout_index"])
    mir = bool(bdata["mirror_xy"])
    dw = Q(1, 200)
    dH_pos = Q(1, 30) if lidx == 1 else Q(1, 26)
    specs = compute_ref_specs_exact(lidx, mir)
    for k in ("A", "E", "D", "C", "B"):
        assert len(smap[k]) > 0
        cands, loc_c, rsign = specs[k]
        for j, x, y in smap[k]:
            assert cell_pose_bounds_vs_ref(k, j, x, y, bins, scale, cands, loc_c, dw, dw, dH_pos, rsign)
    cF, lF, rF = specs["F"]
    cG, lG, rG = specs["G"]
    in_F, in_G = [], []
    for j, x, y in smap["F"]:
        okF = cell_pose_bounds_vs_ref("F", j, x, y, bins, scale, cF, lF, dw, dw, dH_pos, rF)
        okG = cell_pose_bounds_vs_ref("F", j, x, y, bins, scale, cG, lG, dw, dw, dH_pos, rG)
        assert okF or okG
        if okF:
            in_F.append((j, x, y))
        if okG:
            in_G.append((j, x, y))
    assert in_F and in_G
    for grp in (in_F, in_G):
        for i in range(len(grp)):
            j1, x1, y1 = grp[i]
            p1 = build_and_verify_poly("F", j1, bins, disk_q, fine, poly_memo)
            for m in range(i, len(grp)):
                j2, x2, y2 = grp[m]
                p2 = build_and_verify_poly("F", j2, bins, disk_q, fine, poly_memo)
                assert exact_pair_forbids_cells(p1, p2, x1, y1, x2, y2, step, step)
    return dict(status="CONTAINED", layout=lidx, mirror=mir, final_level=[bins, scale], fg_clusters=[len(in_F), len(in_G)])


def replay_verify_stage0(s0_data, poly_memo: dict, workers: int, native=None):
    t0 = time.perf_counter()
    fine, bins, scale, disk_q = int(s0_data["fine"]), int(s0_data["bins"]), int(s0_data["scale"]), int(s0_data["disk_q"])
    step, side = fine // scale, 9 * scale
    cand_cells, used_polys = build_candidates_exact(bins, scale, disk_q, fine, (24, 5, {}), None, poly_memo)
    _check_distinct_pose_keys(used_polys)
    polys = sorted(set(used_polys.values()))
    poly_to_o = {p: i for i, p in enumerate(polys)}
    pts = np.zeros((len(polys), max(map(len, polys)), 2), dtype=np.int64)
    for i, p in enumerate(polys):
        pts[i, :len(p)] = p
    bands = _build_bands(pts, np.array(list(map(len, polys))), step, side)
    for idx in range(200):
        oa = (idx * 37) % len(polys)
        ob = (idx * 91 + 13) % len(polys)
        dx = ((idx * 17) % (2 * side + 1)) - side
        lo_p, hi_p = exact_band(polys[oa], polys[ob], dx, step, side)
        lo_n, hi_n = int(bands[oa, ob, dx + side, 0]), int(bands[oa, ob, dx + side, 1])
        if lo_p > hi_p:
            assert lo_n > hi_n
        else:
            assert (lo_n, hi_n) == (lo_p, hi_p)
    dom = List()
    for k in NAMES:
        dom.append(_cells_to_rows([(poly_to_o[used_polys[(k, j)]], x, y) for j, x, y in cand_cells[k]]))
    surv_set = {tuple(int(v) for v in c) for c in s0_data["cells"]}
    refute_a = [(poly_to_o[used_polys[("A", j)]], x, y) for j, x, y in cand_cells["A"] if (j, x, y) not in surv_set]
    assert len(cand_cells["A"]) == len(surv_set) + len(refute_a)
    bad = _check_grid_cells(dom, bands, 0, refute_a, workers, native)
    assert not any(bad), "Stage 0 soundness failure!"
    dt = round(time.perf_counter() - t0, 2)
    print(f"  [VERIFIED] Stage 0 ({bins}/{scale}): {len(polys)} polys (pure Q), 200 band cross-checks, {len(refute_a)}/{len(cand_cells['A'])} A cells refuted in {dt}s!", flush=True)
    return dict(bins=bins, scale=scale, polys=len(polys), total_a=len(cand_cells["A"]), refuted_a=len(refute_a), surviving_a=len(surv_set), seconds=dt)


def main():
    if not __debug__:
        raise RuntimeError("Run without Python -O so proof assertions are checked.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=30)
    parser.add_argument("--branches", nargs="*", default=None)
    parser.add_argument("--resume", action="store_true", help="Resume from existing full_20d_verification_receipt.json")
    parser.add_argument("--backend", choices=("auto", "cpp", "numba"), default="auto")
    parser.add_argument("--grid-search", choices=("auto", "rows", "pin"), default="auto",
                        help="Use adaptive, grouped, or single-cell C++ grid search")
    parser.add_argument("--receipt", type=pathlib.Path, help="Write results to this path")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")

    base = pathlib.Path(__file__).resolve().parent
    receipt_path = args.receipt or base / "full_20d_verification_receipt.json"
    receipt = json.loads(receipt_path.read_text(encoding="utf-8")) if (args.resume and receipt_path.exists()) else dict(branches={})
    t_all = time.perf_counter()
    poly_memo = {}
    native = None
    if args.backend != "numba":
        from subprocess import SubprocessError
        from grid_replay import GridReplay

        try:
            native = GridReplay(project_rows=args.grid_search != "pin")
        except (OSError, RuntimeError, SubprocessError) as exc:
            if args.backend == "cpp":
                raise
            print(f"C++ unavailable ({exc}), using Numba replay.", flush=True)
    print(f"Grid replay backend: {'C++' if native else 'Numba'}", flush=True)

    print("=== STEP 1: Pure-Fraction Verification of Local Uniqueness Certificates ===", flush=True)
    lcert = json.loads((base / "local_certificate.json").read_text(encoding="utf-8"))
    verify_layout_cert(lcert["layouts"][0], aniso_spec=(Q(1, 200), Q(1, 30)))
    verify_layout_cert(lcert["layouts"][1], aniso_spec=(Q(1, 200), Q(1, 26)))
    sys.stdout.flush()
    receipt["local_uniqueness"] = dict(layout1="aniso(1/200,1/30)", layout2="aniso(1/200,1/26)", verified_pure_fraction=True)

    print("\n=== STEP 2: Independent Stage 0 Replay & Exact 10-Branch Partition ===", flush=True)
    s0 = json.loads((base / "full_stage0_b24_s5.json").read_text(encoding="utf-8"))
    assert s0["complete"] and s0["bins"] == 24 and s0["scale"] == 5
    a_cells = [tuple(int(v) for v in c) for c in s0["cells"]]
    if "stage0" not in receipt:
        receipt["stage0"] = replay_verify_stage0(s0, poly_memo, args.workers, native)
        receipt["stage0"]["backend"] = "cpp" if native else "numba"
        receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    else:
        print("  [CACHED] Stage 0 already verified in receipt.", flush=True)

    a_l1a = [c for c in a_cells if 5 <= c[0] <= 9]
    a_l1b = [c for c in a_cells if 10 <= c[0] <= 15]
    a_l2_c0 = [c for c in a_cells if c[0] <= 3 and c[2] <= 14]
    a_l2_c1 = [c for c in a_cells if c[0] >= 19 and c[2] <= 14]
    a_l2_m0 = [c for c in a_cells if c[0] <= 3 and 15 <= c[2] <= 19]
    a_l2_m1 = [c for c in a_cells if c[0] >= 19 and 15 <= c[2] <= 19]
    a_l2_t0 = [c for c in a_cells if c[0] <= 3 and c[2] >= 20]
    a_l2_t1 = [c for c in a_cells if c[0] >= 19 and c[2] >= 20]
    assert (set(a_l1a) | set(a_l1b) | set(a_l2_c0) | set(a_l2_c1) | set(a_l2_m0) | set(a_l2_m1) | set(a_l2_t0) | set(a_l2_t1)) == set(a_cells)

    branch_init = {
        "L1_a": (a_l1a, None),
        "L1_b": (a_l1b, None),
        "L2_m0": (a_l2_m0, None),
        "L2_m1": (a_l2_m1, None),
        "L2_t0": (a_l2_t0, None),
        "L2_t1": (a_l2_t1, None),
        "L2_a_c0": (a_l2_c0, "ge"),
        "L2_a_c1": (a_l2_c1, "ge"),
        "L2_b_c0": (a_l2_c0, "le"),
        "L2_b_c1": (a_l2_c1, "le"),
    }

    print("\n=== STEP 3: Independent Level-by-Level Replay & Final Verification of All 10 Branches ===", flush=True)
    selected = args.branches if args.branches else BRANCH_ORDER
    for bname in selected:
        if bname in receipt["branches"] and receipt["branches"][bname].get("verified"):
            print(f"  [CACHED] Branch {bname} already fully verified in receipt.", flush=True)
            continue
        tb = time.perf_counter()
        bdata = json.loads((base / f"full_branch_{bname}.json").read_text(encoding="utf-8"))
        init_a, exp_e = branch_init[bname]
        assert bdata["e_cond"] == exp_e
        fine = int(bdata["fine"])
        parent = (24, 5, dict(A=set(init_a)))
        lvl_reports = []
        for li, lvl in enumerate(bdata["levels"]):
            bins, scale, disk_q = int(lvl["bins"]), int(lvl["scale"]), int(lvl["disk_q"])
            smap = {k: [tuple(int(v) for v in c) for c in lvl["surviving"][k]] for k in NAMES}
            if scale <= 200:
                rep = verify_level_transition_grid(
                    bins, scale, disk_q, fine, parent, smap, exp_e, poly_memo, args.workers,
                    native, args.grid_search,
                )
                rep["backend"] = "cpp" if native else "numba"
                if native:
                    if args.grid_search == "auto":
                        rep["grid_search"] = "hybrid" if exp_e == "le" and scale == 10 else "rows"
                    else:
                        rep["grid_search"] = args.grid_search
            else:
                rep = verify_level_transition_sparse(bins, scale, disk_q, fine, parent, smap, exp_e, poly_memo, args.workers)
            lvl_reports.append(rep)
            print(f"    [{bname}] L{li} ({bins}/{scale}, {rep['mode']}) VERIFIED in {rep['seconds']}s (polys={rep['polys']}, refuted={rep['refuted']})", flush=True)
            parent = (bins, scale, {k: set(smap[k]) for k in NAMES})

        final_rep = verify_branch_final_exact(bdata, poly_memo)
        receipt["branches"][bname] = dict(
            verified=True,
            seconds=round(time.perf_counter() - tb, 2),
            final=final_rep,
            levels=lvl_reports,
        )
        receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
        print(f"  [VERIFIED] Branch {bname:7s} [{final_rep['status']}] FULLY REPLAYED & CERTIFIED in {receipt['branches'][bname]['seconds']}s!", flush=True)

    all_done = all(b in receipt["branches"] and receipt["branches"][b].get("verified") for b in BRANCH_ORDER)
    receipt["all_10_branches_verified"] = all_done
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    if all_done:
        print(f"\nQ.E.D.!! FULL UNRESTRICTED 20D SEVEN-SHAPE PACKING CLASSIFICATION COMPLETELY VERIFIED (ZERO FLOATS) in {time.perf_counter()-t_all:.1f}s!", flush=True)
    else:
        print(f"\nPartial verification finished in {time.perf_counter()-t_all:.1f}s (remaining branches: {[b for b in BRANCH_ORDER if b not in receipt['branches']]}).", flush=True)


if __name__ == "__main__":
    main()
