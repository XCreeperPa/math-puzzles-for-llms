"""Standalone zero-float verifier for Route A (Fixed-Four Classification Proposition).

Fixes four pieces in [0, 9]^2:
  D: (3,0), (9,0), (9,3), (7,3)
  F: (0,0), (3,0), (0,4)
  B: [7,9] x [3,5]
  E: closed disk of radius 2 centered at (7,7)

Proves over ALL continuous real translations, rotations, and reflections of the
remaining three pieces {A, C, G} (9 continuous degrees of freedom) that EXACTLY TWO
valid packings exist: Layout 1 and vertically flipped Layout 2.

Zero floating-point arithmetic in all geometric and logical decisions.
"""
import json
import math
from fractions import Fraction as Q
from pathlib import Path
from time import perf_counter

import numpy as np
from numba import njit

from exact_geom import (
    CENTER,
    MODELS,
    build_and_verify_poly,
    cell_pose_bounds_vs_ref,
    cs_q,
    hull_exact,
)
from verify_local import REF_LAYOUTS, verify_layout_cert

FINE = 100000
KEYS = ("A", "C", "G")
VARIANTS = dict(A=1, C=2, G=8)
# Linear wedge constraints for x <= 7:
#   0 <= x <= 7, 0 <= y <= 9, 4x + 3y >= 12, 3x - 4y <= 9.
PLANES = [(-1, 0, 0), (1, 0, 7), (0, -1, 0), (0, 1, 9), (-4, -3, -12), (3, -4, 9)]


def poly_edges(poly):
    return [
        (y1 - y0, x0 - x1, (y1 - y0) * x0 + (x0 - x1) * y0)
        for (x0, y0), (x1, y1) in zip(poly, poly[1:] + poly[:1])
    ]


def minkowski_diff_edges(poly_a, poly_b):
    return poly_edges(hull_exact((x - u, y - v) for x, y in poly_a for u, v in poly_b))


def build_candidates(k, bins, scale, prior, disk_poly, poly_memo):
    step = FINE // scale
    assert step * scale == FINE
    indices = {}
    if prior is not None:
        old_bins, old_scale, rows = prior
        assert bins % old_bins == 0
        factor = bins // old_bins
        for j, x, y in rows:
            b, v = divmod(j, VARIANTS[k])
            for bb in range(b * factor, (b + 1) * factor):
                indices.setdefault(bb * VARIANTS[k] + v, []).append((x, y))
    else:
        indices = {j: [(0, 0)] for j in range(bins * VARIANTS[k])}

    rects = {}
    result = []
    for j, cells in indices.items():
        poly = build_and_verify_poly(k, j, bins, 4, FINE, poly_memo)
        rects[j] = poly
        lim = [
            (a, b, 2 * h * FINE - 2 * max(a * x + b * y for x, y in poly) + step * (abs(a) + abs(b)))
            for a, b, h in PLANES
        ]
        ev = [
            (a, b, 2 * h - step * (abs(a) + abs(b)))
            for a, b, h in minkowski_diff_edges(disk_poly, poly)
        ]

        def pixel_ok(x, y):
            return all(2 * step * (a * x + b * y) <= h for a, b, h in lim) and not all(
                2 * step * (a * x + b * y) < h for a, b, h in ev
            )

        pts = set()
        if prior is not None:
            for x, y in cells:
                lx = max(0, math.ceil(Q(2 * x * scale - scale - old_scale, 2 * old_scale)))
                ux = min(7 * scale, math.floor(Q(2 * x * scale + scale + old_scale, 2 * old_scale)))
                ly = max(0, math.ceil(Q(2 * y * scale - scale - old_scale, 2 * old_scale)))
                uy = min(9 * scale, math.floor(Q(2 * y * scale + scale + old_scale, 2 * old_scale)))
                pts.update((i, l) for i in range(lx, ux + 1) for l in range(ly, uy + 1))
        else:
            left = max(0, math.ceil(Q(-min(x for x, y in poly), step) - Q(1, 2)))
            right = min(7 * scale, math.floor(7 * scale - Q(max(x for x, y in poly), step) + Q(1, 2)))
            bottom = max(0, math.ceil(Q(-min(y for x, y in poly), step) - Q(1, 2)))
            top = min(9 * scale, math.floor(9 * scale - Q(max(y for x, y in poly), step) + Q(1, 2)))
            pts = ((i, l) for i in range(left, right + 1) for l in range(bottom, top + 1))
        result.extend((j, x, y) for x, y in sorted(pts) if pixel_ok(x, y))
    return result, rects


@njit
def pair_check(a, b, start, data, step):
    ok = np.ones((len(a), len(b)), np.bool_)
    for i in range(len(a)):
        oi, x, y = a[i]
        for j in range(len(b)):
            oj, u, v = b[j]
            dx = (u - x) * step
            dy = (v - y) * step
            collision = True
            for t in range(start[oi, oj, 0], start[oi, oj, 1]):
                gx, gy, h = data[t]
                if gx * dx + gy * dy >= h:
                    collision = False
                    break
            ok[i, j] = not collision
    return ok


@njit
def find_triangles(ac, ag, cg):
    keep_a = np.zeros(ac.shape[0], np.bool_)
    keep_c = np.zeros(ac.shape[1], np.bool_)
    keep_g = np.zeros(ag.shape[1], np.bool_)
    count = np.int64(0)
    for i in range(len(keep_a)):
        g_idx = np.flatnonzero(ag[i])
        c_idx = np.flatnonzero(ac[i])
        for j in c_idx:
            for k in g_idx:
                if cg[j, k]:
                    keep_a[i] = True
                    keep_c[j] = True
                    keep_g[k] = True
                    count += 1
    return (keep_a, keep_c, keep_g), count


def build_compat(ar, br, ap, bp, step):
    al = sorted({j for j, _, _ in ar})
    bl = sorted({j for j, _, _ in br})
    ad = {j: i for i, j in enumerate(al)}
    bd = {j: i for i, j in enumerate(bl)}
    starts = np.empty((len(al), len(bl), 2), dtype=np.int64)
    data = []
    assert len(ar) * len(br) < 100_000_000, (len(ar), len(br))
    for i, j in enumerate(al):
        for k, l in enumerate(bl):
            low = len(data)
            data.extend(
                (a, b, h - step * (abs(a) + abs(b)))
                for a, b, h in minkowski_diff_edges(ap[j], bp[l])
            )
            starts[i, k] = (low, len(data))
    arr_a = np.array([(ad[j], x, y) for j, x, y in ar], dtype=np.int64).reshape(-1, 3)
    arr_b = np.array([(bd[j], x, y) for j, x, y in br], dtype=np.int64).reshape(-1, 3)
    arr_d = np.array(data, dtype=np.int64).reshape(-1, 3)
    return pair_check(arr_a, arr_b, starts, arr_d, step)


def ref_specs(ref, k):
    pts = ref[k]
    mid = tuple(sum(p[i] for p in pts) / len(pts) for i in range(2))
    cx, cy = CENTER[k]
    base = [(x - cx, y - cy) for x, y in MODELS[k]]
    out = []
    turns = VARIANTS[k] if k != "G" else 4
    for t in (Q(0), Q(1, 3), Q(1, 2), Q(1)):
        c, s = cs_q(t)
        for fi in range(2 if k == "G" else 1):
            f = 1 - 2 * fi
            rot = [(f * (c * x - s * y), s * x + c * y) for x, y in base]
            for turn in range(turns):
                dx, dy = (mid[i] - sum(p[i] for p in rot) / len(rot) for i in range(2))
                if {(x + dx, y + dy) for x, y in rot} == set(pts):
                    out.append((t, f, turn, fi * turns + turn, dx, dy))
                rot = [(-y, x) for x, y in rot]
    assert out, (ref, k)
    return out, mid


def main():
    if not __debug__:
        raise RuntimeError("Run without Python -O so proof assertions are checked.")

    t0 = perf_counter()
    base_dir = Path(__file__).resolve().parent
    poly_memo = {}
    disk_poly = [(x + 7 * FINE, y + 7 * FINE) for x, y in build_and_verify_poly("E", 0, 1, 4, FINE, poly_memo)]

    refs = [
        REF_LAYOUTS[0],
        {k: [(x, 9 - y) for x, y in REF_LAYOUTS[1][k]] for k in KEYS},
    ]
    specs = [[ref_specs(ref, k) for k in KEYS] for ref in refs]
    radius = Q(1, 60)

    prior = None
    levels = [(24, 10), (48, 20), (96, 40), (192, 100), (384, 200), (768, 500)]
    for bins, scale in levels:
        grids, pools = zip(
            *(
                build_candidates(
                    k,
                    bins,
                    scale,
                    None if prior is None else (prior[0], prior[1], prior[2][i]),
                    disk_poly,
                    poly_memo,
                )
                for i, k in enumerate(KEYS)
            )
        )
        ac, ag = [build_compat(grids[0], grids[i], pools[0], pools[i], FINE // scale) for i in (1, 2)]
        ca, ga = ac.any(axis=0), ag.any(axis=0)
        alive = ac.any(axis=1) & ag.any(axis=1)
        grids = (
            [r for r, ok in zip(grids[0], alive) if ok],
            [r for r, ok in zip(grids[1], ca) if ok],
            [r for r, ok in zip(grids[2], ga) if ok],
        )
        pairs = [ac[alive][:, ca], ag[alive][:, ga], build_compat(grids[1], grids[2], pools[1], pools[2], FINE // scale)]
        marks, nt = find_triangles(*pairs)
        keep = [[cell for cell, live in zip(cl, mask) if live] for cl, mask in zip(grids, marks)]
        prior = (bins, scale, keep)

        flags = []
        for i, k in enumerate(KEYS):
            marks2 = []
            for j, x, y in grids[i]:
                val = 0
                for r in range(2):
                    cands, mid = specs[r][i]
                    if cell_pose_bounds_vs_ref(k, j, x, y, bins, scale, cands, mid, radius, radius, radius):
                        val |= 1 << r
                marks2.append(val)
            flags.append(np.asarray(marks2, dtype=np.uint8))

        strikes = {}
        for i in range(len(grids[0])):
            if not marks[0][i]:
                continue
            c_idx = np.flatnonzero(pairs[0][i])
            g_idx = np.flatnonzero(pairs[1][i])
            for j in c_idx:
                for k_idx in g_idx[pairs[2][j, g_idx]]:
                    label = int(flags[0][i] & flags[1][j] & flags[2][k_idx])
                    strikes[label] = strikes.get(label, 0) + 1
        assert sum(strikes.values()) == int(nt)
        print(
            f"  Level ({bins:3d}/{scale:3d}): kept A={len(keep[0]):2d}, C={len(keep[1]):2d}, G={len(keep[2]):2d}, "
            f"triples={int(nt):4d}, boxes={strikes} ({perf_counter() - t0:.2f}s)",
            flush=True,
        )
        if 0 not in strikes:
            lcert = json.loads((base_dir / "local_certificate.json").read_text(encoding="utf-8"))
            for i in (0, 1):
                verify_layout_cert(lcert["layouts"][i], aniso_spec=(radius, radius), fixed_b=True)
            print(f"FIXED FOUR PROVED (ZERO FLOATS) in {perf_counter() - t0:.2f}s.", flush=True)
            return

    raise AssertionError("Surviving triples were not all contained in the verified local boxes.")


if __name__ == "__main__":
    main()
