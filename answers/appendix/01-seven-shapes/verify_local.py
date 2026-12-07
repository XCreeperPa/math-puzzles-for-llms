"""Standalone zero-trust exact-rational verifier for quantitative local uniqueness
of Layout 1 and Layout 2 in the unrestricted 20-dimensional continuous pose space.

Uses ONLY Python built-in arbitrary-precision int and fractions.Fraction.
NO floating-point arithmetic, NO SciPy, NO NumPy, NO Z3, NO external solvers.

Theorem verified by this script:
For each reference layout p* (Layout 1 with delta = 1/75, Layout 2 with delta = 1/70),
in the 20-dimensional continuous pose neighborhood
    |dx_k| <= delta, |dy_k| <= delta, |theta_k| <= delta  (k in {A,B,C,D,F,G}),
    |dx_E| <= delta, |dy_E| <= delta,
where rotations are around the exact rational centers c_k (B around its pivot,
other polygons around their centroids), the ONLY valid packing is z = 0 (p* itself).
"""
import json
import math
import pathlib
import sys
import time
from fractions import Fraction as Q
from itertools import combinations, product

# Exact rational reference layouts in original board units [0, 9]^2 (disk radius 2).
NAMES = ["A", "B", "C", "D", "F", "G", "E"]

REF_LAYOUTS = [
    dict(
        A=[(Q(3), Q(0)), (Q(7), Q(3)), (Q(4), Q(7)), (Q(0), Q(4))],
        B=[(Q(7), Q(3)), (Q(9), Q(3)), (Q(9), Q(5)), (Q(7), Q(5))],
        C=[(Q(0), Q(7)), (Q(5), Q(7)), (Q(5), Q(9)), (Q(0), Q(9))],
        D=[(Q(3), Q(0)), (Q(9), Q(0)), (Q(9), Q(3)), (Q(7), Q(3))],
        E=(Q(7), Q(7)),
        F=[(Q(0), Q(0)), (Q(3), Q(0)), (Q(0), Q(4))],
        G=[(Q(0), Q(4)), (Q(4), Q(7)), (Q(0), Q(7))],
    ),
    dict(
        A=[(Q(0), Q(0)), (Q(5), Q(0)), (Q(5), Q(5)), (Q(0), Q(5))],
        B=[(Q(7), Q(4)), (Q(9), Q(4)), (Q(9), Q(6)), (Q(7), Q(6))],
        C=[(Q(29, 5), Q(22, 5)), (Q(7), Q(6)), (Q(3), Q(9)), (Q(9, 5), Q(37, 5))],
        D=[(Q(7), Q(6)), (Q(9), Q(6)), (Q(9), Q(9)), (Q(3), Q(9))],
        E=(Q(7), Q(2)),
        F=[(Q(0), Q(5)), (Q(3), Q(9)), (Q(0), Q(9))],
        G=[(Q(0), Q(5)), (Q(5), Q(5)), (Q(9, 5), Q(37, 5))],
    ),
]

SQRT2_UB = Q(1414214, 1000000)
assert SQRT2_UB * SQRT2_UB >= 2


def edges(poly):
    return zip(poly, poly[1:] + poly[:1])


def frac_sqrt_ub(q: Q, scale: int = 10**6) -> Q:
    if q == 0:
        return Q(0)
    assert q > 0
    num, den = q.numerator, q.denominator
    target = num * scale * scale
    m = math.isqrt((target + den - 1) // den)
    while m * m * den < target:
        m += 1
    out = Q(m, scale)
    assert out * out >= q
    return out


def exact_sqrt(q: Q) -> Q:
    num, den = q.numerator, q.denominator
    sn, sd = math.isqrt(num), math.isqrt(den)
    assert sn * sn == num and sd * sd == den, f"Expected exact rational square, got {q}"
    return Q(sn, sd)


def verify_reference_layout(coords):
    """Independently verify dimensions, boundary, and pairwise non-overlap of reference layout."""
    def dist2(p, q):
        return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2

    def side_lens2(poly):
        return [dist2(p, q) for p, q in edges(poly)]

    def area2(poly):
        return sum(p[0] * q[1] - p[1] * q[0] for p, q in edges(poly))

    # Check positive CCW orientation and exact side lengths + right angles / areas
    assert side_lens2(coords["A"]) == [25, 25, 25, 25] and area2(coords["A"]) == 50
    assert side_lens2(coords["B"]) == [4, 4, 4, 4] and area2(coords["B"]) == 8
    assert sorted(side_lens2(coords["C"])) == [4, 4, 25, 25] and area2(coords["C"]) == 20
    assert sorted(side_lens2(coords["D"])) == [4, 9, 25, 36] and area2(coords["D"]) == 24
    for t in ("F", "G"):
        assert sorted(side_lens2(coords[t])) == [9, 16, 25] and area2(coords[t]) == 12
    # Check boundary [0, 9]^2
    for k in NAMES:
        if k == "E":
            assert 2 <= coords[k][0] <= 7 and 2 <= coords[k][1] <= 7
        else:
            for x, y in coords[k]:
                assert 0 <= x <= 9 and 0 <= y <= 9
    # Check pairwise polygon separation
    polys = ["A", "B", "C", "D", "F", "G"]
    for a, b in combinations(polys, 2):
        sep = False
        for first, second in ((a, b), (b, a)):
            for p, q in edges(coords[first]):
                nx, ny = q[1] - p[1], p[0] - q[0]
                if min(nx * (v[0] - p[0]) + ny * (v[1] - p[1]) for v in coords[second]) >= 0:
                    sep = True
                    break
            if sep:
                break
        assert sep, f"Reference polygons {a}-{b} overlap!"
    # Check disk E distance >= 2 from every polygon edge
    cx, cy = coords["E"]
    for k in polys:
        for p, q in edges(coords[k]):
            ex, ey = q[0] - p[0], q[1] - p[1]
            t = max(Q(0), min(Q(1), ((cx - p[0]) * ex + (cy - p[1]) * ey) / (ex * ex + ey * ey)))
            fx, fy = p[0] + t * ex, p[1] + t * ey
            assert (cx - fx) ** 2 + (cy - fy) ** 2 >= 4, f"Reference disk E overlaps {k}!"


def eval_r2_q(r2, W: Q, H: Q) -> Q:
    tag = r2[0]
    if tag == "wall":
        _, ew, eh3 = r2
        return ew * W * W + eh3 * H * H * H
    elif tag == "disk":
        _, dW, ew, eh3, rv1_n, rc2_n = r2
        E_m = ew * W * W + eh3 * H * H * H
        S = dW * W + rc2_n * H * H + E_m
        return E_m + Q(1, 4) * (S * S + 2 * H * rv1_n * S)
    elif tag == "poly":
        _, aB, bB, ra, rb, dW, rel1_n, c2_n = r2
        ew = (Q(0) if aB else Q(1, 2) * ra) + (Q(0) if bB else Q(1, 2) * rb)
        eh3 = (ra / 6 if aB else Q(0)) + (rb / 6 if bB else Q(0))
        E_P = ew * W * W + eh3 * H * H * H
        dP_all = dW * W + H * rel1_n + H * H * c2_n + E_P
        if not aB:
            return E_P + W * dP_all
        else:
            return E_P + H * (dW * W + H * H * c2_n + E_P) + Q(1, 2) * H * H * dP_all
    raise AssertionError(f"Unknown r2 tag: {tag}")


def verify_layout_cert(cert, aniso_spec=None, fixed_b: bool = False):
    if not __debug__:
        raise RuntimeError("Run without Python -O so proof assertions are checked.")
    idx = cert["layout_index"]
    coords = REF_LAYOUTS[idx - 1]
    verify_reference_layout(coords)

    delta = Q(cert["delta"])
    assert delta > 0
    if aniso_spec is not None:
        delta_w, delta_h_pos = aniso_spec
        assert delta_w > 0 and delta_h_pos >= delta_w
    else:
        delta_w, delta_h_pos = delta, delta
    piv_b = (Q(cert["pivot"][0]), Q(cert["pivot"][1]))
    sign = int(cert["sign"])
    assert sign in (1, -1)

    centers = {}
    for k, v in coords.items():
        if k == "E":
            centers[k] = v
        elif k == "B":
            centers[k] = piv_b
        else:
            centers[k] = (sum(p[0] for p in v) / len(v), sum(p[1] for p in v) / len(v))

    vidx = {}
    nv = 0
    for k in NAMES:
        if k == "E":
            vidx[k] = (nv, nv + 1)
            nv += 2
        else:
            vidx[k] = (nv, nv + 1, nv + 2)
            nv += 3
    wB_idx = vidx["B"][2]

    def norm_ub(vx, vy):
        return frac_sqrt_ub(vx * vx + vy * vy)

    def vel_row_q(k, p):
        vx = [Q(0)] * nv
        vy = [Q(0)] * nv
        cx, cy = centers[k]
        if k == "E":
            ix, iy = vidx[k]
            vx[ix] = Q(1)
            vy[iy] = Q(1)
        else:
            ix, iy, iw = vidx[k]
            vx[ix] = Q(1)
            vy[iy] = Q(1)
            vx[iw] = -(p[1] - cy)
            vy[iw] = (p[0] - cx)
        return vx, vy

    def first_vel_q(k, p):
        if k != "B":
            return (Q(0), Q(0))
        return (-sign * (p[1] - piv_b[1]), sign * (p[0] - piv_b[0]))

    def sec_const_q(k, p):
        if k != "B":
            return (Q(0), Q(0))
        return (-Q(1, 2) * (p[0] - piv_b[0]), -Q(1, 2) * (p[1] - piv_b[1]))

    # STEP A: Verify Contact-Graph Locking inside ||z||_inf <= delta.
    # For every touching polygon pair (a, b), every NON-active separating edge
    # (reference min_gap < 0) must remain strictly < 0 for ALL ||z||_inf <= delta.
    polys = ["A", "B", "C", "D", "F", "G"]
    poly_groups = []
    for a, b in combinations(polys, 2):
        # Determine if (a, b) is touching (max over all edges of min_gap == 0)
        best_gap = None
        for first, second in ((a, b), (b, a)):
            for p, q in edges(coords[first]):
                ex, ey = q[0] - p[0], q[1] - p[1]
                L = exact_sqrt(ex * ex + ey * ey)
                nx, ny = ey / L, -ex / L
                g = min(nx * (v[0] - p[0]) + ny * (v[1] - p[1]) for v in coords[second])
                if best_gap is None or g > best_gap:
                    best_gap = g
        assert best_gap >= 0
        if best_gap > 0:
            continue  # Non-touching pair: omitting it only relaxes constraints (sound).

        # Touching pair: verify every edge with min_gap < 0 stays strictly < 0 on ||z||_inf <= delta
        branches = []
        for first, second in ((a, b), (b, a)):
            ca, cb = centers[first], centers[second]
            for p, q in edges(coords[first]):
                ex, ey = q[0] - p[0], q[1] - p[1]
                L = exact_sqrt(ex * ex + ey * ey)
                nx, ny = ey / L, -ex / L
                gaps = [nx * (v[0] - p[0]) + ny * (v[1] - p[1]) for v in coords[second]]
                mg = min(gaps)
                if mg < 0:
                    # Pick vertex v achieving min gap mg < 0:
                    # (R(th_a) n0) . (P_b(v) - P_a(p)) <= mg + ||d_b(v)|| + ||d_a(p)|| + |th_a| * ||v - p||
                    vi = gaps.index(mg)
                    v = coords[second][vi]
                    th_b = delta_h_pos if second == "B" else delta_w
                    th_a = delta_h_pos if first == "B" else delta_w
                    db_ub = SQRT2_UB * delta_w + norm_ub(v[0] - cb[0], v[1] - cb[1]) * th_b
                    da_ub = SQRT2_UB * delta_w + norm_ub(p[0] - ca[0], p[1] - ca[1]) * th_a
                    vp_ub = norm_ub(v[0] - p[0], v[1] - p[1]) * th_a
                    assert mg + db_ub + da_ub + vp_ub < 0, (
                        f"Non-active edge failed locking at (dw={delta_w}, dH={delta_h_pos}): {a}-{b}"
                    )
                else:
                    assert mg == 0
                    items = []
                    n1 = (-sign * ny, sign * nx) if first == "B" else (Q(0), Q(0))
                    for v, g in zip(coords[second], gaps):
                        if g == 0:
                            vxa, vya = vel_row_q(first, v)
                            vxb, vyb = vel_row_q(second, v)
                            row = [nx * (vxb[i] - vxa[i]) + ny * (vyb[i] - vya[i]) for i in range(nv)]
                            ra = norm_ub(v[0] - ca[0], v[1] - ca[1])
                            rb = norm_ub(v[0] - cb[0], v[1] - cb[1])
                            dW = 2 * SQRT2_UB + (Q(0) if first == "B" else ra) + (Q(0) if second == "B" else rb)
                            dH = (ra if first == "B" else Q(0)) + (rb if second == "B" else Q(0))
                            a1 = (Q(0) if first == "B" else Q(1, 2) * ra) + (Q(0) if second == "B" else Q(1, 2) * rb) + (Q(0) if first == "B" else dW)
                            b1 = (dW if first == "B" else Q(0)) + (Q(0) if first == "B" else dH)
                            g1 = (Q(1, 2) * ra if first == "B" else Q(0)) + (Q(1, 2) * rb if second == "B" else Q(0)) + (dH if first == "B" else Q(0))
                            v1a = first_vel_q(first, v)
                            v1b = first_vel_q(second, v)
                            rel1 = (v1b[0] - v1a[0], v1b[1] - v1a[1])
                            v1_c = nx * rel1[0] + ny * rel1[1]
                            c2a = sec_const_q(first, v)
                            c2b = sec_const_q(second, v)
                            qval = (n1[0] * rel1[0] + n1[1] * rel1[1]) + (nx * (c2b[0] - c2a[0]) + ny * (c2b[1] - c2a[1]))
                            r2 = ("poly", first == "B", second == "B", ra, rb, dW, norm_ub(*rel1), norm_ub(c2b[0] - c2a[0], c2b[1] - c2a[1]))
                            items.append(dict(row=row, r1=(a1, b1, g1), q=qval, v1=v1_c, r2=r2))
                    branches.append(items)
        assert branches
        poly_groups.append((f"{a}-{b}", branches))

    # Build fixed wall + disk constraints
    fixed = []
    for k in NAMES:
        rad = Q(2) if k == "E" else Q(0)
        pts = [coords[k]] if k == "E" else coords[k]
        cx, cy = centers[k]
        for p in pts:
            vx, vy = vel_row_q(k, p)
            rho = norm_ub(p[0] - cx, p[1] - cy) if k != "E" else Q(0)
            v1 = first_vel_q(k, p)
            c2 = sec_const_q(k, p)
            for val, row, q_val, v1_c in [
                (p[0] - rad, vx, c2[0], v1[0]),
                ((Q(9) - rad) - p[0], [-x for x in vx], -c2[0], -v1[0]),
                (p[1] - rad, vy, c2[1], v1[1]),
                ((Q(9) - rad) - p[1], [-x for x in vy], -c2[1], -v1[1]),
            ]:
                if val == 0:
                    if k == "E":
                        r1 = (Q(0), Q(0), Q(0))
                        r2 = ("wall", Q(0), Q(0))
                    elif k == "B":
                        r1 = (Q(0), Q(0), Q(1, 2) * rho)
                        r2 = ("wall", Q(0), rho / 6)
                    else:
                        r1 = (Q(1, 2) * rho, Q(0), Q(0))
                        r2 = ("wall", Q(1, 2) * rho, Q(0))
                    fixed.append(dict(row=row, r1=r1, q=q_val, v1=v1_c, r2=r2))

    cE = coords["E"]
    vxE, vyE = vel_row_q("E", cE)
    for k in polys:
        cx, cy = centers[k]
        for p, q in edges(coords[k]):
            ex, ey = q[0] - p[0], q[1] - p[1]
            ee = ex * ex + ey * ey
            t0 = max(Q(0), min(Q(1), ((cE[0] - p[0]) * ex + (cE[1] - p[1]) * ey) / ee))
            foot = (p[0] + t0 * ex, p[1] + t0 * ey)
            dx, dy = cE[0] - foot[0], cE[1] - foot[1]
            if dx * dx + dy * dy == 4:
                nx, ny = dx / 2, dy / 2
                rho = norm_ub(foot[0] - cx, foot[1] - cy)
                vxk, vyk = vel_row_q(k, foot)
                row = [nx * (vxE[i] - vxk[i]) + ny * (vyE[i] - vyk[i]) for i in range(nv)]
                v1k = first_vel_q(k, foot)
                rel1 = (-v1k[0], -v1k[1])
                dW = 2 * SQRT2_UB + (Q(0) if k == "B" else rho)
                dH = rho if k == "B" else Q(0)
                a1 = (Q(0) if k == "B" else Q(1, 2) * rho) + Q(1, 4) * dW * dW
                b1 = Q(1, 2) * dW * dH
                g1 = (Q(1, 2) * rho if k == "B" else Q(0)) + Q(1, 4) * dH * dH
                c2k = sec_const_q(k, foot)
                e1 = (-sign * ey, sign * ex) if k == "B" else (Q(0), Q(0))
                slide = (ex * rel1[0] + ey * rel1[1] + 2 * (nx * e1[0] + ny * e1[1])) / ee
                if t0 == 0:
                    slide = max(Q(0), slide)
                if t0 == 1:
                    slide = min(Q(0), slide)
                e_len = exact_sqrt(ee)
                speeds = [Q(0)] if slide == 0 else [Q(0), slide]
                for sp in speeds:
                    # Verify sliding point m(h) = foot + h*sp*e stays ON segment [p, q] for all h in [0, delta_h_pos]
                    assert 0 <= t0 <= 1 and 0 <= t0 + delta_h_pos * sp <= 1, "Sliding point leaves edge!"
                    rv1 = (rel1[0] - sp * ex, rel1[1] - sp * ey)
                    v1_sp = nx * rv1[0] + ny * rv1[1]
                    rc2 = (-c2k[0] - sp * e1[0], -c2k[1] - sp * e1[1])
                    qval = (rv1[0] * rv1[0] + rv1[1] * rv1[1]) / 4 + (nx * rc2[0] + ny * rc2[1])
                    assert sp == 0 or (k == "B" and nx * ex + ny * ey == 0)
                    ew = Q(0) if k == "B" else Q(1, 2) * rho
                    eh3 = (rho / 6 + Q(1, 2) * abs(sp) * e_len) if k == "B" else Q(0)
                    r2 = ("disk", dW, ew, eh3, norm_ub(*rv1), norm_ub(*rc2))
                    fixed.append(dict(row=row, r1=(a1, b1, g1) if sp == 0 else None, q=qval, v1=v1_sp, r2=r2))

    # STEP B: Verify every single active contact branch using ONLY exact rational Farkas duals
    all_choices = list(product(*[br for _, br in poly_groups]))
    assert len(all_choices) == len(cert["branches"]) == cert["num_branches"]

    max_neg_ratio = Q(0)
    max_pos_ratio = Q(0)
    for choice, bcert in zip(all_choices, cert["branches"]):
        items1 = [it for it in fixed if it["r1"] is not None]
        for itlist in choice:
            items1.extend(itlist)
        A1 = [it["row"] for it in items1]

        # Check all 39 duals (19 variables +/-, and -sign * wB)
        seen_targets = set()
        br_neg = Q(0)
        br_A = Q(0)
        br_B = Q(0)
        br_G = Q(0)
        for j, sgn, sparse in bcert["duals1"]:
            assert (j, sgn) not in seen_targets
            seen_targets.add((j, sgn))
            lam = [(int(i), Q(v)) for i, v in sparse]
            assert all(0 <= i < len(A1) and v > 0 for i, v in lam)
            # Verify exact identity: lam^T A1 == -sgn * e_j
            for col in range(nv):
                lhs = sum(v * A1[i][col] for i, v in lam)
                rhs = Q(-sgn) if col == j else Q(0)
                assert lhs == rhs, f"Farkas 1st-order identity mismatch!"
            la = sum(v * items1[i]["r1"][0] for i, v in lam)
            lb = sum(v * items1[i]["r1"][1] for i, v in lam)
            lg = sum(v * items1[i]["r1"][2] for i, v in lam)
            br_neg = max(br_neg, la + lb + lg)
            if j != wB_idx:
                br_A = max(br_A, la)
                br_B = max(br_B, lb)
                br_G = max(br_G, lg)

        expected_targets = {(j, s) for j in range(nv) for s in (1, -1) if not (j == wB_idx and s == sign)}
        assert seen_targets == expected_targets

        # Case 1 (h <= 0, with -delta_w <= h <= 0 and W <= delta_w):
        # max(W, H) <= br_neg * max(W, H)^2 => impossible for 0 < max(W, H) <= delta_w iff br_neg * delta_w < 1
        assert br_neg * delta_w < 1, f"Case h<=0 failed at delta_w={delta_w}: br_neg*delta_w={float(br_neg*delta_w)}"
        max_neg_ratio = max(max_neg_ratio, br_neg * delta_w)

        # Case 2 (h > 0, with W <= delta_w and 0 < H <= delta_h_pos):
        # When B is fixed (fixed_b=True), h = 0 <= 0, so Case 2 is vacuous.
        if fixed_b:
            continue

        # W <= br_A*delta_w*W + br_B*delta_h_pos*W + br_G*H^2 => W <= Cw * H^2
        denom = 1 - br_A * delta_w - br_B * delta_h_pos
        assert denom > 0
        Cw = br_G / denom

        items2 = [it for it in fixed if it["v1"] == 0]
        ok2 = True
        for itlist in choice:
            for it in itlist:
                if it["v1"] < 0:
                    ok2 = False
                    break
                if it["v1"] == 0:
                    items2.append(it)
            if not ok2:
                break
        if not ok2:
            assert bcert["dual2"] is None
            continue

        assert bcert["dual2"] is not None
        A2 = [it["row"] for it in items2]
        mu = [(int(i), Q(v)) for i, v in bcert["dual2"]]
        assert all(0 <= i < len(A2) and v > 0 for i, v in mu)
        assert sum(v for _, v in mu) == 1
        for col in range(nv):
            assert sum(v * A2[i][col] for i, v in mu) == 0, "Farkas 2nd-order identity mismatch!"
        eta = -sum(v * items2[i]["q"] for i, v in mu)
        assert eta > 0

        # Evaluate strict inequality sum mu_i * U2_i(Cw * H^2, H) < eta * H^2 at H = delta
        # (Every term in U2_i(Cw * H^2, H) / H^2 is a non-negative polynomial in H with degree >= 1,
        # hence strictly increasing in H > 0, so checking H = delta proves it for all H in (0, delta]!)
        H = delta_h_pos
        W = Cw * H * H
        rem = sum(v * eval_r2_q(items2[i]["r2"], W, H) for i, v in mu)
        assert rem < eta * H * H, f"Case h>0 failed: rem={float(rem)} >= eta*H^2={float(eta*H*H)}"
        max_pos_ratio = max(max_pos_ratio, rem / (eta * H * H))

    label = f"aniso(dw={delta_w}, dH+={delta_h_pos})" if aniso_spec else f"iso(delta={delta})"
    if fixed_b:
        label += ", fixed B (h=0)"
    ratio_msg = (
        f"  Tightest h<=0 ratio: {float(max_neg_ratio):.5f} (< 1.0) | h>0 skipped (B fixed, h=0)"
        if fixed_b
        else f"  Tightest h<=0 ratio: {float(max_neg_ratio):.5f} (< 1.0) | h>0 ratio: {float(max_pos_ratio):.5f} (< 1.0)"
    )
    print(
        f"VERIFIED Layout {idx} [{label}]: ALL {len(all_choices)} active branches PASSED (pure Fraction)!\n"
        f"  dw={float(delta_w):.6f}, dH+={float(delta_h_pos):.6f} rad (~{float(delta_h_pos)*180/3.14159265:.3f} deg)\n"
        f"{ratio_msg}"
    )


def main():
    if not __debug__:
        raise RuntimeError("Run without Python -O so proof assertions are checked.")
    cert_path = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parent / "local_certificate.json"
    t0 = time.perf_counter()
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    assert cert["version"] == 1 and len(cert["layouts"]) == 2
    aniso_specs = {
        1: (Q(1, 200), Q(1, 30)),  # dw = 0.005, dH+ = 0.03333 (~1.91 deg)
        2: (Q(1, 200), Q(1, 26)),  # dw = 0.005, dH+ = 0.03846 (~2.20 deg)
    }
    for lcert in cert["layouts"]:
        verify_layout_cert(lcert, aniso_spec=None)
        verify_layout_cert(lcert, aniso_spec=aniso_specs[lcert["layout_index"]])
    print(f"ALL LOCAL UNIQUENESS CERTIFICATES VERIFIED (0 floats used) in {time.perf_counter() - t0:.2f}s.")


if __name__ == "__main__":
    main()
