"""Pure exact-integer and fractions.Fraction geometric verification primitives.

Zero floating-point arithmetic, zero NumPy/SciPy/Numba/Z3 dependencies.
Shared by standalone certificate verifiers (verify_full_20d.py, verify_fixed_four.py).
"""
import math
from fractions import Fraction as Q

FINE_DEFAULT = 100000

# Original piece models in board units [0, 9]^2 (CCW)
MODELS = dict(
    A=[(Q(0), Q(0)), (Q(5), Q(0)), (Q(5), Q(5)), (Q(0), Q(5))],
    B=[(Q(0), Q(0)), (Q(2), Q(0)), (Q(2), Q(2)), (Q(0), Q(2))],
    C=[(Q(0), Q(0)), (Q(5), Q(0)), (Q(5), Q(2)), (Q(0), Q(2))],
    D=[(Q(0), Q(0)), (Q(6), Q(0)), (Q(2), Q(3)), (Q(0), Q(3))],
    F=[(Q(0), Q(0)), (Q(3), Q(0)), (Q(0), Q(4))],
    G=[(Q(0), Q(0)), (Q(3), Q(0)), (Q(0), Q(4))],
)

# Interior reference centers used for inner_core rotation (all strictly inside each polygon)
CENTER = dict(
    A=(Q(5, 2), Q(5, 2)),
    B=(Q(1), Q(1)),
    C=(Q(5, 2), Q(1)),
    D=(Q(3, 2), Q(3, 2)),
    F=(Q(1), Q(1)),
    G=(Q(1), Q(1)),
)


def cs_q(t: Q):
    """Exact rational (cos(2*atan(t)), sin(2*atan(t)))."""
    d = 1 + t * t
    return (1 - t * t) / d, (2 * t) / d


def hull_exact(pts):
    """Exact Andrew's monotone chain convex hull (CCW, no collinear boundary points)."""
    pts = sorted(set(pts))
    if len(pts) <= 1:
        return tuple(pts)

    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    lower = []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    upper = []
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return tuple(lower[:-1] + upper[:-1])


def poly_normals_exact(poly):
    """Outward normals (nx, ny, h) for CCW polygon: interior is nx*x + ny*y <= h."""
    out = []
    n = len(poly)
    for i in range(n):
        p = poly[i]
        q = poly[(i + 1) % n]
        nx, ny = q[1] - p[1], p[0] - q[0]
        out.append((nx, ny, nx * p[0] + ny * p[1]))
    return out


def verify_inner_core_exact(k: str, j: int, bins: int, poly_int, fine: int = FINE_DEFAULT):
    """Strictly verify in pure Fraction/int arithmetic that the integer polygon `poly_int`
    (scaled by `fine`) is contained in R(theta) * (MODELS[k] - CENTER[k]) for EVERY
    angle theta in the bin encoded by (k, j, bins).
    """
    assert len(poly_int) >= 3
    if k == "E":
        assert j == 0
        r2 = (2 * fine) ** 2
        for x, y in poly_int:
            assert isinstance(x, int) and isinstance(y, int)
            assert x * x + y * y <= r2, f"Disk inner polygon vertex ({x},{y}) outside radius 2!"
        return

    turns = 1 if k in "AB" else 2 if k == "C" else 4
    flips = [1] if k in "ABC" else [1, -1]
    n_var = turns * len(flips)
    bucket, variant = divmod(j, n_var)
    assert 0 <= bucket < bins
    fi, turn = divmod(variant, turns)
    flip = flips[fi]

    pts = []
    for x, y in poly_int:
        assert isinstance(x, int) and isinstance(y, int)
        ux, uy = x, y
        for _ in range(turn):
            ux, uy = uy, -ux
        ux = flip * ux
        pts.append((Q(ux, fine), Q(uy, fine)))

    t0, t1 = Q(bucket, bins), Q(bucket + 1, bins)
    c0, s0 = cs_q(t0)
    c1, s1 = cs_q(t1)
    half_cos_sq = (1 + c0 * c1 + s0 * s1) / 2
    assert half_cos_sq > 0
    num, den = half_cos_sq.numerator, half_cos_sq.denominator
    sc = 10**9
    m = math.isqrt((num * sc * sc) // den)
    gamma = Q(m, sc)
    assert gamma * gamma <= half_cos_sq

    cx, cy = CENTER[k]
    base = [(x - cx, y - cy) for x, y in MODELS[k]]
    for c, s in ((c0, s0), (c1, s1)):
        rot = [(c * x - s * y, s * x + c * y) for x, y in base]
        for nx, ny, h in poly_normals_exact(rot):
            assert h > 0
            limit = h * gamma
            for ux, uy in pts:
                assert nx * ux + ny * uy <= limit, (
                    f"Inner core soundness failed for {k} j={j} bins={bins}"
                )


def exact_pair_forbids_cells(poly_a, poly_b, xa, ya, xb, yb, step_a, step_b):
    """Exact pure-int check: do ALL real placements in box_a x box_b make poly_a and poly_b
    strictly intersect in their interiors?
    box_a = [xa*step_a - step_a/2, xa*step_a + step_a/2] x ...
    Multiply everything by 2 to stay in pure integers!
    """
    # (u, v) in int(poly_a - poly_b) iff poly_b + (u, v) intersects int(poly_a)
    # Relative offset is (t_b - t_a) in [2*xb*step_b - 2*xa*step_a - (step_a+step_b), ...] / 2
    diff = hull_exact((ax - bx, ay - by) for ax, ay in poly_a for bx, by in poly_b)
    r = step_a + step_b
    u0 = 2 * (xb * step_b - xa * step_a) - r
    u1 = 2 * (xb * step_b - xa * step_a) + r
    v0 = 2 * (yb * step_b - ya * step_a) - r
    v1 = 2 * (yb * step_b - ya * step_a) + r
    n = len(diff)
    for i in range(n):
        p = diff[i]
        q = diff[(i + 1) % n]
        dx = q[0] - p[0]
        dy = q[1] - p[1]
        # CCW edge p->q: interior side is dx*(v - 2*p_y) - dy*(u - 2*p_x) > 0
        u = u1 if dy > 0 else u0
        v = v0 if dx > 0 else v1
        if dx * (v - 2 * p[1]) - dy * (u - 2 * p[0]) <= 0:
            return False
    return True


def cell_pose_bounds_vs_ref(
    k: str,
    j: int,
    x: int,
    y: int,
    bins: int,
    scale: int,
    ref_candidates,
    local_center: tuple,
    delta_w: Q,
    delta_h_neg: Q,
    delta_h_pos: Q,
    ray_sign: int = 0,
):
    """Strictly verify in pure Fraction arithmetic whether EVERY real pose in cell (j, x, y)
    at (bins, scale) satisfies the verify_local.py bounds around ONE of `ref_candidates`.

    Each entry in `ref_candidates` is:
        (ref_t, ref_flip, ref_turn, ref_var, ref_anchor_x, ref_anchor_y, ref_rel_vec)
    where `ref_rel_vec = (rx0, ry0)` is the vector from CENTER[k] to `local_center`
    IN THE MODEL FRAME (i.e. before applying theta, flip, turn!), wait — even cleaner:
    in the WORLD frame at reference pose, `local_center = ref_anchor + R_ref * v_local`,
    so under relative rotation dtheta from the reference pose:
        P(local_center) - local_center = (anchor - ref_anchor) + (R(dtheta) - I) * (local_center - ref_anchor)!
    Let (ux, uy) = local_center - ref_anchor (in world coordinates at reference pose!).
    Note that for B in Layout 2:
        local_center = (7, 6), ref_anchor = (8, 5), so (ux, uy) = (-1, 1)!
    For ANY relative angle dtheta in [dth_lo, dth_hi] (signed!),
    using exact monotonicity of cos and sin on small angles |dtheta| <= 1/2:
        P(local_center)_x - local_center_x = (ax - ref_ax) + (cos(dtheta) - 1)*ux - sin(dtheta)*uy
        P(local_center)_y - local_center_y = (ay - ref_ay) + sin(dtheta)*ux + (cos(dtheta) - 1)*uy
    Using exact rational bounds on cos(dtheta) and sin(dtheta) from t in [t0, t1]!
    """
    half = Q(1, 2 * scale)
    ax_lo, ax_hi = Q(x, scale) - half, Q(x, scale) + half
    ay_lo, ay_hi = Q(y, scale) - half, Q(y, scale) + half

    if k == "E":
        ref_ax, ref_ay = local_center
        return (
            abs(ax_lo - ref_ax) <= delta_w
            and abs(ax_hi - ref_ax) <= delta_w
            and abs(ay_lo - ref_ay) <= delta_w
            and abs(ay_hi - ref_ay) <= delta_w
        )

    turns = 1 if k in "AB" else 2 if k == "C" else 4
    flips = [1] if k in "ABC" else [1, -1]
    n_var = turns * len(flips)
    bucket, variant = divmod(j, n_var)
    t0, t1 = Q(bucket, bins), Q(bucket + 1, bins)
    c0, s0 = cs_q(t0)
    c1, s1 = cs_q(t1)

    for ref_t, ref_flip, ref_turn, ref_var, ref_ax, ref_ay in ref_candidates:
        if variant != ref_var:
            continue
        # Relative rotation angle dtheta in world frame:
        # In angular_cover: world_rot(t) = R(turn*pi/2) * diag(flip, 1) * R(2*atan(t)).
        # Relative to world_rot(ref_t):
        #   world_rot(t) * world_rot(ref_t)^{-1} = R(flip * (2*atan(t) - 2*atan(ref_t)))!
        # Let dt_raw = 2*atan(t) - 2*atan(ref_t), then dtheta = ref_flip * dt_raw!
        # Exact cos(dtheta) = cos(dt_raw) = c(t)*c_ref + s(t)*s_ref
        # Exact sin(dtheta) = ref_flip * (s(t)*c_ref - c(t)*s_ref)
        # Since t -> 2*atan(t) is strictly increasing on [0, 1], and for |dt_raw| <= pi/2
        # cos is unimodal (min at endpoints, max <= 1, or max at endpoints if 0 not in [t0, t1])
        # and sin is strictly increasing in dt_raw!
        def ang_ub(a: Q, b: Q) -> Q:
            # exact upper bound on 2*atan(b) - 2*atan(a) for 0 <= a <= b
            return 2 * (b - a) / (1 + a * a)

        # Signed bounds on dtheta:
        if t1 <= ref_t:
            dt_lo_mag = ang_ub(t0, ref_t)  # |dt_raw| <= dt_lo_mag, dt_raw <= 0
            dth_lo, dth_hi = (-dt_lo_mag, Q(0)) if ref_flip == 1 else (Q(0), dt_lo_mag)
        elif t0 >= ref_t:
            dt_hi_mag = ang_ub(ref_t, t1)  # dt_raw >= 0
            dth_lo, dth_hi = (Q(0), dt_hi_mag) if ref_flip == 1 else (-dt_hi_mag, Q(0))
        else:
            # ref_t strictly inside (t0, t1)
            mag_l = ang_ub(t0, ref_t)
            mag_r = ang_ub(ref_t, t1)
            dth_lo, dth_hi = (-mag_l, mag_r) if ref_flip == 1 else (-mag_r, mag_l)

        # Check angle bounds against (delta_h_neg, delta_h_pos) along ray_sign (or symmetric delta_w)
        if ray_sign == 1:
            if dth_lo < -delta_h_neg or dth_hi > delta_h_pos:
                continue
        elif ray_sign == -1:
            if dth_lo < -delta_h_pos or dth_hi > delta_h_neg:
                continue
        else:
            if dth_lo < -delta_w or dth_hi > delta_w:
                continue

        # Exact interval bounds on cos(dtheta) and sin(dtheta) for t in [t0, t1]:
        cr, sr = cs_q(ref_t)
        cd0, sd0 = c0 * cr + s0 * sr, ref_flip * (s0 * cr - c0 * sr)
        cd1, sd1 = c1 * cr + s1 * sr, ref_flip * (s1 * cr - c1 * sr)
        # Ensure we are in the small-angle regime where sin is monotone and cos is concave (cd0, cd1 > 0)
        if cd0 <= 0 or cd1 <= 0:
            continue
        sin_lo, sin_hi = min(sd0, sd1), max(sd0, sd1)
        cos_lo = min(cd0, cd1)
        cos_hi = Q(1) if (t0 <= ref_t <= t1) else max(cd0, cd1)

        # Exact world displacement of verify_local's `local_center`:
        ux, uy = local_center[0] - ref_ax, local_center[1] - ref_ay
        # dx_c = (ax - ref_ax) + (cos - 1)*ux - sin*uy
        # dy_c = (ay - ref_ay) + sin*ux + (cos - 1)*uy
        def mul_iv(coeff: Q, lo: Q, hi: Q):
            return (coeff * lo, coeff * hi) if coeff >= 0 else (coeff * hi, coeff * lo)

        c1_lo, c1_hi = cos_lo - 1, cos_hi - 1
        t1x_lo, t1x_hi = mul_iv(ux, c1_lo, c1_hi)
        t2x_lo, t2x_hi = mul_iv(-uy, sin_lo, sin_hi)
        dx_lo = (ax_lo - ref_ax) + t1x_lo + t2x_lo
        dx_hi = (ax_hi - ref_ax) + t1x_hi + t2x_hi

        t1y_lo, t1y_hi = mul_iv(ux, sin_lo, sin_hi)
        t2y_lo, t2y_hi = mul_iv(uy, c1_lo, c1_hi)
        dy_lo = (ay_lo - ref_ay) + t1y_lo + t2y_lo
        dy_hi = (ay_hi - ref_ay) + t1y_hi + t2y_hi

        if -delta_w <= dx_lo and dx_hi <= delta_w and -delta_w <= dy_lo and dy_hi <= delta_w:
            return True
    return False


def clip_poly_q(poly, nx, ny, h):
    """Exact pure-Fraction Sutherland-Hodgman clip against half-plane nx*x + ny*y <= h."""
    out = []
    n = len(poly)
    for i in range(n):
        p = poly[i]
        q = poly[(i + 1) % n]
        a = nx * p[0] + ny * p[1] - h
        b = nx * q[0] + ny * q[1] - h
        if a <= 0:
            out.append(p)
        if a * b < 0:
            t = a / (a - b)
            out.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
    return out


def _build_base_core(k: str, bucket: int, bins: int, fine: int):
    t0, t1 = Q(bucket, bins), Q(bucket + 1, bins)
    cx, cy = CENTER[k]
    p = [(fine * (x - cx), fine * (y - cy)) for x, y in MODELS[k]]
    c0, s0 = cs_q(t0)
    c1, s1 = cs_q(t1)
    half_cos_sq = (1 + c0 * c1 + s0 * s1) / 2
    sc = 10**9
    shrink = Q(math.isqrt((half_cos_sq.numerator * sc * sc) // half_cos_sq.denominator), sc)
    ends = [
        [(shrink * (c * x - s * y), shrink * (s * x + c * y)) for x, y in p]
        for c, s in ((c0, s0), (c1, s1))
    ]
    base_support = poly_normals_exact(ends[0])
    end_support = poly_normals_exact(ends[1])
    # Clear positive denominators once so integer lattice checks use exact half-planes.
    support = []
    for nx, ny, h in base_support + end_support:
        d = math.lcm(nx.denominator, ny.denominator, h.denominator)
        support.append(tuple(q.numerator * (d // q.denominator) for q in (nx, ny, h)))
    poly_q = ends[0]
    for nx, ny, h in end_support:
        poly_q = clip_poly_q(poly_q, nx, ny, h)
    cands = set()
    for x, y in poly_q:
        fx, fy = math.floor(x), math.floor(y)
        for u in range(fx - 2, fx + 4):
            for v in range(fy - 2, fy + 4):
                if all(nx * u + ny * v <= h for nx, ny, h in support):
                    cands.add((u, v))
    return hull_exact(cands)


def build_and_verify_poly(k: str, j: int, bins: int, disk_q: int, fine: int, poly_memo: dict):
    """Build exact integer inner-core polygon for (k, j, bins, disk_q, fine) and verify soundness."""
    key = (k, j, bins, disk_q, fine)
    if key in poly_memo:
        return poly_memo[key]
    if k == "E":
        assert j == 0
        pts = set()
        for idx in range(disk_q + 1):
            c, s = cs_q(Q(idx, disk_q))
            x = int(2 * fine * c)
            y = int(2 * fine * s)
            for _ in range(4):
                pts.add((x, y))
                x, y = -y, x
        poly = hull_exact(pts)
        verify_inner_core_exact("E", 0, bins, poly, fine)
        poly_memo[key] = poly
        return poly

    turns = 1 if k in "AB" else 2 if k == "C" else 4
    flips = [1] if k in "ABC" else [1, -1]
    n_var = turns * len(flips)
    bucket, variant = divmod(j, n_var)
    fi, turn = divmod(variant, turns)
    flip = flips[fi]

    core_key = ("base", k, bucket, bins, fine)
    if core_key not in poly_memo:
        poly_memo[core_key] = _build_base_core(k, bucket, bins, fine)
    base_poly = poly_memo[core_key]
    q = [(flip * x, y) for x, y in base_poly]
    for _ in range(turn):
        q = [(-y, x) for x, y in q]
    poly = hull_exact(q)
    verify_inner_core_exact(k, j, bins, poly, fine)
    poly_memo[key] = poly
    return poly


def precompute_pair_constraints(poly_a, poly_b, step: int):
    """Exact pure-int Minkowski-difference half-spaces for (poly_a, poly_b) with rounding slack `step`."""
    cons = []
    for i in (0, 1):
        p, q = (poly_a, poly_b) if i == 0 else (poly_b, poly_a)
        sign = 1 if i == 0 else -1
        np_len = len(p)
        for j in range(np_len):
            x, y = p[j]
            xx, yy = p[(j + 1) % np_len]
            nx, ny = sign * (yy - y), sign * (x - xx)
            h = sign * (nx * x + ny * y)
            min_proj = min(sign * (nx * qx + ny * qy) for qx, qy in q)
            h -= min_proj
            h -= step * (abs(nx) + abs(ny))
            cons.append((nx, ny, h - 1, nx * step, ny * step))
    return cons


def exact_band_from_cons(cons, dx: int, side: int):
    """Exact pure-int forbidden y-offset interval [lo, hi] for a single dx."""
    lo, hi = -side, side
    for nx, ny, h1, nxs, nys in cons:
        r = h1 - nxs * dx
        if ny > 0:
            val = r // nys
            if val < hi:
                hi = -side - 1 if val < -side - 1 else val
        elif ny < 0:
            val = -(r // (-nys))
            if val > lo:
                lo = side + 1 if val > side + 1 else val
        elif r < 0:
            return (1, 0)
        if lo > hi:
            return (1, 0)
    return (lo, hi)


def exact_band(poly_a, poly_b, dx: int, step: int, side: int):
    """Exact pure-int forbidden y-offset interval [lo, hi] between poly_a and poly_b at offset dx."""
    return exact_band_from_cons(precompute_pair_constraints(poly_a, poly_b, step), dx, side)
