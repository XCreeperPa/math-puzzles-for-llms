// Exact finite grid replay. Geometry and pose-cell coverage remain in Python.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <vector>

#ifdef _WIN32
#define EXPORT extern "C" __declspec(dllexport)
#else
#define EXPORT extern "C"
#endif

namespace {
constexpr int pieces = 7;
constexpr int triangle_f = 4;
constexpr int triangle_g = 5;
constexpr int square_b = 6;
constexpr int all = (1 << pieces) - 1;
constexpr int outside_pieces = (1 << triangle_f) | (1 << triangle_g) | (1 << square_b);

struct Pose { int shape, x, y; };
struct Row {
    int shape, x, origin;
    int16_t target_lo, target_hi;
    uint64_t poses, outside;
    bool operator==(const Row&) const = default;
};
using Domains = std::array<std::vector<Row>, pieces>;

class Replay {
    const int16_t* bands;
    int polygons, side, width;
    const bool require_outside;
    bool symmetric_triangles = false;
    std::array<Domains, pieces + 1> levels;

    static constexpr unsigned triangles = (1 << triangle_f) | (1 << triangle_g);

    const std::vector<Row>& domain(const Domains& domains, int k, unsigned remaining) const {
        return domains[symmetric_triangles && (remaining & triangles) == triangles
                       && k == triangle_g ? triangle_f : k];
    }

    static uint64_t interval(int lower, int upper) {
        const int lo = std::max(0, lower);
        const int hi = std::min(59, upper);
        return lo <= hi ? ((uint64_t{1} << (hi - lo + 1)) - 1) << lo : 0;
    }

    const int16_t* band_at(int shape, int other, int dx) const {
        return bands + 2 * ((int64_t(shape) * polygons + other) * width + dx + side);
    }

    uint64_t conflicts(Pose p, const Row& r, int height_span = 0) const {
        const auto* band = band_at(p.shape, r.shape, r.x - p.x);
        return interval(band[0] + p.y + height_span - r.origin, band[1] + p.y - r.origin);
    }

    bool compatible_rows(const Row& a, uint64_t a_bits, const Row& b, uint64_t b_bits) const {
        if (!a_bits || !b_bits)
            return false;
        const auto* band = band_at(a.shape, b.shape, b.x - a.x);
        // The extrema of y_b - y_a are attained by opposite endpoints.
        const int offset = b.origin - a.origin;
        const int low = offset + std::countr_zero(b_bits) - (std::bit_width(a_bits) - 1);
        const int high = offset + (std::bit_width(b_bits) - 1) - std::countr_zero(a_bits);
        return low < band[0] || high > band[1];
    }

    bool filter(const Domains& src, Domains& dst, unsigned remaining, Pose p,
                unsigned previous, bool order_triangles = false, int height_span = 0) {
        for (unsigned q = remaining; q; q &= q - 1) {
            const int k = std::countr_zero(q);
            if (symmetric_triangles && (remaining & triangles) == triangles && k == triangle_g)
                continue;
            auto& to = dst[k];
            to.clear();
            for (const Row& r : domain(src, k, previous)) {
                auto available = r.poses & ~conflicts(p, r, height_span);
                if (order_triangles && k == triangle_g) {
                    if (r.shape < p.shape || (r.shape == p.shape && r.x < p.x))
                        continue;
                    if (r.shape == p.shape && r.x == p.x && p.y >= r.origin) {
                        const int below = std::min(60, p.y - r.origin);
                        available &= ~((uint64_t{1} << below) - 1);
                    }
                }
                if (available)
                    to.push_back({r.shape, r.x, r.origin, r.target_lo, r.target_hi,
                                  available, r.outside & available});
            }
            if (to.empty())
                return false;
        }
        return true;
    }

    bool search(int level, unsigned remaining, bool need_outside) {
        if (!remaining)
            return !need_outside;
        auto& domains = levels[level];
        int best_count = INT32_MAX, which = -1;
        unsigned can_be_outside = 0;
        for (unsigned q = remaining; q; q &= q - 1) {
            const int k = std::countr_zero(q);
            int count = 0;
            for (const Row& r : domain(domains, k, remaining)) {
                count += std::popcount(r.poses);
                if (need_outside && r.outside)
                    can_be_outside |= 1u << k;
            }
            if (!count)
                return false;
            if (count < best_count) {
                best_count = count;
                which = k;
            }
        }
        if (need_outside && !can_be_outside)
            return false;
        const unsigned chosen = 1u << which;
        const unsigned rest = remaining ^ chosen;
        if (!rest)
            return true;
        const bool must_choose_outside = need_outside && can_be_outside == chosen;
        if (!(rest & (rest - 1))) {
            const auto& other = domain(domains, std::countr_zero(rest), remaining);
            for (const Row& r : domains[which]) {
                for (const Row& s : other) {
                    if (!need_outside ? compatible_rows(r, r.poses, s, s.poses)
                                      : compatible_rows(r, r.outside, s, s.poses)
                                        || compatible_rows(r, r.poses, s, s.outside))
                        return true;
                }
            }
            return false;
        }
        for (const Row& r : domains[which]) {
            for (auto bits = must_choose_outside ? r.outside : r.poses;
                 bits; bits &= bits - 1) {
                const int y = std::countr_zero(bits);
                const Pose p{r.shape, r.x, r.origin + y};
                const bool need = need_outside && !(r.outside & (uint64_t{1} << y));
                const bool order = symmetric_triangles && which == triangle_f
                                   && (rest & (1 << triangle_g));
                if (filter(domains, levels[level + 1], rest, p, remaining, order)
                    && search(level + 1, rest, need))
                    return true;
            }
        }
        return false;
    }

    void project(int level, unsigned remaining, uint64_t candidates, uint64_t& supported) {
        candidates &= ~supported;
        if (!candidates)
            return;
        if (!remaining) {
            supported |= candidates;
            return;
        }
        const auto& domains = levels[level];
        int best = INT32_MAX, which = -1;
        for (unsigned q = remaining; q; q &= q - 1) {
            const int k = std::countr_zero(q);
            if (symmetric_triangles && k == triangle_g && (remaining & triangles) == triangles)
                continue;
            int count = 0;
            for (const Row& r : domains[k])
                count += std::popcount(r.poses);
            if (!count)
                return;
            if (count < best) {
                best = count;
                which = k;
            }
        }
        const unsigned rest = remaining ^ (1u << which);
        const bool order = symmetric_triangles && which == triangle_f
                           && (rest & (1 << triangle_g));
        if (!rest) {
            for (const Row& r : domains[which]) {
                const int low = std::countr_zero(r.poses);
                const int high = std::bit_width(r.poses) - 1;
                supported |= candidates & ~interval(r.target_lo + high, r.target_hi + low);
                if (!(candidates & ~supported))
                    return;
            }
            return;
        }
        if (!(rest & (rest - 1))) {
            const auto& other = domain(domains, std::countr_zero(rest), remaining);
            for (const Row& r : domains[which]) {
                for (auto bits = r.poses; bits; bits &= bits - 1) {
                    const int y = std::countr_zero(bits);
                    const Pose p{r.shape, r.x, r.origin + y};
                    const auto usable = candidates & ~supported
                                        & ~interval(r.target_lo + y, r.target_hi + y);
                    if (!usable)
                        continue;
                    for (const Row& s : other) {
                        const auto heights = s.poses & ~conflicts(p, s);
                        if (!heights)
                            continue;
                        const int low = std::countr_zero(heights);
                        const int high = std::bit_width(heights) - 1;
                        supported |= usable & ~interval(s.target_lo + high, s.target_hi + low);
                        if (!(usable & ~supported))
                            break;
                    }
                    if (!(candidates & ~supported))
                        return;
                }
            }
            return;
        }
        for (const Row& r : domains[which]) {
            for (auto bits = r.poses; bits; bits &= bits - 1) {
                const int y = std::countr_zero(bits);
                const Pose p{r.shape, r.x, r.origin + y};
                const auto compatible = candidates & ~supported
                                         & ~interval(r.target_lo + y, r.target_hi + y);
                if (!compatible)
                    continue;
                if (filter(domains, levels[level + 1], rest, p, remaining, order))
                    project(level + 1, rest, compatible, supported);
                if (!(candidates & ~supported))
                    return;
            }
        }
    }

    void read_rows(const int64_t* rows, const int64_t* offsets, const int64_t* allowed,
                   const int64_t* allowed_offsets, unsigned remaining) {
        for (unsigned q = remaining; q; q &= q - 1) {
            const int k = std::countr_zero(q);
            auto& domain = levels[0][k];
            domain.reserve(offsets[k+1] - offsets[k]);
            int64_t a = allowed ? allowed_offsets[k] : 0;
            const int64_t end = allowed ? allowed_offsets[k+1] : 0;
            for (int64_t j = offsets[k]; j < offsets[k+1]; ++j) {
                const auto* r = rows + 4*j;
                uint64_t retained = 0;
                if (require_outside && (outside_pieces & (1 << k))) {
                    const auto key = std::array{r[0], r[1], r[3]};
                    while (a < end) {
                        const auto* s = allowed + 4*a;
                        const auto other = std::array{s[0], s[1], s[3]};
                        if (other >= key) {
                            if (other == key)
                                retained = s[2];
                            break;
                        }
                        ++a;
                    }
                } else {
                    retained = r[2];
                }
                domain.push_back({int(r[0]), int(r[1]), int(r[3]), 0, 0, uint64_t(r[2]),
                                  uint64_t(r[2]) & ~retained});
            }
        }
    }

public:
    Replay(const int16_t* bands, int polygons, int side, bool require_outside)
        : bands(bands), polygons(polygons), side(side), width(2*side + 1),
          require_outside(require_outside) {}

    void check(const int64_t* rows, const int64_t* offsets, const int64_t* tasks,
               int64_t n, unsigned fixed, const int64_t* allowed,
               const int64_t* allowed_offsets, uint8_t* out, bool project_rows) {
        // Each task pins one piece. Other fixed pieces (if any) have
        // already been filtered out of the input domains.
        read_rows(rows, offsets, allowed, allowed_offsets, all ^ fixed);
        symmetric_triangles = levels[0][triangle_f] == levels[0][triangle_g];
        for (int64_t i = 0; i < n;) {
            const auto* t = tasks + 4*i;
            const unsigned remaining = all ^ (fixed | (1u << t[0]));
            const Pose pose{int(t[1]), int(t[2]), int(t[3])};
            int64_t end = i + 1;
            // D/C after a fixed (A,E), or disk positions in an A/E check.
            // Stage 0 and single-piece exclusions of A keep the pin-first search.
            if (project_rows && !require_outside && (fixed != 0 || t[0] == 1)) {
                while (end < n && tasks[4*end] == t[0] && tasks[4*end+1] == pose.shape
                       && tasks[4*end+2] == pose.x && tasks[4*end+3] >= pose.y
                       && tasks[4*end+3] - pose.y < 60)
                    ++end;
            }
            if (end == i + 1) {
                out[i] = filter(levels[0], levels[1], remaining, pose, all ^ fixed)
                         && search(1, remaining, require_outside);
            } else {
                uint64_t candidates = 0;
                for (int64_t j = i; j < end; ++j)
                    candidates |= uint64_t{1} << (tasks[4*j+3] - pose.y);
                uint64_t supported = 0;
                const int span = std::bit_width(candidates) - 1;
                if (filter(levels[0], levels[1], remaining, pose, all ^ fixed, false, span)) {
                    for (unsigned q = remaining; q; q &= q - 1) {
                        const int k = std::countr_zero(q);
                        if (symmetric_triangles && k == triangle_g && (remaining & triangles) == triangles)
                            continue;
                        for (Row& r : levels[1][k]) {
                            const auto* band = band_at(r.shape, pose.shape, pose.x - r.x);
                            r.target_lo = band[0] + r.origin - pose.y;
                            r.target_hi = band[1] + r.origin - pose.y;
                        }
                    }
                    project(1, remaining, candidates, supported);
                }
                for (int64_t j = i; j < end; ++j)
                    out[j] = (supported >> (tasks[4*j+3] - pose.y)) & 1;
            }
            i = end;
        }
    }
};
}

EXPORT int grid_replay(const int16_t* bands, int polygons, int side,
                       const int64_t* rows, const int64_t* offsets,
                       const int64_t* tasks, int64_t count, unsigned fixed,
                       const int64_t* allowed, const int64_t* allowed_offsets,
                       uint8_t* out, int project_rows) noexcept {
    try {
        Replay(bands, polygons, side, allowed != nullptr)
            .check(rows, offsets, tasks, count, fixed, allowed, allowed_offsets, out, project_rows != 0);
        return 0;
    } catch (...) {
        return 1;
    }
}
