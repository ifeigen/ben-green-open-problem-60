// Track 3: Solymosi's Hilbert Cube Route for Ben Green's Open Problem 60
// Exhaustive and targeted C++20 + OpenMP search for reduced 2D, 3D, and 4D
// Hilbert cubes of squares H(b0; b1, ..., bd) = {b0 + sum_{i in I} b_i}.
//
// Build:
//   g++ -Wall -Wextra -Werror -O3 -std=c++20 -fopenmp src/hilbert_cube_search.cpp -o bin/hilbert_cube_search

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <mutex>
#include <numeric>
#include <omp.h>
#include <sstream>
#include <string>
#include <sys/resource.h>
#include <tuple>
#include <utility>
#include <vector>

using u128 = unsigned __int128;

namespace {

inline uint64_t isqrt_floor_u64(uint64_t x) {
    if (x == 0) return 0;
    uint64_t r = static_cast<uint64_t>(std::sqrt(static_cast<long double>(x)));
    while ((r + 1) <= 4294967295ULL && (r + 1) * (r + 1) <= x) ++r;
    while (r * r > x) --r;
    return r;
}

inline uint64_t isqrt_ceil_u64(uint64_t x) {
    uint64_t r = isqrt_floor_u64(x);
    return (r * r < x) ? (r + 1) : r;
}

inline bool is_square_u64(uint64_t x, uint64_t &root_out) {
    uint64_t r = isqrt_floor_u64(x);
    if (r * r == x) {
        root_out = r;
        return true;
    }
    return false;
}

inline uint64_t isqrt_floor_u128(u128 x) {
    if (x == 0) return 0;
    long double approx = std::sqrt(static_cast<long double>(x));
    u128 r = static_cast<u128>(approx);
    // Newton refinement to exact floor(sqrt(x))
    while (r * r > x) {
        u128 next = (r + x / r) >> 1;
        if (next >= r) {
            --r;
        } else {
            r = next;
        }
    }
    while ((r + 1) * (r + 1) <= x) {
        ++r;
    }
    return static_cast<uint64_t>(r);
}

inline bool is_square_u128(u128 x, uint64_t &root_out) {
    uint64_t r = isqrt_floor_u128(x);
    if (static_cast<u128>(r) * static_cast<u128>(r) == x) {
        root_out = r;
        return true;
    }
    return false;
}

std::string u128_to_string(u128 x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) {
        s.push_back(static_cast<char>('0' + static_cast<int>(x % 10)));
        x /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

double get_peak_rss_mb() {
    struct rusage ru {};
    if (getrusage(RUSAGE_SELF, &ru) == 0) {
        // On Linux, ru_maxrss is in kilobytes
        return static_cast<double>(ru.ru_maxrss) / 1024.0;
    }
    return 0.0;
}

struct Cube3D {
    u128 b0 = 0;
    u128 b1 = 0;
    u128 b2 = 0;
    u128 b3 = 0;
    std::array<uint64_t, 8> roots{};
    uint64_t max_root = 0;
    bool strictly_positive = false;
    bool primitive = false;
};

struct Cube4D {
    u128 b0 = 0;
    u128 b1 = 0;
    u128 b2 = 0;
    u128 b3 = 0;
    u128 b4 = 0;
    std::array<uint64_t, 16> roots{};
    uint64_t max_root = 0;
    bool strictly_positive = false;
    bool primitive = false;
};

bool verify_cube3d(u128 b0, u128 b1, u128 b2, u128 b3, Cube3D &out) {
    if (!(b1 > 0 && b1 < b2 && b2 < b3)) return false;
    std::array<u128, 8> vals{};
    const std::array<u128, 3> steps = {b1, b2, b3};
    for (int mask = 0; mask < 8; ++mask) {
        u128 v = b0;
        for (int bit = 0; bit < 3; ++bit) {
            if (mask & (1 << bit)) v += steps[bit];
        }
        vals[mask] = v;
        uint64_t r = 0;
        if (!is_square_u128(v, r)) return false;
        out.roots[mask] = r;
    }
    std::sort(vals.begin(), vals.end());
    for (int i = 1; i < 8; ++i) {
        if (vals[i] == vals[i - 1]) return false;
    }
    std::sort(out.roots.begin(), out.roots.end());
    out.b0 = b0;
    out.b1 = b1;
    out.b2 = b2;
    out.b3 = b3;
    out.max_root = out.roots[7];
    out.strictly_positive = (b0 > 0);
    uint64_t g = 0;
    for (uint64_t r : out.roots) g = std::gcd(g, r);
    out.primitive = (g == 1);
    return true;
}

bool verify_cube4d(u128 b0, u128 b1, u128 b2, u128 b3, u128 b4, Cube4D &out) {
    if (!(b1 > 0 && b1 < b2 && b2 < b3 && b3 < b4)) return false;
    std::array<u128, 16> vals{};
    const std::array<u128, 4> steps = {b1, b2, b3, b4};
    for (int mask = 0; mask < 16; ++mask) {
        u128 v = b0;
        for (int bit = 0; bit < 4; ++bit) {
            if (mask & (1 << bit)) v += steps[bit];
        }
        vals[mask] = v;
        uint64_t r = 0;
        if (!is_square_u128(v, r)) return false;
        out.roots[mask] = r;
    }
    std::sort(vals.begin(), vals.end());
    for (int i = 1; i < 16; ++i) {
        if (vals[i] == vals[i - 1]) return false;
    }
    std::sort(out.roots.begin(), out.roots.end());
    out.b0 = b0;
    out.b1 = b1;
    out.b2 = b2;
    out.b3 = b3;
    out.b4 = b4;
    out.max_root = out.roots[15];
    out.strictly_positive = (b0 > 0);
    uint64_t g = 0;
    for (uint64_t r : out.roots) g = std::gcd(g, r);
    out.primitive = (g == 1);
    return true;
}

// Fast distinctness check for 16 subset sums of (b1, b2, b3, b4) with 0 < b1 < b2 < b3 < b4
template <typename T>
inline bool steps_4d_distinct(T b1, T b2, T b3, T b4) {
    std::array<T, 16> s = {
        T(0), b1, b2, b1 + b2,
        b3, b1 + b3, b2 + b3, b1 + b2 + b3,
        b4, b1 + b4, b2 + b4, b1 + b2 + b4,
        b3 + b4, b1 + b3 + b4, b2 + b3 + b4, b1 + b2 + b3 + b4
    };
    std::sort(s.begin(), s.end());
    for (int i = 1; i < 16; ++i) {
        if (s[i] == s[i - 1]) return false;
    }
    return true;
}

// Generic 4D-in-S(b1) detector: given strictly increasing S = {x_0 < ... < x_{m-1}}
// (all x in S satisfy x and x + b1 are valid vertices) and optional max_b2/max_b3 bounds,
// finds every reduced 4D cube H(b0; b1, b2, b3, b4) with b1 < b2 < b3 < b4 whose 8 lower
// vertices lie in S.
template <typename T>
struct DiffEntry {
    T diff;
    uint32_t i;
};

template <typename T>
void detect_4d_in_S(
    T b1,
    const std::vector<T> &xs,
    T max_b2,
    T max_vertex,
    std::vector<DiffEntry<T>> &diffs,
    std::vector<DiffEntry<T>> &sub_diffs,
    std::vector<T> &t_vals,
    std::vector<std::array<T, 5>> &out_candidates
) {
    const size_t m = xs.size();
    if (m < 8) return;
    diffs.clear();
    size_t j_lo = 1;
    for (size_t i = 0; i + 1 < m; ++i) {
        if (j_lo <= i) j_lo = i + 1;
        while (j_lo < m && xs[j_lo] - xs[i] <= b1) ++j_lo;
        for (size_t j = j_lo; j < m; ++j) {
            T d = xs[j] - xs[i];
            if (d > max_b2) break;
            diffs.push_back({d, static_cast<uint32_t>(i)});
        }
    }
    if (diffs.size() < 4) return;
    std::sort(diffs.begin(), diffs.end(), [](const DiffEntry<T> &a, const DiffEntry<T> &b) {
        if (a.diff != b.diff) return a.diff < b.diff;
        return a.i < b.i;
    });

    size_t p = 0;
    while (p < diffs.size()) {
        size_t q = p + 1;
        while (q < diffs.size() && diffs[q].diff == diffs[p].diff) ++q;
        const size_t g = q - p;
        if (g >= 4) {
            const T b2 = diffs[p].diff;
            // T(b1, b2) = {xs[i] : (b2, i) in group}
            t_vals.clear();
            for (size_t k = p; k < q; ++k) {
                t_vals.push_back(xs[diffs[k].i]);
            }
            const T max_b3 = (max_vertex > b1 + b2 + 1) ? ((max_vertex - b1 - b2 - 1) / 2) : T(0);
            sub_diffs.clear();
            for (size_t a = 0; a + 1 < g; ++a) {
                for (size_t b = a + 1; b < g; ++b) {
                    T b3 = t_vals[b] - t_vals[a];
                    if (b3 <= b2) continue;
                    if (max_vertex > 0 && b3 > max_b3) break;
                    if (b3 == b1 + b2) continue;
                    sub_diffs.push_back({b3, static_cast<uint32_t>(a)});
                }
            }
            if (sub_diffs.size() >= 2) {
                std::sort(sub_diffs.begin(), sub_diffs.end(), [](const DiffEntry<T> &a, const DiffEntry<T> &b) {
                    if (a.diff != b.diff) return a.diff < b.diff;
                    return a.i < b.i;
                });
                size_t sp = 0;
                while (sp < sub_diffs.size()) {
                    size_t sq = sp + 1;
                    while (sq < sub_diffs.size() && sub_diffs[sq].diff == sub_diffs[sp].diff) ++sq;
                    if (sq - sp >= 2) {
                        const T b3 = sub_diffs[sp].diff;
                        for (size_t a = sp; a + 1 < sq; ++a) {
                            const T b0 = t_vals[sub_diffs[a].i];
                            for (size_t b = a + 1; b < sq; ++b) {
                                const T b4 = t_vals[sub_diffs[b].i] - b0;
                                if (b4 <= b3) continue;
                                if (steps_4d_distinct(b1, b2, b3, b4)) {
                                    out_candidates.push_back({b0, b1, b2, b3, b4});
                                }
                            }
                        }
                    }
                    sp = sq;
                }
            }
        }
        p = q;
    }
}

// Helper: factor a uint64_t n > 0 via trial division (for small-to-medium b1 in unbounded extension checks)
void factor_u64(uint64_t n, std::vector<std::pair<uint64_t, int>> &factors) {
    factors.clear();
    if (n <= 1) return;
    int tz = std::countr_zero(n);
    if (tz > 0) {
        factors.push_back({2, tz});
        n >>= tz;
    }
    for (uint64_t p = 3; p * p <= n; p += 2) {
        if (n % p == 0) {
            int e = 0;
            while (n % p == 0) {
                n /= p;
                ++e;
            }
            factors.push_back({p, e});
        }
    }
    if (n > 1) factors.push_back({n, 1});
}

void gen_divisors_le_sqrt(
    size_t idx,
    uint64_t cur,
    uint64_t limit,
    const std::vector<std::pair<uint64_t, int>> &factors,
    std::vector<uint64_t> &divs
) {
    if (idx == factors.size()) {
        divs.push_back(cur);
        return;
    }
    uint64_t p = factors[idx].first;
    int e = factors[idx].second;
    uint64_t val = cur;
    for (int i = 0; i <= e; ++i) {
        if (val > limit) break;
        gen_divisors_le_sqrt(idx + 1, val, limit, factors, divs);
        if (i < e) {
            if (val > limit / p) break;
            val *= p;
        }
    }
}

// Unbounded 4D extension test for a single 3D cube H(b0; b1, b2, b3):
// Checks EVERY x in S_all(b1) (no upper bound on b4 or max root!) for whether
// H(x; b1, b2, b3) is all squares with x != b0 and disjoint from H(b0; b1, b2, b3).
bool check_unbounded_4d_extension_of_3d(
    uint64_t b0,
    uint64_t b1,
    uint64_t b2,
    uint64_t b3,
    std::vector<std::pair<uint64_t, int>> &factors,
    std::vector<uint64_t> &divs,
    std::vector<Cube4D> &found_4d
) {
    if (b1 % 4 == 2) return false;
    bool even4 = (b1 % 4 == 0);
    uint64_t n = even4 ? (b1 / 4) : b1;
    factor_u64(n, factors);
    uint64_t lim = isqrt_floor_u64(n);
    divs.clear();
    gen_divisors_le_sqrt(0, 1, lim, factors, divs);

    bool any_found = false;
    for (uint64_t d : divs) {
        uint64_t q = n / d;
        uint64_t v = even4 ? (q - d) : ((q - d) / 2);
        u128 x = static_cast<u128>(v) * static_cast<u128>(v);
        if (x == static_cast<u128>(b0)) continue;
        // Check remaining 6 vertices of H(x; b1, b2, b3)
        uint64_t tmp = 0;
        if (!is_square_u128(x + b2, tmp)) continue;
        if (!is_square_u128(x + b3, tmp)) continue;
        if (!is_square_u128(x + b1 + b2, tmp)) continue;
        if (!is_square_u128(x + b1 + b3, tmp)) continue;
        if (!is_square_u128(x + b2 + b3, tmp)) continue;
        if (!is_square_u128(x + b1 + b2 + b3, tmp)) continue;

        u128 base = (x < b0) ? x : static_cast<u128>(b0);
        u128 b4 = (x < b0) ? (static_cast<u128>(b0) - x) : (x - static_cast<u128>(b0));
        std::array<u128, 4> st = {b1, b2, b3, b4};
        std::sort(st.begin(), st.end());
        Cube4D c4;
        if (verify_cube4d(base, st[0], st[1], st[2], st[3], c4)) {
            found_4d.push_back(c4);
            any_found = true;
        }
    }
    return any_found;
}

// ============================================================================
// Phase 1: Exhaustive 2D + 3D + 4D Census up to Max Root R_census
// ============================================================================
struct Phase1Result {
    uint64_t max_root = 0;
    uint64_t count_2d_total = 0;
    uint64_t count_2d_pos = 0;
    uint64_t count_3d_total = 0;
    uint64_t count_3d_pos = 0;
    uint64_t count_3d_prim = 0;
    uint64_t count_3d_zero = 0;
    uint64_t count_4d_total = 0;
    uint64_t count_4d_pos = 0;
    uint64_t unbounded_3d_checked = 0;
    uint64_t unbounded_4d_extensions_found = 0;
    double elapsed_sec = 0.0;
    std::vector<Cube3D> sample_3d;
    std::vector<Cube4D> found_4d;
};

Phase1Result run_phase1_census(uint64_t R, int num_threads, bool check_unbounded_ext, size_t max_samples = 25) {
    auto t0 = std::chrono::steady_clock::now();
    Phase1Result res;
    res.max_root = R;
    if (R < 2) return res;

    const uint64_t R2 = R * R;
    const uint64_t B1_max_2d = (R2 - 1) / 2;
    const uint64_t B1_max_3d = (R2 >= 3) ? ((R2 - 3) / 3) : 0;
    const uint64_t W = 1ULL << 20; // 1,048,576 -> ~6 MiB/thread
    const uint64_t num_chunks = (B1_max_2d + W - 1) / W;

    std::atomic<uint64_t> tot_2d{0}, tot_2d_pos{0};
    std::atomic<uint64_t> tot_3d{0}, tot_3d_pos{0}, tot_3d_prim{0}, tot_3d_zero{0};
    std::atomic<uint64_t> tot_4d{0}, tot_4d_pos{0};
    std::atomic<uint64_t> tot_unb_checked{0}, tot_unb_found{0};

    std::mutex sample_mtx;
    std::vector<Cube3D> smallest_3d; // keep smallest by max_root + periodic samples
    std::vector<Cube3D> periodic_3d;
    std::vector<Cube4D> all_4d;

    omp_set_num_threads(num_threads);

    #pragma omp parallel
    {
        std::vector<uint16_t> cnt(W, 0);
        std::vector<uint32_t> off(W, 0);
        std::vector<uint32_t> verts;
        verts.reserve(W * 2);
        std::vector<uint32_t> active_k;
        active_k.reserve(W / 2);

        std::vector<uint64_t> xs;
        std::vector<uint32_t> rs;
        std::vector<DiffEntry<uint64_t>> diffs;
        struct Cube3Rec {
            uint64_t b2;
            uint64_t b3;
            uint64_t b0;
            uint32_t r0;
        };
        std::vector<Cube3Rec> c3_list;
        std::vector<std::pair<uint64_t, int>> factors;
        std::vector<uint64_t> divs;

        uint64_t loc_2d = 0, loc_2d_pos = 0;
        uint64_t loc_3d = 0, loc_3d_pos = 0, loc_3d_prim = 0, loc_3d_zero = 0;
        uint64_t loc_4d = 0, loc_4d_pos = 0;
        uint64_t loc_unb_checked = 0, loc_unb_found = 0;
        std::vector<Cube3D> loc_small_3d;
        std::vector<Cube3D> loc_periodic_3d;
        std::vector<Cube4D> loc_4d_list;
        uint64_t loc_3d_seen = 0;

        #pragma omp for schedule(dynamic, 1)
        for (uint64_t cid = 0; cid < num_chunks; ++cid) {
            const uint64_t L = 1 + cid * W;
            const uint64_t H = std::min(B1_max_2d + 1, L + W);
            const uint64_t len = H - L;
            std::fill(cnt.begin(), cnt.begin() + static_cast<std::ptrdiff_t>(len), 0);

            // Pass 1: count representations in [L, H)
            {
                uint64_t u_lo = isqrt_ceil_u64(L);
                uint64_t u_hi = std::min(R, isqrt_floor_u64(H - 1));
                for (uint64_t v = 0; v <= R; ++v) {
                    const uint64_t v2 = v * v;
                    const uint64_t lo_t = v2 + L;
                    while (u_lo <= R && u_lo * u_lo < lo_t) ++u_lo;
                    if (u_lo > R) break;
                    const uint64_t hi_t = v2 + H;
                    while (u_hi < R && (u_hi + 1) * (u_hi + 1) < hi_t) ++u_hi;
                    for (uint64_t u = u_lo; u <= u_hi; ++u) {
                        ++cnt[u * u - v2 - L];
                    }
                }
            }

            // Build prefix offsets for k with cnt[k] >= 2
            active_k.clear();
            uint32_t total_verts = 0;
            constexpr uint32_t INVALID = std::numeric_limits<uint32_t>::max();
            for (uint64_t k = 0; k < len; ++k) {
                if (cnt[k] >= 2) {
                    off[k] = total_verts;
                    total_verts += cnt[k];
                    active_k.push_back(static_cast<uint32_t>(k));
                } else {
                    off[k] = INVALID;
                }
            }
            if (active_k.empty()) continue;

            verts.resize(total_verts);

            // Pass 2: scatter v in ascending order
            {
                uint64_t u_lo = isqrt_ceil_u64(L);
                uint64_t u_hi = std::min(R, isqrt_floor_u64(H - 1));
                for (uint64_t v = 0; v <= R; ++v) {
                    const uint64_t v2 = v * v;
                    const uint64_t lo_t = v2 + L;
                    while (u_lo <= R && u_lo * u_lo < lo_t) ++u_lo;
                    if (u_lo > R) break;
                    const uint64_t hi_t = v2 + H;
                    while (u_hi < R && (u_hi + 1) * (u_hi + 1) < hi_t) ++u_hi;
                    for (uint64_t u = u_lo; u <= u_hi; ++u) {
                        const uint64_t d = u * u - v2 - L;
                        const uint32_t pos = off[d];
                        if (pos != INVALID) {
                            verts[pos] = static_cast<uint32_t>(v);
                            off[d] = pos + 1;
                        }
                    }
                }
            }

            // Pass 3: process each active b1
            for (uint32_t k : active_k) {
                const uint64_t b1 = L + k;
                const uint32_t m = cnt[k];
                const uint32_t end_pos = off[k];
                const uint32_t start_pos = end_pos - m;

                xs.resize(m);
                rs.resize(m);
                for (uint32_t idx = 0; idx < m; ++idx) {
                    uint32_t r = verts[start_pos + idx];
                    rs[idx] = r;
                    xs[idx] = static_cast<uint64_t>(r) * static_cast<uint64_t>(r);
                }

                // Exact 2D count via two pointers
                {
                    uint32_t j = 1;
                    for (uint32_t i = 0; i + 1 < m; ++i) {
                        if (j <= i) j = i + 1;
                        while (j < m && xs[j] - xs[i] <= b1) ++j;
                        uint64_t c = m - j;
                        loc_2d += c;
                        if (rs[i] > 0) loc_2d_pos += c;
                    }
                }

                // Exact 3D + 4D search (needs m >= 4 and b1 <= B1_max_3d)
                if (m < 4 || b1 > B1_max_3d) continue;

                const uint64_t max_b2 = (R2 - b1 - 1) / 2;
                diffs.clear();
                uint32_t j_lo = 1;
                for (uint32_t i = 0; i + 1 < m; ++i) {
                    if (j_lo <= i) j_lo = i + 1;
                    while (j_lo < m && xs[j_lo] - xs[i] <= b1) ++j_lo;
                    for (uint32_t j = j_lo; j < m; ++j) {
                        uint64_t b2 = xs[j] - xs[i];
                        if (b2 > max_b2) break;
                        diffs.push_back({b2, i});
                    }
                }
                if (diffs.size() < 2) continue;

                std::sort(diffs.begin(), diffs.end(), [](const DiffEntry<uint64_t> &a, const DiffEntry<uint64_t> &b) {
                    if (a.diff != b.diff) return a.diff < b.diff;
                    return a.i < b.i;
                });

                c3_list.clear();
                size_t p = 0;
                while (p < diffs.size()) {
                    size_t q = p + 1;
                    while (q < diffs.size() && diffs[q].diff == diffs[p].diff) ++q;
                    if (q - p >= 2) {
                        const uint64_t b2 = diffs[p].diff;
                        for (size_t a = p; a + 1 < q; ++a) {
                            const uint32_t ia = diffs[a].i;
                            const uint64_t b0 = xs[ia];
                            for (size_t b = a + 1; b < q; ++b) {
                                const uint32_t ib = diffs[b].i;
                                const uint64_t b3 = xs[ib] - b0;
                                if (b3 <= b2) continue;
                                if (b3 == b1 + b2) continue;
                                // Valid reduced 3D Hilbert cube H(b0; b1, b2, b3)
                                ++loc_3d;
                                ++loc_3d_seen;
                                if (b0 > 0) {
                                    ++loc_3d_pos;
                                } else {
                                    ++loc_3d_zero;
                                }
                                // Compute primitivity via gcd of the 8 roots
                                uint64_t g = rs[ia];
                                g = std::gcd(g, isqrt_floor_u64(b0 + b1));
                                g = std::gcd(g, isqrt_floor_u64(b0 + b2));
                                g = std::gcd(g, isqrt_floor_u64(b0 + b3));
                                if (g > 1) {
                                    g = std::gcd(g, isqrt_floor_u64(b0 + b1 + b2));
                                    g = std::gcd(g, isqrt_floor_u64(b0 + b1 + b3));
                                    g = std::gcd(g, isqrt_floor_u64(b0 + b2 + b3));
                                    g = std::gcd(g, isqrt_floor_u64(b0 + b1 + b2 + b3));
                                }
                                if (g == 1) ++loc_3d_prim;

                                c3_list.push_back({b2, b3, b0, rs[ia]});

                                // Keep small-root samples & periodic samples
                                uint64_t max_r = isqrt_floor_u64(b0 + b1 + b2 + b3);
                                bool keep_small = (loc_small_3d.size() < max_samples) ||
                                                  (max_r < loc_small_3d.back().max_root);
                                bool keep_periodic = (loc_3d_seen <= 3) || ((loc_3d_seen % 2000) == 0 && loc_periodic_3d.size() < max_samples);
                                if (keep_small || keep_periodic) {
                                    Cube3D c3;
                                    if (verify_cube3d(b0, b1, b2, b3, c3)) {
                                        if (keep_small) {
                                            loc_small_3d.push_back(c3);
                                            std::sort(loc_small_3d.begin(), loc_small_3d.end(),
                                                [](const Cube3D &u, const Cube3D &w) {
                                                    if (u.max_root != w.max_root) return u.max_root < w.max_root;
                                                    if (u.b0 != w.b0) return u.b0 < w.b0;
                                                    return u.b1 < w.b1;
                                                });
                                            if (loc_small_3d.size() > max_samples) {
                                                loc_small_3d.resize(max_samples);
                                            }
                                        }
                                        if (keep_periodic && loc_periodic_3d.size() < max_samples) {
                                            loc_periodic_3d.push_back(c3);
                                        }
                                    }
                                }

                                if (check_unbounded_ext) {
                                    ++loc_unb_checked;
                                    if (check_unbounded_4d_extension_of_3d(b0, b1, b2, b3, factors, divs, loc_4d_list)) {
                                        ++loc_unb_found;
                                    }
                                }
                            }
                        }
                    }
                    p = q;
                }

                // Check 4D cubes with smallest step b1 (pairs of 3D cubes sharing (b2, b3))
                if (c3_list.size() >= 2) {
                    std::sort(c3_list.begin(), c3_list.end(), [](const Cube3Rec &a, const Cube3Rec &b) {
                        if (a.b2 != b.b2) return a.b2 < b.b2;
                        if (a.b3 != b.b3) return a.b3 < b.b3;
                        return a.b0 < b.b0;
                    });
                    size_t cp = 0;
                    while (cp < c3_list.size()) {
                        size_t cq = cp + 1;
                        while (cq < c3_list.size() && c3_list[cq].b2 == c3_list[cp].b2 && c3_list[cq].b3 == c3_list[cp].b3) {
                            ++cq;
                        }
                        if (cq - cp >= 2) {
                            for (size_t a = cp; a + 1 < cq; ++a) {
                                for (size_t b = a + 1; b < cq; ++b) {
                                    uint64_t b4 = c3_list[b].b0 - c3_list[a].b0;
                                    if (b4 <= c3_list[a].b3) continue;
                                    Cube4D c4;
                                    if (verify_cube4d(c3_list[a].b0, b1, c3_list[a].b2, c3_list[a].b3, b4, c4)) {
                                        ++loc_4d;
                                        if (c4.strictly_positive) ++loc_4d_pos;
                                        loc_4d_list.push_back(c4);
                                    }
                                }
                            }
                        }
                        cp = cq;
                    }
                }
            }
        }

        tot_2d += loc_2d;
        tot_2d_pos += loc_2d_pos;
        tot_3d += loc_3d;
        tot_3d_pos += loc_3d_pos;
        tot_3d_prim += loc_3d_prim;
        tot_3d_zero += loc_3d_zero;
        tot_4d += loc_4d;
        tot_4d_pos += loc_4d_pos;
        tot_unb_checked += loc_unb_checked;
        tot_unb_found += loc_unb_found;

        std::lock_guard<std::mutex> lk(sample_mtx);
        smallest_3d.insert(smallest_3d.end(), loc_small_3d.begin(), loc_small_3d.end());
        periodic_3d.insert(periodic_3d.end(), loc_periodic_3d.begin(), loc_periodic_3d.end());
        all_4d.insert(all_4d.end(), loc_4d_list.begin(), loc_4d_list.end());
    }

    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_sec = std::chrono::duration<double>(t1 - t0).count();
    res.count_2d_total = tot_2d.load();
    res.count_2d_pos = tot_2d_pos.load();
    res.count_3d_total = tot_3d.load();
    res.count_3d_pos = tot_3d_pos.load();
    res.count_3d_prim = tot_3d_prim.load();
    res.count_3d_zero = tot_3d_zero.load();
    res.count_4d_total = tot_4d.load();
    res.count_4d_pos = tot_4d_pos.load();
    res.unbounded_3d_checked = tot_unb_checked.load();
    res.unbounded_4d_extensions_found = tot_unb_found.load();
    res.found_4d = std::move(all_4d);

    std::sort(smallest_3d.begin(), smallest_3d.end(), [](const Cube3D &a, const Cube3D &b) {
        if (a.max_root != b.max_root) return a.max_root < b.max_root;
        if (a.b0 != b.b0) return a.b0 < b.b0;
        if (a.b1 != b.b1) return a.b1 < b.b1;
        if (a.b2 != b.b2) return a.b2 < b.b2;
        return a.b3 < b.b3;
    });
    // Deduplicate and take top smallest + a few larger-root primitive samples
    auto add_unique = [&](const Cube3D &c) {
        for (const auto &ex : res.sample_3d) {
            if (ex.b0 == c.b0 && ex.b1 == c.b1 && ex.b2 == c.b2 && ex.b3 == c.b3) return;
        }
        res.sample_3d.push_back(c);
    };
    for (const auto &c : smallest_3d) {
        if (res.sample_3d.size() >= std::min<size_t>(max_samples, 15)) break;
        add_unique(c);
    }
    std::sort(periodic_3d.begin(), periodic_3d.end(), [](const Cube3D &a, const Cube3D &b) {
        return a.max_root > b.max_root;
    });
    for (const auto &c : periodic_3d) {
        if (res.sample_3d.size() >= max_samples) break;
        if (c.primitive) add_unique(c);
    }
    return res;
}

// ============================================================================
// Phase 2: Deep Exhaustive 4D-Only Search up to Large Max Root R_4D
// ============================================================================
struct Phase2Result {
    uint64_t max_root = 0;
    uint64_t b1_scanned = 0;
    uint64_t b1_with_ge8_reps = 0;
    uint64_t count_4d_total = 0;
    double elapsed_sec = 0.0;
    std::vector<Cube4D> found_4d;
};

Phase2Result run_phase2_deep_4d(uint64_t R, int num_threads) {
    auto t0 = std::chrono::steady_clock::now();
    Phase2Result res;
    res.max_root = R;
    if (R < 4) return res;

    const uint64_t R2 = R * R;
    const uint64_t B1_max = (R2 - 6) / 4;
    const uint64_t W = 1ULL << 20;
    const uint64_t num_chunks = (B1_max + W - 1) / W;

    std::atomic<uint64_t> tot_active{0};
    std::atomic<uint64_t> tot_4d{0};
    std::mutex mtx;
    std::vector<Cube4D> all_4d;

    omp_set_num_threads(num_threads);

    #pragma omp parallel
    {
        std::vector<uint16_t> cnt(W, 0);
        std::vector<uint32_t> off(W, 0);
        std::vector<uint32_t> verts;
        verts.reserve(W);
        std::vector<uint32_t> active_k;
        active_k.reserve(W / 16);

        std::vector<uint64_t> xs;
        std::vector<DiffEntry<uint64_t>> diffs;
        std::vector<DiffEntry<uint64_t>> sub_diffs;
        std::vector<uint64_t> t_vals;
        std::vector<std::array<uint64_t, 5>> cands;

        uint64_t loc_active = 0;
        uint64_t loc_4d = 0;
        std::vector<Cube4D> loc_4d_list;

        #pragma omp for schedule(dynamic, 1)
        for (uint64_t cid = 0; cid < num_chunks; ++cid) {
            const uint64_t L = 1 + cid * W;
            const uint64_t H = std::min(B1_max + 1, L + W);
            const uint64_t len = H - L;
            std::fill(cnt.begin(), cnt.begin() + static_cast<std::ptrdiff_t>(len), 0);

            // Pass 1: count
            {
                uint64_t u_lo = isqrt_ceil_u64(L);
                uint64_t u_hi = std::min(R, isqrt_floor_u64(H - 1));
                for (uint64_t v = 0; v <= R; ++v) {
                    const uint64_t v2 = v * v;
                    const uint64_t lo_t = v2 + L;
                    while (u_lo <= R && u_lo * u_lo < lo_t) ++u_lo;
                    if (u_lo > R) break;
                    const uint64_t hi_t = v2 + H;
                    while (u_hi < R && (u_hi + 1) * (u_hi + 1) < hi_t) ++u_hi;
                    for (uint64_t u = u_lo; u <= u_hi; ++u) {
                        ++cnt[u * u - v2 - L];
                    }
                }
            }

            // Filter: ONLY keep cnt[k] >= 8 (necessary for ANY 4D cube step)
            active_k.clear();
            uint32_t total_verts = 0;
            constexpr uint32_t INVALID = std::numeric_limits<uint32_t>::max();
            for (uint64_t k = 0; k < len; ++k) {
                if (cnt[k] >= 8) {
                    off[k] = total_verts;
                    total_verts += cnt[k];
                    active_k.push_back(static_cast<uint32_t>(k));
                } else {
                    off[k] = INVALID;
                }
            }
            if (active_k.empty()) continue;
            loc_active += active_k.size();

            verts.resize(total_verts);

            // Pass 2: scatter only active b1's
            {
                uint64_t u_lo = isqrt_ceil_u64(L);
                uint64_t u_hi = std::min(R, isqrt_floor_u64(H - 1));
                for (uint64_t v = 0; v <= R; ++v) {
                    const uint64_t v2 = v * v;
                    const uint64_t lo_t = v2 + L;
                    while (u_lo <= R && u_lo * u_lo < lo_t) ++u_lo;
                    if (u_lo > R) break;
                    const uint64_t hi_t = v2 + H;
                    while (u_hi < R && (u_hi + 1) * (u_hi + 1) < hi_t) ++u_hi;
                    for (uint64_t u = u_lo; u <= u_hi; ++u) {
                        const uint64_t d = u * u - v2 - L;
                        const uint32_t pos = off[d];
                        if (pos != INVALID) {
                            verts[pos] = static_cast<uint32_t>(v);
                            off[d] = pos + 1;
                        }
                    }
                }
            }

            // Pass 3: 4D detection in S(b1)
            for (uint32_t k : active_k) {
                const uint64_t b1 = L + k;
                const uint32_t m = cnt[k];
                const uint32_t end_pos = off[k];
                const uint32_t start_pos = end_pos - m;
                xs.resize(m);
                for (uint32_t idx = 0; idx < m; ++idx) {
                    uint64_t r = verts[start_pos + idx];
                    xs[idx] = r * r;
                }
                const uint64_t max_b2 = (R2 - b1 - 3) / 3;
                cands.clear();
                detect_4d_in_S<uint64_t>(b1, xs, max_b2, R2, diffs, sub_diffs, t_vals, cands);
                for (const auto &arr : cands) {
                    Cube4D c4;
                    if (verify_cube4d(arr[0], arr[1], arr[2], arr[3], arr[4], c4)) {
                        ++loc_4d;
                        loc_4d_list.push_back(c4);
                    }
                }
            }
        }

        tot_active += loc_active;
        tot_4d += loc_4d;
        if (!loc_4d_list.empty()) {
            std::lock_guard<std::mutex> lk(mtx);
            all_4d.insert(all_4d.end(), loc_4d_list.begin(), loc_4d_list.end());
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_sec = std::chrono::duration<double>(t1 - t0).count();
    res.b1_scanned = B1_max;
    res.b1_with_ge8_reps = tot_active.load();
    res.count_4d_total = tot_4d.load();
    res.found_4d = std::move(all_4d);
    return res;
}

// ============================================================================
// Phase 3: Unbounded Smallest-Step 4D Search (ALL b1 <= B_unb, NO root cap!)
// ============================================================================
struct Phase3Result {
    uint64_t max_b1 = 0;
    uint64_t max_possible_root = 0;
    uint64_t b1_with_ge8_reps = 0;
    uint64_t count_4d_total = 0;
    double elapsed_sec = 0.0;
    std::vector<Cube4D> found_4d;
};

Phase3Result run_phase3_unbounded_b1(uint64_t B_unb, int num_threads) {
    auto t0 = std::chrono::steady_clock::now();
    Phase3Result res;
    res.max_b1 = B_unb;
    res.max_possible_root = (B_unb + 1) / 2;
    if (B_unb < 16) return res;

    // Build compact odd-only SPF table: odd_spf[i] stores smallest odd prime factor of (2*i+1)
    // (0 means prime). Works up to B_unb <= 4e9 (sqrt <= 63245 < 65535).
    const size_t odd_sz = static_cast<size_t>((B_unb / 2) + 2);
    std::vector<uint16_t> odd_spf(odd_sz, 0);
    const uint64_t sq_lim = isqrt_floor_u64(B_unb);
    for (uint64_t p = 3; p <= sq_lim; p += 2) {
        if (odd_spf[p >> 1] == 0) {
            for (uint64_t m = p * p; m <= B_unb; m += 2 * p) {
                if (odd_spf[m >> 1] == 0) {
                    odd_spf[m >> 1] = static_cast<uint16_t>(p);
                }
            }
        }
    }

    auto fast_factor = [&](uint64_t n, std::vector<std::pair<uint64_t, int>> &f) -> uint32_t {
        f.clear();
        uint32_t tau = 1;
        int tz = std::countr_zero(n);
        if (tz > 0) {
            f.push_back({2, tz});
            tau *= static_cast<uint32_t>(tz + 1);
            n >>= tz;
        }
        while (n > 1) {
            uint16_t p = odd_spf[n >> 1];
            if (p == 0) {
                f.push_back({n, 1});
                tau *= 2;
                break;
            }
            int e = 0;
            while (n % p == 0) {
                n /= p;
                ++e;
            }
            f.push_back({p, e});
            tau *= static_cast<uint32_t>(e + 1);
        }
        return tau;
    };

    std::atomic<uint64_t> tot_ge8{0};
    std::atomic<uint64_t> tot_4d{0};
    std::mutex mtx;
    std::vector<Cube4D> all_4d;

    omp_set_num_threads(num_threads);

    #pragma omp parallel
    {
        std::vector<std::pair<uint64_t, int>> factors;
        factors.reserve(16);
        std::vector<uint64_t> divs;
        divs.reserve(1024);
        std::vector<uint64_t> xs;
        xs.reserve(1024);
        std::vector<DiffEntry<uint64_t>> diffs;
        std::vector<DiffEntry<uint64_t>> sub_diffs;
        std::vector<uint64_t> t_vals;
        std::vector<std::array<uint64_t, 5>> cands;

        uint64_t loc_ge8 = 0;
        uint64_t loc_4d = 0;
        std::vector<Cube4D> loc_4d_list;

        #pragma omp for schedule(dynamic, 4096)
        for (uint64_t b1 = 1; b1 <= B_unb; ++b1) {
            if ((b1 & 3ULL) == 2ULL) continue;
            const bool even4 = ((b1 & 3ULL) == 0ULL);
            const uint64_t n = even4 ? (b1 >> 2) : b1;
            const uint32_t tau = fast_factor(n, factors);
            const uint32_t m = (tau + 1) / 2;
            if (m < 8) continue;
            ++loc_ge8;

            const uint64_t lim = isqrt_floor_u64(n);
            divs.clear();
            gen_divisors_le_sqrt(0, 1, lim, factors, divs);
            xs.clear();
            for (uint64_t d : divs) {
                uint64_t q = n / d;
                uint64_t v = even4 ? (q - d) : ((q - d) >> 1);
                xs.push_back(v * v);
            }
            std::sort(xs.begin(), xs.end());
            const uint64_t max_b2 = xs.back(); // unbounded (no R cap)
            cands.clear();
            detect_4d_in_S<uint64_t>(b1, xs, max_b2, 0ULL, diffs, sub_diffs, t_vals, cands);
            for (const auto &arr : cands) {
                Cube4D c4;
                if (verify_cube4d(arr[0], arr[1], arr[2], arr[3], arr[4], c4)) {
                    ++loc_4d;
                    loc_4d_list.push_back(c4);
                }
            }
        }

        tot_ge8 += loc_ge8;
        tot_4d += loc_4d;
        if (!loc_4d_list.empty()) {
            std::lock_guard<std::mutex> lk(mtx);
            all_4d.insert(all_4d.end(), loc_4d_list.begin(), loc_4d_list.end());
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_sec = std::chrono::duration<double>(t1 - t0).count();
    res.b1_with_ge8_reps = tot_ge8.load();
    res.count_4d_total = tot_4d.load();
    res.found_4d = std::move(all_4d);
    return res;
}

// ============================================================================
// Phase 4: Targeted Smooth & Congruent-Number Large-Root 3D -> 4D Search
// ============================================================================
struct Phase4Result {
    uint64_t targeted_b1_scanned = 0;
    uint64_t max_b1_tested = 0;
    uint64_t max_root_reached = 0;
    uint64_t count_3d_found = 0;
    uint64_t count_3d_primitive = 0;
    uint64_t count_4d_found = 0;
    double elapsed_sec = 0.0;
    std::vector<Cube3D> sample_large_3d;
    std::vector<Cube4D> found_4d;
};

Phase4Result run_phase4_targeted_smooth(int num_threads, uint64_t max_M, size_t max_targets) {
    auto t0 = std::chrono::steady_clock::now();
    Phase4Result res;

    // Generate smooth M divisible by 6 (so b1 = 4*M is divisible by 24, matching congruent-number / mod-24 resonance)
    // with very high divisor count tau(M), plus explicit congruent-number steps d = m*n*(m^2 - n^2)*s^2.
    struct TargetM {
        uint64_t M;
        uint32_t tau;
        std::vector<std::pair<uint64_t, int>> factors;
    };
    const std::array<uint64_t, 9> primes = {2, 3, 5, 7, 11, 13, 17, 19, 23};
    std::vector<TargetM> candidates;
    std::vector<std::pair<uint64_t, int>> cur_f;

    auto dfs = [&](auto &&self, size_t idx, uint64_t cur, uint32_t tau, int prev_e) -> void {
        if (idx == primes.size()) {
            // Require 6 | M (so 24 | 4M) and tau >= 192
            if (cur % 6 == 0 && tau >= 192) {
                candidates.push_back({cur, tau, cur_f});
            }
            return;
        }
        uint64_t p = primes[idx];
        int max_e = (idx == 0) ? 14 : (idx == 1 ? 8 : (idx == 2 ? 5 : std::min(prev_e, 3)));
        // Allow slightly non-monotone exponents for small primes to hit more congruent-number structures
        if (idx <= 3) max_e = std::max(max_e, 4);
        uint64_t val = cur;
        for (int e = 0; e <= max_e; ++e) {
            if (e > 0) cur_f.push_back({p, e});
            self(self, idx + 1, val, tau * static_cast<uint32_t>(e + 1), (e > 0) ? e : prev_e);
            if (e > 0) cur_f.pop_back();
            if (val > max_M / p) break;
            val *= p;
        }
    };
    dfs(dfs, 0, 1, 1, 14);

    // Also add highly composite congruent-number multiples M = 6 * m * n * (m^2 - n^2) * s^2
    std::vector<std::pair<uint64_t, int>> tmp_f;
    for (uint64_t m = 2; m <= 12; ++m) {
        for (uint64_t n = 1; n < m; ++n) {
            if (std::gcd(m, n) != 1 || ((m + n) % 2 == 0)) continue;
            uint64_t base = m * n * (m * m - n * n); // congruent number
            for (uint64_t mult : {1ULL, 2ULL, 4ULL, 6ULL, 12ULL, 24ULL, 36ULL, 60ULL, 120ULL, 360ULL, 840ULL}) {
                uint64_t M = base * mult;
                if (M > max_M || M == 0) continue;
                factor_u64(M, tmp_f);
                uint32_t tau = 1;
                for (const auto &pf : tmp_f) tau *= static_cast<uint32_t>(pf.second + 1);
                if (tau >= 96) {
                    candidates.push_back({M, tau, tmp_f});
                }
            }
        }
    }

    // Deduplicate by M and sort by highest tau(M) first (cap at tau <= 2000 so per-b1 memory/time stays tiny)
    std::sort(candidates.begin(), candidates.end(), [](const TargetM &a, const TargetM &b) {
        return a.M < b.M;
    });
    candidates.erase(std::unique(candidates.begin(), candidates.end(),
        [](const TargetM &a, const TargetM &b) { return a.M == b.M; }), candidates.end());
    candidates.erase(std::remove_if(candidates.begin(), candidates.end(),
        [](const TargetM &a) { return a.tau > 2000; }), candidates.end());
    std::sort(candidates.begin(), candidates.end(), [](const TargetM &a, const TargetM &b) {
        if (a.tau != b.tau) return a.tau > b.tau;
        return a.M < b.M;
    });
    if (candidates.size() > max_targets) candidates.resize(max_targets);

    std::atomic<uint64_t> tot_3d{0}, tot_3d_prim{0}, tot_4d{0};
    std::atomic<uint64_t> max_b1_seen{0}, max_r_seen{0};
    std::mutex mtx;
    std::vector<Cube3D> large_samples;
    std::vector<Cube3D> large_prim_samples;
    std::vector<Cube4D> all_4d;

    omp_set_num_threads(num_threads);

    #pragma omp parallel
    {
        std::vector<uint64_t> divs;
        std::vector<u128> xs;
        std::vector<DiffEntry<u128>> diffs;
        std::vector<DiffEntry<u128>> sub_diffs;
        std::vector<u128> t_vals;
        std::vector<std::array<u128, 5>> cands;

        uint64_t loc_3d = 0, loc_3d_prim = 0, loc_4d = 0;
        uint64_t loc_max_b1 = 0, loc_max_r = 0;
        std::vector<Cube3D> loc_samples;
        std::vector<Cube3D> loc_prim_samples;
        std::vector<Cube4D> loc_4d_list;

        #pragma omp for schedule(dynamic, 1)
        for (size_t idx = 0; idx < candidates.size(); ++idx) {
            const auto &cand = candidates[idx];
            const uint64_t M = cand.M;
            const u128 b1 = static_cast<u128>(M) * 4;
            if (4 * M > loc_max_b1) loc_max_b1 = 4 * M;

            const uint64_t lim = isqrt_floor_u64(M);
            divs.clear();
            gen_divisors_le_sqrt(0, 1, lim, cand.factors, divs);
            xs.clear();
            xs.reserve(divs.size());
            for (uint64_t d : divs) {
                uint64_t q = M / d;
                uint64_t v = q - d;
                uint64_t u = q + d;
                if (u > loc_max_r) loc_max_r = u;
                xs.push_back(static_cast<u128>(v) * static_cast<u128>(v));
            }
            std::sort(xs.begin(), xs.end());
            const size_t m = xs.size();
            if (m < 4) continue;

            // Count 3D cubes inside S_all(b1) (and record large-root samples)
            diffs.clear();
            size_t j_lo = 1;
            for (size_t i = 0; i + 1 < m; ++i) {
                if (j_lo <= i) j_lo = i + 1;
                while (j_lo < m && xs[j_lo] - xs[i] <= b1) ++j_lo;
                for (size_t j = j_lo; j < m; ++j) {
                    diffs.push_back({xs[j] - xs[i], static_cast<uint32_t>(i)});
                }
            }
            std::sort(diffs.begin(), diffs.end(), [](const DiffEntry<u128> &a, const DiffEntry<u128> &b) {
                if (a.diff != b.diff) return a.diff < b.diff;
                return a.i < b.i;
            });

            size_t p = 0;
            while (p < diffs.size()) {
                size_t q = p + 1;
                while (q < diffs.size() && diffs[q].diff == diffs[p].diff) ++q;
                const size_t g = q - p;
                if (g >= 2) {
                    const u128 b2 = diffs[p].diff;
                    for (size_t a = p; a + 1 < q; ++a) {
                        const u128 b0 = xs[diffs[a].i];
                        for (size_t b = a + 1; b < q; ++b) {
                            const u128 b3 = xs[diffs[b].i] - b0;
                            if (b3 <= b2 || b3 == b1 + b2) continue;
                            ++loc_3d;
                            Cube3D c3;
                            if (verify_cube3d(b0, b1, b2, b3, c3)) {
                                if (c3.primitive) {
                                    ++loc_3d_prim;
                                    if (c3.max_root > 10000 && loc_prim_samples.size() < 20) {
                                        loc_prim_samples.push_back(c3);
                                    }
                                } else if (c3.max_root > 10000 && loc_samples.size() < 12) {
                                    loc_samples.push_back(c3);
                                }
                            }
                        }
                    }
                    // Also check 4D inside this same b2 group if g >= 4!
                    if (g >= 4) {
                        t_vals.clear();
                        for (size_t k = p; k < q; ++k) t_vals.push_back(xs[diffs[k].i]);
                        sub_diffs.clear();
                        for (size_t a = 0; a + 1 < g; ++a) {
                            for (size_t b = a + 1; b < g; ++b) {
                                u128 b3 = t_vals[b] - t_vals[a];
                                if (b3 <= b2 || b3 == b1 + b2) continue;
                                sub_diffs.push_back({b3, static_cast<uint32_t>(a)});
                            }
                        }
                        if (sub_diffs.size() >= 2) {
                            std::sort(sub_diffs.begin(), sub_diffs.end(),
                                [](const DiffEntry<u128> &a, const DiffEntry<u128> &b) {
                                    if (a.diff != b.diff) return a.diff < b.diff;
                                    return a.i < b.i;
                                });
                            size_t sp = 0;
                            while (sp < sub_diffs.size()) {
                                size_t sq = sp + 1;
                                while (sq < sub_diffs.size() && sub_diffs[sq].diff == sub_diffs[sp].diff) ++sq;
                                if (sq - sp >= 2) {
                                    const u128 b3 = sub_diffs[sp].diff;
                                    for (size_t a = sp; a + 1 < sq; ++a) {
                                        const u128 b0 = t_vals[sub_diffs[a].i];
                                        for (size_t b = a + 1; b < sq; ++b) {
                                            const u128 b4 = t_vals[sub_diffs[b].i] - b0;
                                            if (b4 <= b3) continue;
                                            if (steps_4d_distinct(b1, b2, b3, b4)) {
                                                Cube4D c4;
                                                if (verify_cube4d(b0, b1, b2, b3, b4, c4)) {
                                                    ++loc_4d;
                                                    loc_4d_list.push_back(c4);
                                                }
                                            }
                                        }
                                    }
                                }
                                sp = sq;
                            }
                        }
                    }
                }
                p = q;
            }
        }

        tot_3d += loc_3d;
        tot_3d_prim += loc_3d_prim;
        tot_4d += loc_4d;
        {
            uint64_t cur = max_b1_seen.load();
            while (loc_max_b1 > cur && !max_b1_seen.compare_exchange_weak(cur, loc_max_b1)) {}
        }
        {
            uint64_t cur = max_r_seen.load();
            while (loc_max_r > cur && !max_r_seen.compare_exchange_weak(cur, loc_max_r)) {}
        }
        std::lock_guard<std::mutex> lk(mtx);
        large_prim_samples.insert(large_prim_samples.end(), loc_prim_samples.begin(), loc_prim_samples.end());
        large_samples.insert(large_samples.end(), loc_samples.begin(), loc_samples.end());
        all_4d.insert(all_4d.end(), loc_4d_list.begin(), loc_4d_list.end());
    }

    std::sort(large_prim_samples.begin(), large_prim_samples.end(), [](const Cube3D &a, const Cube3D &b) {
        return a.max_root > b.max_root;
    });
    std::sort(large_samples.begin(), large_samples.end(), [](const Cube3D &a, const Cube3D &b) {
        return a.max_root > b.max_root;
    });
    std::vector<Cube3D> combined_samples;
    for (const auto &c : large_prim_samples) {
        if (combined_samples.size() >= 10) break;
        combined_samples.push_back(c);
    }
    for (const auto &c : large_samples) {
        if (combined_samples.size() >= 10) break;
        combined_samples.push_back(c);
    }

    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_sec = std::chrono::duration<double>(t1 - t0).count();
    res.targeted_b1_scanned = candidates.size();
    res.max_b1_tested = max_b1_seen.load();
    res.max_root_reached = max_r_seen.load();
    res.count_3d_found = tot_3d.load();
    res.count_3d_primitive = tot_3d_prim.load();
    res.count_4d_found = tot_4d.load();
    res.sample_large_3d = std::move(combined_samples);
    res.found_4d = std::move(all_4d);
    return res;
}

// ============================================================================
// Self-Test: Independent Brute-Force Oracle + Planted 4D Kernel Verification
// ============================================================================
bool run_self_test(int num_threads) {
    std::cout << "[self-test] Running brute-force oracle verification at R=300...\n";
    const uint64_t R = 300;
    const uint64_t R2 = R * R;
    std::vector<uint8_t> is_sq(R2 + 1, 0);
    for (uint64_t r = 0; r <= R; ++r) is_sq[r * r] = 1;

    uint64_t bf_2d = 0, bf_2d_pos = 0;
    std::map<std::pair<uint64_t, uint64_t>, std::vector<uint64_t>> by_b1b2;
    for (uint64_t i = 0; i <= R; ++i) {
        for (uint64_t j = i + 1; j <= R; ++j) {
            uint64_t b1 = j * j - i * i;
            for (uint64_t k = j + 1; k <= R; ++k) {
                uint64_t b2 = k * k - i * i;
                uint64_t top = i * i + b1 + b2;
                if (top > R2) break;
                if (is_sq[top]) {
                    ++bf_2d;
                    if (i > 0) ++bf_2d_pos;
                    by_b1b2[{b1, b2}].push_back(i * i);
                }
            }
        }
    }

    uint64_t bf_3d = 0, bf_3d_pos = 0, bf_3d_prim = 0;
    for (const auto &kv : by_b1b2) {
        const uint64_t b1 = kv.first.first;
        const uint64_t b2 = kv.first.second;
        const auto &b0s = kv.second;
        for (size_t a = 0; a < b0s.size(); ++a) {
            for (size_t b = a + 1; b < b0s.size(); ++b) {
                uint64_t b3 = b0s[b] - b0s[a];
                if (b3 <= b2 || b3 == b1 + b2) continue;
                ++bf_3d;
                if (b0s[a] > 0) ++bf_3d_pos;
                Cube3D c3;
                if (!verify_cube3d(b0s[a], b1, b2, b3, c3)) {
                    std::cerr << "[self-test] FAIL: brute-force 3D cube failed verify_cube3d!\n";
                    return false;
                }
                if (c3.primitive) ++bf_3d_prim;
            }
        }
    }

    auto fast = run_phase1_census(R, num_threads, false, 10);
    if (fast.count_2d_total != bf_2d || fast.count_2d_pos != bf_2d_pos ||
        fast.count_3d_total != bf_3d || fast.count_3d_pos != bf_3d_pos ||
        fast.count_3d_prim != bf_3d_prim) {
        std::cerr << "[self-test] FAIL: mismatch vs brute-force at R=120!\n"
                  << "  BF:   2D=" << bf_2d << " (pos " << bf_2d_pos << "), 3D=" << bf_3d
                  << " (pos " << bf_3d_pos << ", prim " << bf_3d_prim << ")\n"
                  << "  Fast: 2D=" << fast.count_2d_total << " (pos " << fast.count_2d_pos
                  << "), 3D=" << fast.count_3d_total << " (pos " << fast.count_3d_pos
                  << ", prim " << fast.count_3d_prim << ")\n";
        return false;
    }
    std::cout << "[self-test] PASS brute-force R=300: 2D=" << bf_2d << " (pos " << bf_2d_pos
              << "), 3D=" << bf_3d << " (pos " << bf_3d_pos << ", prim " << bf_3d_prim << ")\n";

    // Test planted 4D cube detection in detect_4d_in_S (both valid & degenerate rejection)
    {
        // Planted valid 4D cube: b0=100, b1=10, b2=25, b3=60, b4=150 (all 16 subset sums distinct)
        // Lower face S(b1) contains the 8 vertices of H(100; 25, 60, 150) plus noise
        std::vector<uint64_t> xs = {100, 113, 125, 160, 185, 211, 250, 275, 310, 335, 500};
        std::sort(xs.begin(), xs.end());
        std::vector<DiffEntry<uint64_t>> diffs, sub_diffs;
        std::vector<uint64_t> t_vals;
        std::vector<std::array<uint64_t, 5>> cands;
        detect_4d_in_S<uint64_t>(10, xs, 1000, 1000, diffs, sub_diffs, t_vals, cands);
        bool found_planted = false;
        for (const auto &c : cands) {
            if (c[0] == 100 && c[1] == 10 && c[2] == 25 && c[3] == 60 && c[4] == 150) {
                found_planted = true;
            }
        }
        if (!found_planted) {
            std::cerr << "[self-test] FAIL: detect_4d_in_S missed planted valid 4D cube!\n";
            return false;
        }
    }
    {
        // Planted degenerate 4D cube: b1=10, b2=25, b3=60, b4=95 = b1+b2+b3 (collision!)
        std::vector<uint64_t> xs = {100, 125, 160, 185, 195, 220, 255, 280};
        std::sort(xs.begin(), xs.end());
        std::vector<DiffEntry<uint64_t>> diffs, sub_diffs;
        std::vector<uint64_t> t_vals;
        std::vector<std::array<uint64_t, 5>> cands;
        detect_4d_in_S<uint64_t>(10, xs, 1000, 1000, diffs, sub_diffs, t_vals, cands);
        if (!cands.empty()) {
            std::cerr << "[self-test] FAIL: detect_4d_in_S accepted degenerate 4D cube!\n";
            return false;
        }
    }
    std::cout << "[self-test] PASS planted 4D detection & degenerate rejection!\n";
    return true;
}

void write_cube3d_json(std::ostream &os, const Cube3D &c, int indent) {
    std::string sp(indent, ' ');
    os << sp << "{\n";
    os << sp << "  \"dimension\": 3,\n";
    os << sp << "  \"b0\": " << u128_to_string(c.b0) << ",\n";
    os << sp << "  \"steps\": [" << u128_to_string(c.b1) << ", "
       << u128_to_string(c.b2) << ", " << u128_to_string(c.b3) << "],\n";
    os << sp << "  \"roots\": [";
    for (int i = 0; i < 8; ++i) {
        if (i) os << ", ";
        os << c.roots[i];
    }
    os << "],\n";
    os << sp << "  \"max_root\": " << c.max_root << ",\n";
    os << sp << "  \"strictly_positive\": " << (c.strictly_positive ? "true" : "false") << ",\n";
    os << sp << "  \"primitive\": " << (c.primitive ? "true" : "false") << "\n";
    os << sp << "}";
}

void write_cube4d_json(std::ostream &os, const Cube4D &c, int indent) {
    std::string sp(indent, ' ');
    os << sp << "{\n";
    os << sp << "  \"dimension\": 4,\n";
    os << sp << "  \"b0\": " << u128_to_string(c.b0) << ",\n";
    os << sp << "  \"steps\": [" << u128_to_string(c.b1) << ", "
       << u128_to_string(c.b2) << ", " << u128_to_string(c.b3) << ", "
       << u128_to_string(c.b4) << "],\n";
    os << sp << "  \"roots\": [";
    for (int i = 0; i < 16; ++i) {
        if (i) os << ", ";
        os << c.roots[i];
    }
    os << "],\n";
    os << sp << "  \"max_root\": " << c.max_root << ",\n";
    os << sp << "  \"strictly_positive\": " << (c.strictly_positive ? "true" : "false") << ",\n";
    os << sp << "  \"primitive\": " << (c.primitive ? "true" : "false") << "\n";
    os << sp << "}";
}

void write_summary_json(
    const std::string &path,
    int num_threads,
    const Phase1Result &p1,
    const Phase2Result &p2,
    const Phase3Result &p3,
    const Phase4Result &p4,
    double total_elapsed
) {
    std::ofstream os(path);
    if (!os) {
        std::cerr << "Error: cannot open output file " << path << "\n";
        std::exit(1);
    }
    os << std::fixed << std::setprecision(3);

    std::vector<Cube4D> all_4d;
    all_4d.insert(all_4d.end(), p1.found_4d.begin(), p1.found_4d.end());
    all_4d.insert(all_4d.end(), p2.found_4d.begin(), p2.found_4d.end());
    all_4d.insert(all_4d.end(), p3.found_4d.begin(), p3.found_4d.end());
    all_4d.insert(all_4d.end(), p4.found_4d.begin(), p4.found_4d.end());

    os << "{\n";
    os << "  \"problem\": \"Ben Green Open Problem 60 - Track 3 (Solymosi Reduced 4D Hilbert Cube of Squares Search)\",\n";
    os << "  \"definition\": \"H(b0; b1,...,bd) = {b0 + sum_{i in I} b_i : I subset {1..d}}, 0 < b1 < ... < bd, all 2^d vertices distinct squares in N (allowing 0^2; strictly_positive flags b0 > 0)\",\n";
    os << "  \"runtime\": {\n";
    os << "    \"omp_threads\": " << num_threads << ",\n";
    os << "    \"total_elapsed_sec\": " << total_elapsed << ",\n";
    os << "    \"peak_rss_mb\": " << get_peak_rss_mb() << "\n";
    os << "  },\n";

    os << "  \"certified_bounds\": {\n";
    os << "    \"exhaustive_2d_3d_4d_max_root\": " << p1.max_root << ",\n";
    os << "    \"exhaustive_2d_3d_4d_max_square\": " << (p1.max_root * p1.max_root) << ",\n";
    os << "    \"exhaustive_4d_max_root\": " << p2.max_root << ",\n";
    os << "    \"exhaustive_4d_max_square\": " << (p2.max_root * p2.max_root) << ",\n";
    os << "    \"unbounded_4d_min_step_b1_certified\": " << p3.max_b1 << ",\n";
    os << "    \"reduced_4d_cubes_found_total\": " << all_4d.size() << "\n";
    os << "  },\n";

    os << "  \"phase1_exhaustive_census\": {\n";
    os << "    \"max_root\": " << p1.max_root << ",\n";
    os << "    \"count_2d_total\": " << p1.count_2d_total << ",\n";
    os << "    \"count_2d_strictly_positive\": " << p1.count_2d_pos << ",\n";
    os << "    \"count_3d_total\": " << p1.count_3d_total << ",\n";
    os << "    \"count_3d_strictly_positive\": " << p1.count_3d_pos << ",\n";
    os << "    \"count_3d_primitive\": " << p1.count_3d_prim << ",\n";
    os << "    \"count_3d_with_zero_base_perfect_cuboids\": " << p1.count_3d_zero << ",\n";
    os << "    \"count_4d_total\": " << p1.count_4d_total << ",\n";
    os << "    \"count_4d_strictly_positive\": " << p1.count_4d_pos << ",\n";
    os << "    \"unbounded_4d_extensions_checked_3d_cubes\": " << p1.unbounded_3d_checked << ",\n";
    os << "    \"unbounded_4d_extensions_found\": " << p1.unbounded_4d_extensions_found << ",\n";
    os << "    \"elapsed_sec\": " << p1.elapsed_sec << "\n";
    os << "  },\n";

    os << "  \"phase2_deep_4d_exhaustive\": {\n";
    os << "    \"max_root\": " << p2.max_root << ",\n";
    os << "    \"b1_range_scanned\": " << p2.b1_scanned << ",\n";
    os << "    \"b1_candidates_ge8_reps\": " << p2.b1_with_ge8_reps << ",\n";
    os << "    \"count_4d_total\": " << p2.count_4d_total << ",\n";
    os << "    \"elapsed_sec\": " << p2.elapsed_sec << "\n";
    os << "  },\n";

    os << "  \"phase3_unbounded_smallest_step_4d\": {\n";
    os << "    \"max_b1\": " << p3.max_b1 << ",\n";
    os << "    \"max_possible_root_in_search\": " << p3.max_possible_root << ",\n";
    os << "    \"b1_candidates_ge8_reps\": " << p3.b1_with_ge8_reps << ",\n";
    os << "    \"count_4d_total\": " << p3.count_4d_total << ",\n";
    os << "    \"elapsed_sec\": " << p3.elapsed_sec << "\n";
    os << "  },\n";

    os << "  \"phase4_targeted_smooth_congruent\": {\n";
    os << "    \"targeted_b1_scanned\": " << p4.targeted_b1_scanned << ",\n";
    os << "    \"max_b1_tested\": " << p4.max_b1_tested << ",\n";
    os << "    \"max_root_reached\": " << p4.max_root_reached << ",\n";
    os << "    \"count_3d_found\": " << p4.count_3d_found << ",\n";
    os << "    \"count_3d_primitive\": " << p4.count_3d_primitive << ",\n";
    os << "    \"count_4d_found\": " << p4.count_4d_found << ",\n";
    os << "    \"elapsed_sec\": " << p4.elapsed_sec << "\n";
    os << "  },\n";

    os << "  \"sample_3d_cubes\": [\n";
    for (size_t i = 0; i < p1.sample_3d.size(); ++i) {
        write_cube3d_json(os, p1.sample_3d[i], 4);
        if (i + 1 < p1.sample_3d.size()) os << ",";
        os << "\n";
    }
    os << "  ],\n";

    os << "  \"sample_large_root_3d_cubes\": [\n";
    for (size_t i = 0; i < p4.sample_large_3d.size(); ++i) {
        write_cube3d_json(os, p4.sample_large_3d[i], 4);
        if (i + 1 < p4.sample_large_3d.size()) os << ",";
        os << "\n";
    }
    os << "  ],\n";

    os << "  \"found_4d_cubes\": [\n";
    for (size_t i = 0; i < all_4d.size(); ++i) {
        write_cube4d_json(os, all_4d[i], 4);
        if (i + 1 < all_4d.size()) os << ",";
        os << "\n";
    }
    os << "  ]\n";
    os << "}\n";
}

} // namespace

int main(int argc, char **argv) {
    uint64_t r_census = 12000;
    uint64_t r_4d = 75000;
    uint64_t b1_unb = 40000000;
    uint64_t smooth_max_m = 50000000000ULL; // 5e10 -> b1 up to 2e11, roots up to 5e10
    size_t smooth_targets = 400;
    int threads = 3;
    bool self_test = false;
    bool run_all = true;
    std::string out_path = "results/hilbert_cubes_summary.json";

    if (const char *env_t = std::getenv("OMP_NUM_THREADS")) {
        int t = std::atoi(env_t);
        if (t >= 1 && t <= 3) threads = t;
    }

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        auto need_val = [&](const std::string &name) -> std::string {
            if (i + 1 >= argc) {
                std::cerr << "Missing value for " << name << "\n";
                std::exit(1);
            }
            return argv[++i];
        };
        if (arg == "--r-census") {
            r_census = std::stoull(need_val(arg));
        } else if (arg == "--r-4d") {
            r_4d = std::stoull(need_val(arg));
        } else if (arg == "--b1-unbounded") {
            b1_unb = std::stoull(need_val(arg));
        } else if (arg == "--smooth-max-m") {
            smooth_max_m = std::stoull(need_val(arg));
        } else if (arg == "--smooth-targets") {
            smooth_targets = std::stoull(need_val(arg));
        } else if (arg == "--threads") {
            threads = std::max(1, std::min(3, std::stoi(need_val(arg))));
        } else if (arg == "--out") {
            out_path = need_val(arg);
        } else if (arg == "--self-test") {
            self_test = true;
            run_all = false;
        } else if (arg == "--self-test-and-run") {
            self_test = true;
            run_all = true;
        } else if (arg == "--help" || arg == "-h") {
            std::cout << "Usage: hilbert_cube_search [options]\n"
                      << "  --r-census R          Exhaustive 2D/3D/4D max root (default 6000)\n"
                      << "  --r-4d R              Deep exhaustive 4D-only max root (default 40000)\n"
                      << "  --b1-unbounded B      Unbounded smallest-step 4D bound (default 20000000)\n"
                      << "  --smooth-max-m M      Max M for smooth targeted b1=4M (default 5e10)\n"
                      << "  --smooth-targets K    Number of smooth targets (default 800)\n"
                      << "  --threads T           OpenMP threads, capped at 3 (default 3)\n"
                      << "  --out PATH            JSON summary output path\n"
                      << "  --self-test           Run brute-force & planted 4D self-tests only\n"
                      << "  --self-test-and-run   Run self-tests then full search\n";
            return 0;
        } else {
            std::cerr << "Unknown option: " << arg << "\n";
            return 1;
        }
    }

    if (self_test) {
        if (!run_self_test(threads)) return 1;
        if (!run_all) return 0;
    }

    auto t_start = std::chrono::steady_clock::now();
    std::cout << "=== Track 3: Reduced 4D Hilbert Cube of Squares Search ===\n";
    std::cout << "Threads: " << threads << " (capped <= 3)\n";

    std::cout << "[Phase 1] Exhaustive 2D/3D/4D census up to R=" << r_census << "...\n" << std::flush;
    auto p1 = run_phase1_census(r_census, threads, true, 25);
    std::cout << "  Done in " << std::fixed << std::setprecision(2) << p1.elapsed_sec << "s | "
              << "2D=" << p1.count_2d_total << " (pos " << p1.count_2d_pos << "), "
              << "3D=" << p1.count_3d_total << " (pos " << p1.count_3d_pos
              << ", prim " << p1.count_3d_prim << ", b0=0: " << p1.count_3d_zero << "), "
              << "4D=" << p1.count_4d_total
              << ", unb-ext-found=" << p1.unbounded_4d_extensions_found
              << " | Peak RSS=" << get_peak_rss_mb() << " MB\n" << std::flush;

    std::cout << "[Phase 2] Deep exhaustive 4D-only search up to R=" << r_4d << "...\n" << std::flush;
    auto p2 = run_phase2_deep_4d(r_4d, threads);
    std::cout << "  Done in " << p2.elapsed_sec << "s | b1_scanned=" << p2.b1_scanned
              << ", b1_ge8=" << p2.b1_with_ge8_reps << ", 4D=" << p2.count_4d_total
              << " | Peak RSS=" << get_peak_rss_mb() << " MB\n" << std::flush;

    std::cout << "[Phase 3] Unbounded smallest-step 4D search for all b1 <= " << b1_unb << "...\n" << std::flush;
    auto p3 = run_phase3_unbounded_b1(b1_unb, threads);
    std::cout << "  Done in " << p3.elapsed_sec << "s | b1_ge8=" << p3.b1_with_ge8_reps
              << ", 4D=" << p3.count_4d_total
              << " | Peak RSS=" << get_peak_rss_mb() << " MB\n" << std::flush;

    std::cout << "[Phase 4] Targeted smooth/congruent-number search (K=" << smooth_targets
              << ", M<=" << smooth_max_m << ")...\n" << std::flush;
    auto p4 = run_phase4_targeted_smooth(threads, smooth_max_m, smooth_targets);
    std::cout << "  Done in " << p4.elapsed_sec << "s | targets=" << p4.targeted_b1_scanned
              << ", max_root=" << p4.max_root_reached
              << ", 3D=" << p4.count_3d_found << " (prim " << p4.count_3d_primitive << "), 4D=" << p4.count_4d_found
              << " | Peak RSS=" << get_peak_rss_mb() << " MB\n" << std::flush;

    double total_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    write_summary_json(out_path, threads, p1, p2, p3, p4, total_sec);
    std::cout << "Summary written to " << out_path << " (total " << total_sec << "s, peak RSS "
              << get_peak_rss_mb() << " MB)\n";
    return 0;
}
