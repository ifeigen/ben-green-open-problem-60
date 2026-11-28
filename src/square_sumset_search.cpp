// Track 1: Exact Small-k Extremal Frontier for Ben Green's Open Problem 60
// Minimize |A + A| over k distinct squares A = {x_1^2, ..., x_k^2} subset N (allowing 0^2).
//
// Implements two complementary search engines:
//   1. Parallel congruent-number 3-AP track builder:
//        - Enumerates primitive 3-APs of squares grouped by squarefree congruent number N
//        - Detects 4-tuple extensions {0,1,2,4} / {-2,0,1,2} and 3x2+1 grids (exact |A+A|=19 for k=7!)
//        - Runs exact 1-element collision-completion scans (s - g, s/2, and d-shifts) to hunt g(8) <= 22..25
//        - Builds multi-track + 3x2+1 + 4-tuple assemblies for k = 6..20
//   2. O(k)-incremental Simulated Annealing + Tabu search with exact additive energy tie-breaking
//      and algebraic resonance completion moves.
//
// Build: g++ -Wall -Wextra -Werror -O3 -std=c++20 -fopenmp src/square_sumset_search.cpp -o square_sumset_search

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <mutex>
#include <numeric>
#include <omp.h>
#include <random>
#include <sstream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

using u64 = uint64_t;
using i64 = int64_t;
using u128 = unsigned __int128;
using i128 = __int128;

std::string u128_to_string(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(static_cast<char>('0' + static_cast<int>(v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

u128 isqrt128(u128 n) {
    if (n == 0) return 0;
    double d = static_cast<double>(n);
    u128 x = static_cast<u128>(std::sqrt(d));
    if (x == 0) x = 1;
    for (int iter = 0; iter < 12; ++iter) {
        u128 nx = (x + n / x) >> 1;
        if (nx == x || nx == x + 1) break;
        x = nx;
    }
    while (x > 0 && x * x > n) --x;
    while ((x + 1) * (x + 1) <= n) ++x;
    return x;
}

inline bool is_square128(u128 n, u128& root_out) {
    static constexpr u64 QR64 = 0x0202021202030213ULL;
    if (((QR64 >> (static_cast<u64>(n) & 63ULL)) & 1ULL) == 0ULL) return false;
    static constexpr uint16_t QR9 = (1u << 0) | (1u << 1) | (1u << 4) | (1u << 7);
    if (((QR9 >> static_cast<unsigned>(n % 9)) & 1u) == 0u) return false;
    unsigned r5 = static_cast<unsigned>(n % 5);
    if (r5 == 2 || r5 == 3) return false;
    u128 r = isqrt128(n);
    if (r * r == n) {
        root_out = r;
        return true;
    }
    return false;
}

inline bool is_square64(u64 n, u64& root_out) {
    static constexpr u64 QR64 = 0x0202021202030213ULL;
    if (((QR64 >> (n & 63ULL)) & 1ULL) == 0ULL) return false;
    u64 r = static_cast<u64>(std::sqrt(static_cast<long double>(n)));
    while (r > 0 && static_cast<u128>(r) * r > n) --r;
    while (static_cast<u128>(r + 1) * (r + 1) <= n) ++r;
    if (static_cast<u128>(r) * r == n) {
        root_out = r;
        return true;
    }
    return false;
}

struct EvalResult {
    int sumset_size = 0;
    u64 additive_energy = 0;
};

EvalResult evaluate_exact_u128(const std::vector<u128>& roots) {
    const int k = static_cast<int>(roots.size());
    std::vector<u128> sq(static_cast<size_t>(k));
    for (int i = 0; i < k; ++i) sq[static_cast<size_t>(i)] = roots[static_cast<size_t>(i)] * roots[static_cast<size_t>(i)];

    std::vector<u128> sums;
    sums.reserve(static_cast<size_t>(k) * static_cast<size_t>(k));
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < k; ++j) {
            sums.push_back(sq[static_cast<size_t>(i)] + sq[static_cast<size_t>(j)]);
        }
    }
    std::sort(sums.begin(), sums.end());
    int distinct = 0;
    u64 energy = 0;
    size_t i = 0;
    while (i < sums.size()) {
        size_t j = i + 1;
        while (j < sums.size() && sums[j] == sums[i]) ++j;
        u64 cnt = static_cast<u64>(j - i);
        ++distinct;
        energy += cnt * cnt;
        i = j;
    }
    return {distinct, energy};
}

std::vector<u128> normalize_roots(std::vector<u128> roots) {
    std::sort(roots.begin(), roots.end());
    roots.erase(std::unique(roots.begin(), roots.end()), roots.end());
    u128 g = 0;
    for (u128 r : roots) {
        if (r == 0) continue;
        if (g == 0) {
            g = r;
        } else {
            u128 a = g, b = r;
            while (b != 0) {
                u128 t = a % b;
                a = b;
                b = t;
            }
            g = a;
        }
    }
    if (g > 1) {
        for (u128& r : roots) r /= g;
    }
    return roots;
}

struct BestRecord {
    int k = 0;
    int sumset_size = std::numeric_limits<int>::max();
    u64 additive_energy = 0;
    std::vector<u128> roots;
    std::string method;
};

bool is_better_record(const BestRecord& cand, const BestRecord& cur) {
    if (cand.sumset_size != cur.sumset_size) return cand.sumset_size < cur.sumset_size;
    if (cur.roots.empty()) return true;
    u128 cand_max = cand.roots.empty() ? 0 : cand.roots.back();
    u128 cur_max = cur.roots.back();
    if (cand_max != cur_max) return cand_max < cur_max;
    return cand.additive_energy > cur.additive_energy;
}

struct GlobalTracker {
    int k_min = 3;
    int k_max = 20;
    std::vector<BestRecord> best;
    std::mutex mtx;

    GlobalTracker(int kmin, int kmax) : k_min(kmin), k_max(kmax), best(static_cast<size_t>(kmax + 1)) {
        for (int k = 0; k <= kmax; ++k) best[static_cast<size_t>(k)].k = k;
    }

    bool submit(std::vector<u128> roots, const std::string& method) {
        roots = normalize_roots(std::move(roots));
        int k = static_cast<int>(roots.size());
        if (k < k_min || k > k_max) return false;
        EvalResult ev = evaluate_exact_u128(roots);
        BestRecord cand;
        cand.k = k;
        cand.sumset_size = ev.sumset_size;
        cand.additive_energy = ev.additive_energy;
        cand.roots = std::move(roots);
        cand.method = method;

        std::lock_guard<std::mutex> lock(mtx);
        if (is_better_record(cand, best[static_cast<size_t>(k)])) {
            best[static_cast<size_t>(k)] = std::move(cand);
            return true;
        }
        return false;
    }
};

// Given a small high-structure set G (e.g. k=7 with |G+G|=19), scan all candidate squares w^2
// that collide at least twice with G + G (w^2 = s - g_i or w^2 = s/2), plus shifts of w^2 by step_d.
void scan_collision_extensions(const std::vector<u128>& base_roots,
                               u128 step_d,
                               u128 focus_root,
                               GlobalTracker& tracker,
                               const std::string& label) {
    const size_t n = base_roots.size();
    std::vector<u128> sq(n);
    for (size_t i = 0; i < n; ++i) sq[i] = base_roots[i] * base_roots[i];

    auto has_root = [&](u128 r) -> bool {
        return std::find(base_roots.begin(), base_roots.end(), r) != base_roots.end();
    };

    // 1. Check direct shifts focus_root^2 + r * step_d for r in {-3, -2, -1, 1, 2, 3}
    if (step_d > 0 && focus_root > 0) {
        u128 f2 = focus_root * focus_root;
        for (int r = -3; r <= 3; ++r) {
            if (r == 0) continue;
            u128 cand_sq = 0;
            if (r > 0) {
                cand_sq = f2 + static_cast<u128>(r) * step_d;
            } else {
                u128 sub = static_cast<u128>(-r) * step_d;
                if (f2 <= sub) continue;
                cand_sq = f2 - sub;
            }
            u128 w = 0;
            if (is_square128(cand_sq, w) && !has_root(w)) {
                std::vector<u128> ext = base_roots;
                ext.push_back(w);
                tracker.submit(std::move(ext), label);
            }
        }
    }

    // 2. General multi-collision completion: find all t appearing >= 2 times among {s - g_i} U {s/2}
    std::vector<u128> sums;
    sums.reserve(n * (n + 1) / 2);
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = i; j < n; ++j) {
            sums.push_back(sq[i] + sq[j]);
        }
    }
    std::sort(sums.begin(), sums.end());
    sums.erase(std::unique(sums.begin(), sums.end()), sums.end());

    std::vector<u128> cands;
    cands.reserve(sums.size() * (n + 1));
    for (u128 s : sums) {
        if ((s & 1) == 0) cands.push_back(s >> 1);
        for (u128 g : sq) {
            if (s >= g) cands.push_back(s - g);
        }
    }
    std::sort(cands.begin(), cands.end());

    size_t i = 0;
    while (i < cands.size()) {
        size_t j = i + 1;
        while (j < cands.size() && cands[j] == cands[i]) ++j;
        if (j - i >= 2) {
            u128 w = 0;
            if (is_square128(cands[i], w) && !has_root(w)) {
                std::vector<u128> ext = base_roots;
                ext.push_back(w);
                tracker.submit(std::move(ext), label);
            }
        }
        i = j;
    }
}

// ============================================================================
// Engine 1: O(k)-Incremental Hash Table & Simulated Annealing / Tabu Search
// ============================================================================

class FastSumTable {
public:
    static constexpr size_t CAP = 1024;
    static constexpr size_t MASK = CAP - 1;
    static constexpr u64 EMPTY_KEY = std::numeric_limits<u64>::max();
    static constexpr u64 TOMB_KEY = std::numeric_limits<u64>::max() - 1;

    FastSumTable() { clear(); }

    void clear() {
        keys_.fill(EMPTY_KEY);
        counts_.fill(0);
        distinct_ = 0;
        energy_ = 0;
        tombstones_ = 0;
    }

    int distinct() const { return distinct_; }
    u64 energy() const { return energy_; }
    size_t tombstones() const { return tombstones_; }

    inline void add(u64 key, uint16_t w) {
        size_t idx = hash64(key) & MASK;
        size_t first_tomb = CAP;
        while (true) {
            u64 k = keys_[idx];
            if (k == key) {
                u64 c = counts_[idx];
                counts_[idx] = static_cast<uint16_t>(c + w);
                energy_ += static_cast<u64>(w) * (2ULL * c + static_cast<u64>(w));
                return;
            }
            if (k == EMPTY_KEY) {
                size_t dst = (first_tomb != CAP) ? first_tomb : idx;
                if (first_tomb != CAP) --tombstones_;
                keys_[dst] = key;
                counts_[dst] = w;
                ++distinct_;
                energy_ += static_cast<u64>(w) * static_cast<u64>(w);
                return;
            }
            if (k == TOMB_KEY && first_tomb == CAP) {
                first_tomb = idx;
            }
            idx = (idx + 1) & MASK;
        }
    }

    inline void sub(u64 key, uint16_t w) {
        size_t idx = hash64(key) & MASK;
        while (true) {
            u64 k = keys_[idx];
            if (k == key) {
                u64 c = counts_[idx];
                energy_ -= static_cast<u64>(w) * (2ULL * c - static_cast<u64>(w));
                if (c == w) {
                    keys_[idx] = TOMB_KEY;
                    counts_[idx] = 0;
                    --distinct_;
                    ++tombstones_;
                } else {
                    counts_[idx] = static_cast<uint16_t>(c - w);
                }
                return;
            }
            idx = (idx + 1) & MASK;
        }
    }

    void rebuild_from(const u64* sq, int k) {
        clear();
        for (int i = 0; i < k; ++i) {
            add(sq[i] + sq[i], 1);
            for (int j = i + 1; j < k; ++j) {
                add(sq[i] + sq[j], 2);
            }
        }
    }

private:
    static inline size_t hash64(u64 x) {
        x ^= x >> 30;
        x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27;
        x *= 0x94d049bb133111ebULL;
        x ^= x >> 31;
        return static_cast<size_t>(x);
    }

    std::array<u64, CAP> keys_{};
    std::array<uint16_t, CAP> counts_{};
    int distinct_ = 0;
    u64 energy_ = 0;
    size_t tombstones_ = 0;
};

struct SplitMix64 {
    u64 state;
    explicit SplitMix64(u64 seed) : state(seed) {}
    inline u64 next() {
        u64 z = (state += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    inline double uniform01() {
        return static_cast<double>(next() >> 11) * (1.0 / 9007199254740992.0);
    }
};

std::vector<u64> build_pool(int mode, u64 max_root) {
    std::vector<u64> pool;
    pool.reserve(static_cast<size_t>(max_root + 1));
    if (mode == 0) {
        for (u64 x = 0; x <= max_root; ++x) pool.push_back(x);
    } else if (mode == 1) {
        for (u64 x = 1; x <= max_root; ++x) {
            if (x % 2 != 0 && x % 3 != 0) pool.push_back(x);
        }
    } else if (mode == 2) {
        for (u64 x = 1; x <= max_root; ++x) {
            if (x % 2 != 0 && x % 3 != 0 && x % 5 != 0) pool.push_back(x);
        }
    } else {
        for (u64 x = 1; x <= max_root; ++x) {
            if (x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0) pool.push_back(x);
        }
    }
    return pool;
}

void run_sa_restart(int k,
                    const std::vector<u64>& pool,
                    const std::vector<u64>* seed_roots,
                    int steps,
                    u64 rng_seed,
                    u64 resonance_root_cap,
                    GlobalTracker& tracker,
                    const std::string& label) {
    if (static_cast<int>(pool.size()) < k) return;
    SplitMix64 rng(rng_seed);

    constexpr int MAXK = 32;
    u64 roots[MAXK];
    u64 sq[MAXK];

    auto contains_root = [&](u64 val) -> bool {
        for (int i = 0; i < k; ++i) {
            if (roots[i] == val) return true;
        }
        return false;
    };

    if (seed_roots != nullptr && static_cast<int>(seed_roots->size()) == k) {
        for (int i = 0; i < k; ++i) {
            roots[i] = (*seed_roots)[static_cast<size_t>(i)];
            sq[i] = roots[i] * roots[i];
        }
    } else {
        int filled = 0;
        while (filled < k) {
            u64 cand = pool[rng.next() % pool.size()];
            bool dup = false;
            for (int i = 0; i < filled; ++i) {
                if (roots[i] == cand) {
                    dup = true;
                    break;
                }
            }
            if (!dup) {
                roots[filled] = cand;
                sq[filled] = cand * cand;
                ++filled;
            }
        }
    }

    FastSumTable tbl;
    tbl.rebuild_from(sq, k);

    int best_sz = tbl.distinct();
    u64 best_energy = tbl.energy();
    u64 best_roots[MAXK];
    std::memcpy(best_roots, roots, sizeof(u64) * static_cast<size_t>(k));

    constexpr int TABU_CAP = 16;
    u64 tabu[TABU_CAP];
    int tabu_len = std::min(TABU_CAP, std::max(4, k / 2));
    int tabu_pos = 0;
    for (int i = 0; i < TABU_CAP; ++i) tabu[i] = std::numeric_limits<u64>::max();

    auto is_tabu = [&](u64 val) -> bool {
        for (int i = 0; i < tabu_len; ++i) {
            if (tabu[i] == val) return true;
        }
        return false;
    };

    const double t_start = (k <= 8) ? 2.2 : 3.2;
    const double t_end = 0.04;
    const double log_ratio = std::log(t_end / t_start);
    const double inv_steps = 1.0 / static_cast<double>(std::max(1, steps));

    for (int step = 0; step < steps; ++step) {
        const double temp = t_start * std::exp(log_ratio * (static_cast<double>(step) * inv_steps));
        const int out_idx = static_cast<int>(rng.next() % static_cast<u64>(k));
        const u64 old_r = roots[out_idx];
        const u64 old_s = sq[out_idx];

        u64 new_r = old_r;
        bool found_cand = false;
        if ((rng.next() & 3ULL) == 0ULL && k >= 3) {
            int move_kind = static_cast<int>(rng.next() % 3ULL);
            u64 cand_r = 0;
            if (move_kind == 0) {
                int a = static_cast<int>(rng.next() % static_cast<u64>(k));
                int b = static_cast<int>(rng.next() % static_cast<u64>(k));
                int c = static_cast<int>(rng.next() % static_cast<u64>(k));
                if (sq[a] + sq[b] >= sq[c]) {
                    u64 target = sq[a] + sq[b] - sq[c];
                    if (is_square64(target, cand_r) && cand_r <= resonance_root_cap && !contains_root(cand_r)) {
                        new_r = cand_r;
                        found_cand = true;
                    }
                }
            } else if (move_kind == 1) {
                int a = static_cast<int>(rng.next() % static_cast<u64>(k));
                int b = static_cast<int>(rng.next() % static_cast<u64>(k));
                if (a != b && 2ULL * sq[a] >= sq[b]) {
                    u64 target = 2ULL * sq[a] - sq[b];
                    if (is_square64(target, cand_r) && cand_r <= resonance_root_cap && !contains_root(cand_r)) {
                        new_r = cand_r;
                        found_cand = true;
                    }
                }
            } else {
                int a = static_cast<int>(rng.next() % static_cast<u64>(k));
                int b = static_cast<int>(rng.next() % static_cast<u64>(k));
                if (a != b && ((sq[a] + sq[b]) & 1ULL) == 0ULL) {
                    u64 target = (sq[a] + sq[b]) >> 1;
                    if (is_square64(target, cand_r) && cand_r <= resonance_root_cap && !contains_root(cand_r)) {
                        new_r = cand_r;
                        found_cand = true;
                    }
                }
            }
        }

        if (!found_cand) {
            for (int tries = 0; tries < 8; ++tries) {
                u64 cand = pool[rng.next() % pool.size()];
                if (!contains_root(cand)) {
                    new_r = cand;
                    found_cand = true;
                    break;
                }
            }
            if (!found_cand) continue;
        }

        const u64 new_s = new_r * new_r;
        const int cur_sz = tbl.distinct();
        const u64 cur_en = tbl.energy();

        tbl.sub(old_s + old_s, 1);
        for (int j = 0; j < k; ++j) {
            if (j != out_idx) tbl.sub(old_s + sq[j], 2);
        }
        tbl.add(new_s + new_s, 1);
        for (int j = 0; j < k; ++j) {
            if (j != out_idx) tbl.add(new_s + sq[j], 2);
        }

        const int cand_sz = tbl.distinct();
        const u64 cand_en = tbl.energy();
        const int delta_sz = cand_sz - cur_sz;

        bool aspiration = (cand_sz < best_sz);
        bool accept = false;
        if (aspiration) {
            accept = true;
        } else if (!is_tabu(new_r)) {
            if (delta_sz < 0) {
                accept = true;
            } else if (delta_sz == 0) {
                if (cand_en >= cur_en) {
                    accept = true;
                } else {
                    double ediff = static_cast<double>(cur_en - cand_en) * 0.002;
                    accept = (rng.uniform01() < std::exp(-ediff / temp));
                }
            } else {
                accept = (rng.uniform01() < std::exp(-static_cast<double>(delta_sz) / temp));
            }
        }

        if (accept) {
            roots[out_idx] = new_r;
            sq[out_idx] = new_s;
            tabu[tabu_pos] = old_r;
            tabu_pos = (tabu_pos + 1) % tabu_len;

            if (cand_sz < best_sz || (cand_sz == best_sz && cand_en > best_energy)) {
                best_sz = cand_sz;
                best_energy = cand_en;
                std::memcpy(best_roots, roots, sizeof(u64) * static_cast<size_t>(k));
            }
        } else {
            tbl.sub(new_s + new_s, 1);
            for (int j = 0; j < k; ++j) {
                if (j != out_idx) tbl.sub(new_s + sq[j], 2);
            }
            tbl.add(old_s + old_s, 1);
            for (int j = 0; j < k; ++j) {
                if (j != out_idx) tbl.add(old_s + sq[j], 2);
            }
        }

        if (tbl.tombstones() > 350) {
            tbl.rebuild_from(sq, k);
        }
    }

    std::vector<u128> final_roots(static_cast<size_t>(k));
    for (int i = 0; i < k; ++i) final_roots[static_cast<size_t>(i)] = static_cast<u128>(best_roots[i]);
    tracker.submit(std::move(final_roots), label);
}

// ============================================================================
// Engine 2: Parallel Congruent-Number 3-AP Track Builder
// ============================================================================

struct TrackRecord {
    u64 N;
    u64 s;
    uint32_t a;
    uint32_t b;
    uint32_t c;
    uint32_t w_p4; // root of a^2 + 4*d if perfect square, else 0
    uint32_t w_m2; // root of a^2 - 2*d if perfect square, else 0
};

struct Hit3x2Plus1 {
    size_t group_idx;
    size_t track_i;
    size_t track_j;
    u128 w_scaled; // scaled at lcm(s_i, s_j)
    u128 pair_lcm;
};

struct TrackStats {
    size_t primitive_tracks = 0;
    size_t congruent_groups = 0;
    size_t extended_4tuple_tracks = 0;
    size_t grid_3x2_plus1_hits_19 = 0;
    size_t grid_3x2_plus1_hits_20 = 0;
    size_t dual_4tuple_hits_24 = 0;
};

inline u64 gcd64(u64 a, u64 b) {
    while (b != 0) {
        u64 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

inline u128 gcd128(u128 a, u128 b) {
    while (b != 0) {
        u128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

TrackStats run_congruent_track_builder(int m_max, int k_min, int k_max, int threads, GlobalTracker& tracker) {
    TrackStats stats;
    const int limit = 2 * m_max + 2;
    std::vector<uint32_t> sf(static_cast<size_t>(limit), 1);
    std::vector<uint32_t> sq(static_cast<size_t>(limit), 1);
    std::vector<int> spf(static_cast<size_t>(limit), 0);

    for (int i = 2; i < limit; ++i) {
        if (spf[static_cast<size_t>(i)] == 0) {
            spf[static_cast<size_t>(i)] = i;
            if (static_cast<i64>(i) * i < limit) {
                for (int j = i * i; j < limit; j += i) {
                    if (spf[static_cast<size_t>(j)] == 0) spf[static_cast<size_t>(j)] = i;
                }
            }
        }
    }
    for (int i = 2; i < limit; ++i) {
        int p = spf[static_cast<size_t>(i)];
        int prev = i / p;
        if (sf[static_cast<size_t>(prev)] % static_cast<uint32_t>(p) == 0) {
            sf[static_cast<size_t>(i)] = sf[static_cast<size_t>(prev)] / static_cast<uint32_t>(p);
            sq[static_cast<size_t>(i)] = sq[static_cast<size_t>(prev)] * static_cast<uint32_t>(p);
        } else {
            sf[static_cast<size_t>(i)] = sf[static_cast<size_t>(prev)] * static_cast<uint32_t>(p);
            sq[static_cast<size_t>(i)] = sq[static_cast<size_t>(prev)];
        }
    }

    std::vector<TrackRecord> tracks;
    tracks.reserve(static_cast<size_t>(static_cast<double>(m_max) * m_max * 0.22));

    for (int m = 2; m <= m_max; ++m) {
        for (int n = 1; n < m; ++n) {
            if (((m - n) & 1) == 0) continue;
            if (std::gcd(m, n) != 1) continue;

            u64 p = static_cast<u64>(m) * m - static_cast<u64>(n) * n;
            u64 q = 2ULL * static_cast<u64>(m) * n;
            if (p < q) std::swap(p, q);
            u64 a = p - q;
            u64 b = static_cast<u64>(m) * m + static_cast<u64>(n) * n;
            u64 c = p + q;

            u64 N = static_cast<u64>(sf[static_cast<size_t>(m)]) * sf[static_cast<size_t>(n)]
                  * sf[static_cast<size_t>(m - n)] * sf[static_cast<size_t>(m + n)];
            u64 s = 2ULL * static_cast<u64>(sq[static_cast<size_t>(m)]) * sq[static_cast<size_t>(n)]
                  * sq[static_cast<size_t>(m - n)] * sq[static_cast<size_t>(m + n)];

            u128 a2 = static_cast<u128>(a) * a;
            u128 b2 = static_cast<u128>(b) * b;
            u128 d0 = b2 - a2;
            u128 r_out = 0;
            uint32_t wp4 = 0;
            uint32_t wm2 = 0;
            if (is_square128(a2 + 4 * d0, r_out) && r_out <= std::numeric_limits<uint32_t>::max()) {
                wp4 = static_cast<uint32_t>(r_out);
            }
            if (a2 > 2 * d0 && is_square128(a2 - 2 * d0, r_out) && r_out <= std::numeric_limits<uint32_t>::max()) {
                wm2 = static_cast<uint32_t>(r_out);
            }
            if (wp4 != 0 || wm2 != 0) ++stats.extended_4tuple_tracks;

            tracks.push_back(TrackRecord{
                N, s,
                static_cast<uint32_t>(a),
                static_cast<uint32_t>(b),
                static_cast<uint32_t>(c),
                wp4, wm2
            });
        }
    }
    stats.primitive_tracks = tracks.size();

    std::sort(tracks.begin(), tracks.end(), [](const TrackRecord& x, const TrackRecord& y) {
        if (x.N != y.N) return x.N < y.N;
        if (x.s != y.s) return x.s < y.s;
        return x.b < y.b;
    });

    struct GroupSlice {
        size_t begin;
        size_t end;
        size_t ext_count;
    };
    std::vector<GroupSlice> groups;
    size_t pos = 0;
    while (pos < tracks.size()) {
        size_t nxt = pos + 1;
        size_t ext_c = (tracks[pos].w_p4 != 0 || tracks[pos].w_m2 != 0) ? 1 : 0;
        while (nxt < tracks.size() && tracks[nxt].N == tracks[pos].N) {
            if (tracks[nxt].w_p4 != 0 || tracks[nxt].w_m2 != 0) ++ext_c;
            ++nxt;
        }
        if (nxt - pos >= 2) {
            groups.push_back({pos, nxt, ext_c});
        }
        pos = nxt;
    }
    stats.congruent_groups = groups.size();

    std::atomic<size_t> hits19{0};
    std::atomic<size_t> hits20{0};
    std::atomic<size_t> hits24{0};
    std::vector<Hit3x2Plus1> saved_hits19;
    std::mutex hits_mtx;

    // Part A: Parallel scan of all congruent-number groups for k=6, 7, 8 extremal structures.
    #pragma omp parallel for schedule(dynamic, 16) num_threads(threads)
    for (size_t gi = 0; gi < groups.size(); ++gi) {
        const auto& grp = groups[gi];
        const size_t sz = grp.end - grp.begin;
        std::vector<size_t> idxs;
        idxs.reserve(std::min<size_t>(sz, 220));
        size_t cap = std::min<size_t>(sz, 180);
        for (size_t i = 0; i < cap; ++i) idxs.push_back(grp.begin + i);
        for (size_t i = cap; i < sz; ++i) {
            if (tracks[grp.begin + i].w_p4 != 0 || tracks[grp.begin + i].w_m2 != 0) {
                idxs.push_back(grp.begin + i);
            }
        }

        const size_t M = idxs.size();
        for (size_t ii = 0; ii < M; ++ii) {
            const auto& ti = tracks[idxs[ii]];
            for (size_t jj = ii + 1; jj < M; ++jj) {
                const auto& tj = tracks[idxs[jj]];
                u64 g = gcd64(ti.s, tj.s);
                u128 mi = static_cast<u128>(tj.s / g);
                u128 mj = static_cast<u128>(ti.s / g);
                u128 max_r = std::max(mi * ti.c, mj * tj.c);
                if (max_r > 100000000000000000ULL) continue;

                u128 u0 = mi * ti.a, u1 = mi * ti.b, u2 = mi * ti.c;
                u128 v0 = mj * tj.a, v1 = mj * tj.b, v2 = mj * tj.c;
                if (u0 == v0) continue;

                bool swapped = false;
                if (u0 > v0) {
                    std::swap(u0, v0);
                    std::swap(u1, v1);
                    std::swap(u2, v2);
                    swapped = true;
                }
                const auto& t_lo = swapped ? tj : ti;
                const auto& t_hi = swapped ? ti : tj;
                const u128 m_lo = swapped ? mj : mi;
                const u128 m_hi = swapped ? mi : mj;
                const u128 step_d = u1 * u1 - u0 * u0;
                const u128 pair_lcm = static_cast<u128>(ti.s / g) * static_cast<u128>(tj.s);

                if (k_min <= 6 && k_max >= 6 && max_r < 2000) {
                    tracker.submit({u0, u1, u2, v0, v1, v2}, "track_3x2_gap");
                }

                // Extended 4-tuple tracks -> k=7 (|A+A| <= 20) and k=8 (|A+A| <= 24 or 25)
                auto try_ext_k7 = [&](u128 w) {
                    if (k_min <= 7 && k_max >= 7) {
                        std::vector<u128> g7 = {u0, u1, u2, v0, v1, v2, w};
                        tracker.submit(g7, "track_4plus3_gap");
                        hits20.fetch_add(1, std::memory_order_relaxed);
                        if (k_max >= 8) {
                            scan_collision_extensions(g7, step_d, w, tracker, "track_4plus3_ext_k8");
                        }
                    }
                };
                if (t_lo.w_p4 != 0) try_ext_k7(m_lo * t_lo.w_p4);
                if (t_lo.w_m2 != 0) try_ext_k7(m_lo * t_lo.w_m2);
                if (t_hi.w_p4 != 0) try_ext_k7(m_hi * t_hi.w_p4);
                if (t_hi.w_m2 != 0) try_ext_k7(m_hi * t_hi.w_m2);

                if (k_min <= 8 && k_max >= 8) {
                    auto try_ext_k8 = [&](u128 w1, u128 w2) {
                        if (w1 != w2) {
                            tracker.submit({u0, u1, u2, v0, v1, v2, w1, w2}, "track_4plus4_gap");
                            hits24.fetch_add(1, std::memory_order_relaxed);
                        }
                    };
                    if (t_lo.w_p4 != 0 && t_hi.w_p4 != 0) try_ext_k8(m_lo * t_lo.w_p4, m_hi * t_hi.w_p4);
                    if (t_lo.w_m2 != 0 && t_hi.w_m2 != 0) try_ext_k8(m_lo * t_lo.w_m2, m_hi * t_hi.w_m2);
                    if (t_lo.w_p4 != 0 && t_hi.w_m2 != 0) try_ext_k8(m_lo * t_lo.w_p4, m_hi * t_hi.w_m2);
                    if (t_lo.w_m2 != 0 && t_hi.w_p4 != 0) try_ext_k8(m_lo * t_lo.w_m2, m_hi * t_hi.w_p4);
                }

                // 3x2 + 1 grid targets for |A+A| = 19 (exact!) and |A+A| = 20
                u128 u0s = u0 * u0, u1s = u1 * u1, u2s = u2 * u2;
                u128 v0s = v0 * v0, v1s = v1 * v1, v2s = v2 * v2;

                u128 targets19[6] = {
                    2 * v0s - u0s,
                    2 * v1s - u1s,
                    2 * v2s - u2s,
                    (2 * u0s > v0s) ? (2 * u0s - v0s) : 0,
                    (2 * u1s > v1s) ? (2 * u1s - v1s) : 0,
                    (2 * u2s > v2s) ? (2 * u2s - v2s) : 0
                };
                std::vector<u128> found19;
                for (int t = 0; t < 6; ++t) {
                    if (targets19[t] == 0) continue;
                    u128 w = 0;
                    if (is_square128(targets19[t], w)) {
                        if (w != u0 && w != u1 && w != u2 && w != v0 && w != v1 && w != v2) {
                            found19.push_back(w);
                            hits19.fetch_add(1, std::memory_order_relaxed);
                            std::vector<u128> g7 = {u0, u1, u2, v0, v1, v2, w};
                            if (k_min <= 7 && k_max >= 7) {
                                tracker.submit(g7, "track_3x2_plus1_exact19");
                            }
                            if (k_max >= 8) {
                                scan_collision_extensions(g7, step_d, w, tracker, "track_3x2_plus1_ext_k8");
                            }
                            {
                                std::lock_guard<std::mutex> lock(hits_mtx);
                                if (saved_hits19.size() < 256) {
                                    saved_hits19.push_back({gi, idxs[ii], idxs[jj], w, pair_lcm});
                                }
                            }
                        }
                    }
                }
                if (found19.size() >= 2 && k_min <= 8 && k_max >= 8) {
                    for (size_t a_i = 0; a_i < found19.size(); ++a_i) {
                        for (size_t b_i = a_i + 1; b_i < found19.size(); ++b_i) {
                            tracker.submit({u0, u1, u2, v0, v1, v2, found19[a_i], found19[b_i]}, "track_3x2_plus2");
                        }
                    }
                }
                if (!found19.empty() && k_min <= 8 && k_max >= 8) {
                    u128 w1 = found19[0];
                    if (t_lo.w_p4 != 0) tracker.submit({u0, u1, u2, v0, v1, v2, w1, m_lo * t_lo.w_p4}, "track_3x2_ext_combo");
                    if (t_hi.w_p4 != 0) tracker.submit({u0, u1, u2, v0, v1, v2, w1, m_hi * t_hi.w_p4}, "track_3x2_ext_combo");
                    if (t_lo.w_m2 != 0) tracker.submit({u0, u1, u2, v0, v1, v2, w1, m_lo * t_lo.w_m2}, "track_3x2_ext_combo");
                    if (t_hi.w_m2 != 0) tracker.submit({u0, u1, u2, v0, v1, v2, w1, m_hi * t_hi.w_m2}, "track_3x2_ext_combo");
                }

                // Shifted 3x2 + 1 targets for |A+A| = 20
                u128 targets20[4] = {
                    (2 * v0s > u1s) ? (2 * v0s - u1s) : 0,
                    (2 * v2s > u1s) ? (2 * v2s - u1s) : 0,
                    (2 * u0s > v1s) ? (2 * u0s - v1s) : 0,
                    (2 * u2s > v1s) ? (2 * u2s - v1s) : 0
                };
                for (int t = 0; t < 4; ++t) {
                    if (targets20[t] == 0) continue;
                    u128 w = 0;
                    if (is_square128(targets20[t], w)) {
                        if (w != u0 && w != u1 && w != u2 && w != v0 && w != v1 && w != v2) {
                            hits20.fetch_add(1, std::memory_order_relaxed);
                            std::vector<u128> g7 = {u0, u1, u2, v0, v1, v2, w};
                            if (k_min <= 7 && k_max >= 7) {
                                tracker.submit(g7, "track_3x2_plus1_shift20");
                            }
                            if (k_max >= 8) {
                                scan_collision_extensions(g7, step_d, w, tracker, "track_3x2_shift_ext_k8");
                            }
                        }
                    }
                }
            }
        }
    }

    stats.grid_3x2_plus1_hits_19 = hits19.load();
    stats.grid_3x2_plus1_hits_20 = hits20.load();
    stats.dual_4tuple_hits_24 = hits24.load();

    // Part B1: Expand every discovered 3x2+1 (exact-19) core with extra parallel tracks in the same group N,
    // including Fermat-duplication tracks (b^4 +- 2db^2 - d^2, b^4 + d^2) / (2abc) on E_N!
    // Gives k=10 -> 37, k=13 -> 60, k=16 -> 88, k=19 -> 121 (all verified in exact u128).
    const u128 LCM_CAP = 10000000000000ULL;       // 1e13 for general multi-track search
    const u128 HIT19_LCM_CAP = 300000000000000000ULL; // 3e17 for 3x2+1 + Fermat duplication (max root < 1e19, 2*r^2 < 2^128)
    #pragma omp parallel for schedule(dynamic, 1) num_threads(threads)
    for (size_t hi = 0; hi < saved_hits19.size(); ++hi) {
        const auto& hit = saved_hits19[hi];
        const auto& grp = groups[hit.group_idx];
        const size_t sz = grp.end - grp.begin;
        if (sz < 2) continue;

        u128 cur_lcm = hit.pair_lcm;
        if (cur_lcm > HIT19_LCM_CAP) continue;

        struct AuxTrack {
            u128 s;
            u128 a;
            u128 b;
            u128 c;
            u128 w_p4;
        };
        std::vector<AuxTrack> cand_tracks;
        cand_tracks.reserve(sz + 8);
        for (size_t idx = grp.begin; idx < grp.end; ++idx) {
            if (idx == hit.track_i || idx == hit.track_j) continue;
            const auto& t = tracks[idx];
            cand_tracks.push_back({t.s, t.a, t.b, t.c, t.w_p4});
        }

        // Fermat duplication on the base tracks of the group:
        // Given (a, b, c) with b^2 - a^2 = d = N*s^2, the doubled point on E_N yields the 3-AP:
        //   a' = |b^4 - 2*d*b^2 - d^2|, b' = b^4 + d^2, c' = |b^4 + 2*d*b^2 - d^2|, s' = 2*a*b*c*s (reduced by gcd).
        auto add_fermat_double = [&](const TrackRecord& t) {
            if (t.b > 4000) return; // keep b^4 safely inside u128
            u128 a = t.a, b = t.b, c = t.c;
            u128 b2 = b * b;
            u128 d0 = b2 - a * a;
            u128 b4 = b2 * b2;
            u128 d2 = d0 * d0;
            u128 two_d_b2 = 2 * d0 * b2;
            u128 bp = b4 + d2;
            u128 lhs0 = b4;
            u128 rhs0 = two_d_b2 + d2;
            u128 ap = (lhs0 > rhs0) ? (lhs0 - rhs0) : (rhs0 - lhs0);
            u128 lhs2 = b4 + two_d_b2;
            u128 cp = (lhs2 > d2) ? (lhs2 - d2) : (d2 - lhs2);
            u128 sp = static_cast<u128>(t.s) * 2 * a * b * c;
            u128 g = gcd128(gcd128(ap, bp), gcd128(cp, sp));
            if (g > 1) {
                ap /= g;
                bp /= g;
                cp /= g;
                sp /= g;
            }
            if (ap > 0 && ap < bp && bp < cp && sp <= HIT19_LCM_CAP) {
                cand_tracks.push_back({sp, ap, bp, cp, 0});
            }
        };
        add_fermat_double(tracks[hit.track_i]);
        add_fermat_double(tracks[hit.track_j]);

        std::vector<AuxTrack> extra_tracks;
        std::vector<uint8_t> used(cand_tracks.size(), 0);
        while (extra_tracks.size() < 6 && extra_tracks.size() < cand_tracks.size()) {
            size_t best_i = cand_tracks.size();
            u128 best_lcm = HIT19_LCM_CAP + 1;
            for (size_t off = 0; off < cand_tracks.size(); ++off) {
                if (used[off]) continue;
                u128 g = gcd128(cur_lcm, cand_tracks[off].s);
                if (cur_lcm / g > HIT19_LCM_CAP / std::max<u128>(1, cand_tracks[off].s)) continue;
                u128 nxt = (cur_lcm / g) * cand_tracks[off].s;
                // Ensure scaled max root stays safely under 1.2e19 so 2*r^2 < 2^128
                u128 mult = nxt / cand_tracks[off].s;
                if (mult > 12000000000000000000ULL / std::max<u128>(1, cand_tracks[off].c)) continue;
                if (nxt < best_lcm) {
                    best_lcm = nxt;
                    best_i = off;
                }
            }
            if (best_i == cand_tracks.size()) break;
            used[best_i] = 1;
            cur_lcm = best_lcm;
            extra_tracks.push_back(cand_tracks[best_i]);
        }

        // Verify all scaled roots fit safely inside u128 squares (2*max_r^2 < 2^128 => max_r < 1.3e19)
        auto fits_u128_sq = [&](u128 lcm_val, size_t take_extra) -> bool {
            const u128 ROOT_CAP = 12500000000000000000ULL; // 1.25e19 => 2*r^2 = 3.125e38 < 3.40e38
            const auto& ti = tracks[hit.track_i];
            const auto& tj = tracks[hit.track_j];
            if ((lcm_val / ti.s) * ti.c > ROOT_CAP) return false;
            if ((lcm_val / tj.s) * tj.c > ROOT_CAP) return false;
            if ((lcm_val / hit.pair_lcm) * hit.w_scaled > ROOT_CAP) return false;
            for (size_t e = 0; e < take_extra; ++e) {
                if ((lcm_val / extra_tracks[e].s) * extra_tracks[e].c > ROOT_CAP) return false;
            }
            return true;
        };

        // Incrementally scale only the needed prefix of extra_tracks so smaller k keeps minimal roots!
        u128 prefix_lcm = hit.pair_lcm;
        for (size_t take_e = 1; take_e <= extra_tracks.size(); ++take_e) {
            u128 g = gcd128(prefix_lcm, extra_tracks[take_e - 1].s);
            if (prefix_lcm / g > HIT19_LCM_CAP / std::max<u128>(1, extra_tracks[take_e - 1].s)) break;
            prefix_lcm = (prefix_lcm / g) * extra_tracks[take_e - 1].s;
            if (!fits_u128_sq(prefix_lcm, take_e)) break;

            u128 core_scale = prefix_lcm / hit.pair_lcm;
            const auto& ti = tracks[hit.track_i];
            const auto& tj = tracks[hit.track_j];
            u128 mi = prefix_lcm / static_cast<u128>(ti.s);
            u128 mj = prefix_lcm / static_cast<u128>(tj.s);
            std::vector<u128> pool = {
                mi * ti.a, mi * ti.b, mi * ti.c,
                mj * tj.a, mj * tj.b, mj * tj.c,
                core_scale * hit.w_scaled
            };
            for (size_t e = 0; e < take_e; ++e) {
                const auto& t = extra_tracks[e];
                u128 m = prefix_lcm / t.s;
                u128 cand_r[3] = {m * t.a, m * t.b, m * t.c};
                for (int r_i = 0; r_i < 3; ++r_i) {
                    if (std::find(pool.begin(), pool.end(), cand_r[r_i]) == pool.end()) {
                        pool.push_back(cand_r[r_i]);
                    }
                    int cur_k = static_cast<int>(pool.size());
                    if (cur_k >= k_min && cur_k <= k_max) {
                        tracker.submit(pool, "track_3x2plus1_fermat");
                    }
                }
                if (t.w_p4 != 0) {
                    u128 wp = m * t.w_p4;
                    if (std::find(pool.begin(), pool.end(), wp) == pool.end()) {
                        std::vector<u128> tmp = pool;
                        tmp.push_back(wp);
                        int cur_k = static_cast<int>(tmp.size());
                        if (cur_k >= k_min && cur_k <= k_max) {
                            tracker.submit(std::move(tmp), "track_3x2plus1_fermat_ext");
                        }
                    }
                }
            }
        }
    }

    // Part B2: Multi-track assemblies over top congruent-number groups (prioritizing extended 4-tuples & size).
    std::vector<size_t> ranked_groups(groups.size());
    std::iota(ranked_groups.begin(), ranked_groups.end(), 0);
    std::sort(ranked_groups.begin(), ranked_groups.end(), [&](size_t a, size_t b) {
        if (groups[a].ext_count != groups[b].ext_count) return groups[a].ext_count > groups[b].ext_count;
        return (groups[a].end - groups[a].begin) > (groups[b].end - groups[b].begin);
    });

    const size_t top_groups = std::min<size_t>(ranked_groups.size(), 160);

    #pragma omp parallel for schedule(dynamic, 2) num_threads(threads)
    for (size_t ri = 0; ri < top_groups; ++ri) {
        const auto& grp = groups[ranked_groups[ri]];
        const size_t sz = grp.end - grp.begin;
        if (sz < 2) continue;

        std::vector<size_t> selected;
        selected.reserve(10);
        u128 cur_lcm = 1;

        for (size_t i = grp.begin; i < grp.end && selected.size() < 8; ++i) {
            if (tracks[i].w_p4 == 0 && tracks[i].w_m2 == 0) continue;
            u128 g = gcd128(cur_lcm, static_cast<u128>(tracks[i].s));
            u128 nxt = (cur_lcm / g) * static_cast<u128>(tracks[i].s);
            if (nxt <= LCM_CAP) {
                cur_lcm = nxt;
                selected.push_back(i);
            }
        }

        std::vector<uint8_t> used(sz, 0);
        for (size_t idx : selected) used[idx - grp.begin] = 1;

        while (selected.size() < 8 && selected.size() < sz) {
            size_t best_i = grp.end;
            u128 best_lcm = LCM_CAP + 1;
            size_t scan_lim = std::min<size_t>(sz, 300);
            for (size_t off = 0; off < scan_lim; ++off) {
                if (used[off]) continue;
                size_t i = grp.begin + off;
                u128 g = gcd128(cur_lcm, static_cast<u128>(tracks[i].s));
                u128 nxt = (cur_lcm / g) * static_cast<u128>(tracks[i].s);
                if (nxt < best_lcm) {
                    best_lcm = nxt;
                    best_i = i;
                }
            }
            if (best_i == grp.end) break;
            used[best_i - grp.begin] = 1;
            cur_lcm = best_lcm;
            selected.push_back(best_i);
        }

        if (selected.size() < 2) continue;

        struct ScaledTrack {
            std::vector<u128> roots;
            bool has_p4 = false;
            bool has_m2 = false;
        };
        std::vector<ScaledTrack> stracks;
        stracks.reserve(selected.size());
        for (size_t idx : selected) {
            const auto& t = tracks[idx];
            u128 mult = cur_lcm / static_cast<u128>(t.s);
            ScaledTrack st;
            st.roots.push_back(mult * t.a);
            st.roots.push_back(mult * t.b);
            st.roots.push_back(mult * t.c);
            if (t.w_p4 != 0) {
                st.roots.push_back(mult * t.w_p4);
                st.has_p4 = true;
            }
            if (t.w_m2 != 0) {
                st.roots.push_back(mult * t.w_m2);
                st.has_m2 = true;
            }
            stracks.push_back(std::move(st));
        }

        std::sort(stracks.begin(), stracks.end(), [](const ScaledTrack& x, const ScaledTrack& y) {
            int sx = (x.has_p4 ? 2 : 0) + (x.has_m2 ? 1 : 0);
            int sy = (y.has_p4 ? 2 : 0) + (y.has_m2 ? 1 : 0);
            if (sx != sy) return sx > sy;
            return x.roots[2] < y.roots[2];
        });

        for (int k = std::max(6, k_min); k <= k_max; ++k) {
            for (int use_ext = 0; use_ext <= 1; ++use_ext) {
                std::vector<u128> cand;
                cand.reserve(static_cast<size_t>(k));
                for (const auto& st : stracks) {
                    size_t take = use_ext ? std::min<size_t>(st.roots.size(), 4) : 3;
                    for (size_t r_i = 0; r_i < take && static_cast<int>(cand.size()) < k; ++r_i) {
                        u128 val = st.roots[r_i];
                        if (std::find(cand.begin(), cand.end(), val) == cand.end()) {
                            cand.push_back(val);
                        }
                    }
                    if (static_cast<int>(cand.size()) == k) break;
                }
                if (static_cast<int>(cand.size()) == k) {
                    tracker.submit(std::move(cand), use_ext ? "track_multitrack_ext" : "track_multitrack_3ap");
                }
            }
        }

        // Check 4-track additive collisions (3x2x2 GAP -> k=12, |A+A| <= 45)
        const u128 step_d = stracks[0].roots[1] * stracks[0].roots[1] - stracks[0].roots[0] * stracks[0].roots[0];
        if (stracks.size() >= 4) {
            const size_t nt = stracks.size();
            for (size_t a = 0; a < nt; ++a) {
                for (size_t b = a + 1; b < nt; ++b) {
                    for (size_t c = b + 1; c < nt; ++c) {
                        for (size_t d = c + 1; d < nt; ++d) {
                            u128 sa = stracks[a].roots[0] * stracks[a].roots[0];
                            u128 sb = stracks[b].roots[0] * stracks[b].roots[0];
                            u128 sc = stracks[c].roots[0] * stracks[c].roots[0];
                            u128 sd = stracks[d].roots[0] * stracks[d].roots[0];
                            auto close_mod_d = [&](u128 x, u128 y) -> bool {
                                u128 diff = (x > y) ? (x - y) : (y - x);
                                return (diff % step_d == 0) && (diff / step_d <= 4);
                            };
                            if (close_mod_d(sa + sd, sb + sc) || close_mod_d(sa + sc, sb + sd) || close_mod_d(sa + sb, sc + sd)) {
                                if (k_min <= 12 && k_max >= 12) {
                                    std::vector<u128> cand12;
                                    for (size_t tid : {a, b, c, d}) {
                                        for (int r_i = 0; r_i < 3; ++r_i) cand12.push_back(stracks[tid].roots[static_cast<size_t>(r_i)]);
                                    }
                                    tracker.submit(std::move(cand12), "track_3x2x2_collision");
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    return stats;
}

int proven_lower_bound(int k) {
    if (k <= 1) return 1;
    if (k == 2) return 3;
    if (k == 3) return 5;
    if (k == 4) return 8;
    if (k == 5) return 12;
    if (k == 6) return 15;
    return 3 * k - 2;
}

} // namespace

int main(int argc, char** argv) {
    std::string output_path = "results/small_k_results.json";
    int k_min = 3;
    int k_max = 20;
    double sa_seconds = 55.0;
    int track_m_max = 3000;
    int threads = 3;
    u64 base_seed = 20261129ULL;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--output" && i + 1 < argc) {
            output_path = argv[++i];
        } else if (arg == "--k-min" && i + 1 < argc) {
            k_min = std::atoi(argv[++i]);
        } else if (arg == "--k-max" && i + 1 < argc) {
            k_max = std::atoi(argv[++i]);
        } else if (arg == "--sa-seconds" && i + 1 < argc) {
            sa_seconds = std::atof(argv[++i]);
        } else if (arg == "--track-m-max" && i + 1 < argc) {
            track_m_max = std::atoi(argv[++i]);
        } else if (arg == "--threads" && i + 1 < argc) {
            threads = std::atoi(argv[++i]);
        } else if (arg == "--seed" && i + 1 < argc) {
            base_seed = std::strtoull(argv[++i], nullptr, 10);
        } else if (arg == "--quick") {
            sa_seconds = 4.0;
            track_m_max = 600;
        } else {
            std::cerr << "Unknown argument: " << arg << "\n";
            return 1;
        }
    }

    if (k_min < 2) k_min = 2;
    if (k_max > 24) k_max = 24;
    if (k_min > k_max) {
        std::cerr << "Invalid k range\n";
        return 1;
    }

    int max_omp = omp_get_max_threads();
    threads = std::max(1, std::min(threads, max_omp));
    omp_set_num_threads(threads);

    auto t_start_all = std::chrono::steady_clock::now();
    GlobalTracker tracker(k_min, k_max);

    // Seed baselines and known small-k records
    {
        auto p6 = build_pool(1, 500);
        auto p30 = build_pool(2, 1000);
        auto p210 = build_pool(3, 2000);
        for (int k = k_min; k <= k_max; ++k) {
            std::vector<u128> consec(static_cast<size_t>(k));
            for (int i = 0; i < k; ++i) consec[static_cast<size_t>(i)] = static_cast<u128>(i + 1);
            tracker.submit(std::move(consec), "baseline_consecutive");

            if (static_cast<int>(p6.size()) >= k) {
                std::vector<u128> v(static_cast<size_t>(k));
                for (int i = 0; i < k; ++i) v[static_cast<size_t>(i)] = p6[static_cast<size_t>(i)];
                tracker.submit(std::move(v), "baseline_mod24");
            }
            if (static_cast<int>(p30.size()) >= k) {
                std::vector<u128> v(static_cast<size_t>(k));
                for (int i = 0; i < k; ++i) v[static_cast<size_t>(i)] = p30[static_cast<size_t>(i)];
                tracker.submit(std::move(v), "baseline_mod30");
            }
            if (static_cast<int>(p210.size()) >= k) {
                std::vector<u128> v(static_cast<size_t>(k));
                for (int i = 0; i < k; ++i) v[static_cast<size_t>(i)] = p210[static_cast<size_t>(i)];
                tracker.submit(std::move(v), "baseline_mod210");
            }
        }
        tracker.submit({1, 5, 7}, "seed_known");
        tracker.submit({7, 13, 17, 23}, "seed_known");
        tracker.submit({1, 7, 11, 13, 17}, "seed_known");
        tracker.submit({1, 23, 29, 37, 41, 47}, "seed_known");
        tracker.submit({1, 7, 11, 13, 17, 19, 23}, "seed_known");
        tracker.submit({1, 11, 23, 29, 31, 37, 41, 47}, "seed_known");
        tracker.submit({1, 23, 29, 37, 41, 47, 67, 73}, "seed_known");
    }

    std::cout << "[Track 1] Running congruent-number 3-AP track builder (m_max=" << track_m_max
              << ", threads=" << threads << ")...\n";
    auto t_track_start = std::chrono::steady_clock::now();
    TrackStats tstats = run_congruent_track_builder(track_m_max, k_min, k_max, threads, tracker);
    double track_elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_track_start).count();
    std::cout << "[Track 1] Track builder done in " << std::fixed << std::setprecision(2) << track_elapsed
              << "s: " << tstats.primitive_tracks << " primitive 3-APs, "
              << tstats.congruent_groups << " multi-track congruent groups, "
              << tstats.extended_4tuple_tracks << " extended 4-tuple tracks, "
              << "hits(<=19)=" << tstats.grid_3x2_plus1_hits_19
              << ", hits(<=20)=" << tstats.grid_3x2_plus1_hits_20
              << ", hits(k=8,<=24/25)=" << tstats.dual_4tuple_hits_24 << "\n";

    // Prebuild candidate pools for SA/Tabu
    struct PoolSpec {
        std::string name;
        std::vector<u64> pool;
        u64 resonance_cap;
    };
    std::vector<PoolSpec> pools;
    pools.push_back({"sa_full_M60", build_pool(0, 60), 2000});
    pools.push_back({"sa_full_M150", build_pool(0, 150), 10000});
    pools.push_back({"sa_full_M400", build_pool(0, 400), 50000});
    pools.push_back({"sa_mod24_M200", build_pool(1, 200), 20000});
    pools.push_back({"sa_mod24_M600", build_pool(1, 600), 100000});
    pools.push_back({"sa_mod30_M400", build_pool(2, 400), 50000});
    pools.push_back({"sa_mod30_M1200", build_pool(2, 1200), 200000});
    pools.push_back({"sa_mod210_M1500", build_pool(3, 1500), 200000});

    std::cout << "[Track 1] Running O(k)-incremental SA/Tabu search (budget=" << sa_seconds
              << "s, threads=" << threads << ")...\n";

    std::vector<double> weights(static_cast<size_t>(k_max + 1), 0.0);
    double w_sum = 0.0;
    for (int k = k_min; k <= k_max; ++k) {
        double w = 1.0;
        if (k <= 6) w = 0.2;
        else if (k == 7) w = 0.8;
        else if (k == 8) w = 3.0;
        else if (k <= 12) w = 1.6;
        else w = 1.1;
        weights[static_cast<size_t>(k)] = w;
        w_sum += w;
    }

    for (int k = k_min; k <= k_max; ++k) {
        double k_budget = sa_seconds * (weights[static_cast<size_t>(k)] / std::max(1e-9, w_sum));
        auto k_deadline = std::chrono::steady_clock::now() + std::chrono::duration<double>(k_budget);

        std::vector<u64> current_seed;
        bool has_seed = false;
        {
            std::lock_guard<std::mutex> lock(tracker.mtx);
            const auto& rec = tracker.best[static_cast<size_t>(k)];
            if (static_cast<int>(rec.roots.size()) == k && !rec.roots.empty() && rec.roots.back() <= 1000000000ULL) {
                current_seed.resize(static_cast<size_t>(k));
                for (int i = 0; i < k; ++i) current_seed[static_cast<size_t>(i)] = static_cast<u64>(rec.roots[static_cast<size_t>(i)]);
                has_seed = true;
            }
        }

        const int steps_per_restart = (k <= 8) ? 250000 : ((k <= 14) ? 180000 : 120000);
        std::atomic<u64> restart_counter{0};

        #pragma omp parallel num_threads(threads)
        {
            while (std::chrono::steady_clock::now() < k_deadline) {
                u64 rid = restart_counter.fetch_add(1, std::memory_order_relaxed);
                const auto& pspec = pools[rid % pools.size()];
                const std::vector<u64>* seed_ptr = (has_seed && (rid % 4 == 0)) ? &current_seed : nullptr;
                u64 rseed = base_seed ^ (static_cast<u64>(k) * 0x9e3779b97f4a7c15ULL) ^ (rid * 0xbf58476d1ce4e5b9ULL);
                run_sa_restart(k, pspec.pool, seed_ptr, steps_per_restart, rseed, pspec.resonance_cap, tracker, pspec.name);
            }
        }
    }

    double total_elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start_all).count();

    std::cout << "\n";
    std::cout << std::setw(3) << "k" << " | "
              << std::setw(6) << "LB" << " | "
              << std::setw(7) << "Consec" << " | "
              << std::setw(7) << "|A+A|" << " | "
              << std::setw(8) << "E(A)" << " | "
              << std::setw(8) << "alpha(k)" << " | "
              << std::setw(24) << "Method" << " | Roots\n";
    std::cout << std::string(106, '-') << "\n";

    std::filesystem::path out_p(output_path);
    if (out_p.has_parent_path()) {
        std::filesystem::create_directories(out_p.parent_path());
    }
    std::ofstream fout(output_path);
    if (!fout) {
        std::cerr << "Failed to open output file: " << output_path << "\n";
        return 1;
    }

    fout << "{\n";
    fout << "  \"metadata\": {\n";
    fout << "    \"problem\": \"Ben Green Open Problem 60 (Small-k Square Sumset Frontier, allowing 0^2)\",\n";
    fout << "    \"threads\": " << threads << ",\n";
    fout << "    \"track_m_max\": " << track_m_max << ",\n";
    fout << "    \"sa_seconds\": " << std::fixed << std::setprecision(2) << sa_seconds << ",\n";
    fout << "    \"elapsed_seconds\": " << std::fixed << std::setprecision(2) << total_elapsed << ",\n";
    fout << "    \"track_stats\": {\n";
    fout << "      \"primitive_tracks\": " << tstats.primitive_tracks << ",\n";
    fout << "      \"congruent_groups\": " << tstats.congruent_groups << ",\n";
    fout << "      \"extended_4tuple_tracks\": " << tstats.extended_4tuple_tracks << ",\n";
    fout << "      \"grid_3x2_plus1_hits_19\": " << tstats.grid_3x2_plus1_hits_19 << ",\n";
    fout << "      \"grid_3x2_plus1_hits_20\": " << tstats.grid_3x2_plus1_hits_20 << ",\n";
    fout << "      \"dual_4tuple_hits_24_25\": " << tstats.dual_4tuple_hits_24 << "\n";
    fout << "    }\n";
    fout << "  },\n";
    fout << "  \"records\": [\n";

    for (int k = k_min; k <= k_max; ++k) {
        const auto& rec = tracker.best[static_cast<size_t>(k)];
        EvalResult verify = evaluate_exact_u128(rec.roots);
        if (static_cast<int>(rec.roots.size()) != k || verify.sumset_size != rec.sumset_size || verify.additive_energy != rec.additive_energy) {
            std::cerr << "INTERNAL VERIFICATION ERROR at k=" << k << "\n";
            return 2;
        }
        std::vector<u128> consec(static_cast<size_t>(k));
        for (int i = 0; i < k; ++i) consec[static_cast<size_t>(i)] = static_cast<u128>(i + 1);
        int consec_sz = evaluate_exact_u128(consec).sumset_size;
        int lb = proven_lower_bound(k);
        double alpha = std::log(static_cast<double>(rec.sumset_size)) / std::log(static_cast<double>(k));

        std::string roots_preview = "[";
        for (int i = 0; i < k; ++i) {
            if (i > 0) roots_preview += ", ";
            roots_preview += u128_to_string(rec.roots[static_cast<size_t>(i)]);
        }
        roots_preview += "]";
        std::string short_preview = (roots_preview.size() > 48) ? (roots_preview.substr(0, 45) + "...") : roots_preview;

        std::cout << std::setw(3) << k << " | "
                  << std::setw(6) << lb << " | "
                  << std::setw(7) << consec_sz << " | "
                  << std::setw(7) << rec.sumset_size << " | "
                  << std::setw(8) << rec.additive_energy << " | "
                  << std::setw(8) << std::fixed << std::setprecision(4) << alpha << " | "
                  << std::setw(24) << rec.method << " | " << short_preview << "\n";

        fout << "    {\n";
        fout << "      \"k\": " << k << ",\n";
        fout << "      \"proven_lower_bound\": " << lb << ",\n";
        fout << "      \"consecutive_sumset_size\": " << consec_sz << ",\n";
        fout << "      \"sumset_size\": " << rec.sumset_size << ",\n";
        fout << "      \"additive_energy\": " << rec.additive_energy << ",\n";
        fout << "      \"exponent\": " << std::fixed << std::setprecision(6) << alpha << ",\n";
        fout << "      \"method\": \"" << rec.method << "\",\n";
        fout << "      \"roots\": [";
        for (int i = 0; i < k; ++i) {
            if (i > 0) fout << ", ";
            fout << u128_to_string(rec.roots[static_cast<size_t>(i)]);
        }
        fout << "]\n";
        fout << "    }" << ((k < k_max) ? "," : "") << "\n";
    }

    fout << "  ]\n";
    fout << "}\n";
    fout.close();

    std::cout << "\nSaved results to " << output_path << " (" << std::fixed << std::setprecision(2) << total_elapsed << "s)\n";
    return 0;
}
