// Single-threaded, memory-bounded exact sumset size |A + A| and additive energy E(A)
// for sets of k distinct non-negative integer squares A = {r_i^2}.
//
// Compiles cleanly with:
//   g++ -Wall -Wextra -Werror -O3 -std=c++20 src/sumset_eval.cpp -o /tmp/bg60_sumset_eval
// (and also with -fopenmp if desired; executes strictly single-threaded).

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

namespace {

using u64 = std::uint64_t;
using u128 = unsigned __int128;

std::string to_string_u128(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(static_cast<char>('0' + static_cast<int>(v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

inline u64 splitmix64(u64 x) noexcept {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

inline u64 hash_val(u64 s) noexcept {
    return splitmix64(s);
}

inline u64 hash_val(u128 s) noexcept {
    u64 lo = static_cast<u64>(s);
    u64 hi = static_cast<u64>(s >> 64);
    return splitmix64(lo ^ splitmix64(hi));
}

template <typename T>
std::pair<u64, u128> evaluate_squares(const std::vector<u64>& roots) {
    const std::size_t k = roots.size();
    std::vector<T> sq(k);
    std::vector<T> diag(k);
    for (std::size_t i = 0; i < k; ++i) {
        T r = static_cast<T>(roots[i]);
        sq[i] = r * r;
        diag[i] = sq[i] + sq[i];
    }

    const u64 total_pairs = static_cast<u64>(k) * (static_cast<u64>(k) + 1ULL) / 2ULL;
    // Keep per-bucket buffer <= 128 MB so total RSS stays well below 200 MB even at k = 10,000.
    constexpr std::size_t kTargetBytes = 128ULL * 1024ULL * 1024ULL;
    const u64 max_elems_per_bucket = static_cast<u64>(kTargetBytes / sizeof(T));

    u64 num_buckets = 1;
    while ((total_pairs + num_buckets - 1) / num_buckets > max_elems_per_bucket / 2ULL) {
        num_buckets <<= 1;
    }
    const u64 mask = num_buckets - 1;

    std::vector<T> buf;
    buf.reserve(static_cast<std::size_t>((total_pairs / num_buckets) + (total_pairs / num_buckets) / 8 + 1024));

    u64 sumset_size = 0;
    u128 energy = 0;
    u128 ordered_pair_check = 0;

    for (u64 b = 0; b < num_buckets; ++b) {
        buf.clear();
        if (num_buckets == 1) {
            for (std::size_t i = 0; i < k; ++i) {
                const T si = sq[i];
                for (std::size_t j = i; j < k; ++j) {
                    buf.push_back(si + sq[j]);
                }
            }
        } else {
            for (std::size_t i = 0; i < k; ++i) {
                const T si = sq[i];
                for (std::size_t j = i; j < k; ++j) {
                    const T s = si + sq[j];
                    if ((hash_val(s) & mask) == b) {
                        buf.push_back(s);
                    }
                }
            }
        }

        std::sort(buf.begin(), buf.end());

        std::size_t idx = 0;
        const std::size_t m = buf.size();
        while (idx < m) {
            const T s = buf[idx];
            std::size_t nxt = idx + 1;
            while (nxt < m && buf[nxt] == s) {
                ++nxt;
            }
            const u64 cnt = static_cast<u64>(nxt - idx);
            // Because a -> 2a is injective on distinct squares, s appears at most once on diagonal.
            const bool is_diag = std::binary_search(diag.begin(), diag.end(), s);
            const u64 mult = is_diag ? (2ULL * cnt - 1ULL) : (2ULL * cnt);

            sumset_size += 1ULL;
            energy += static_cast<u128>(mult) * static_cast<u128>(mult);
            ordered_pair_check += static_cast<u128>(mult);
            idx = nxt;
        }
    }

    const u128 expected_ordered = static_cast<u128>(k) * static_cast<u128>(k);
    if (ordered_pair_check != expected_ordered) {
        std::cerr << "Internal invariant failure: ordered_pair_check mismatch\n";
        std::exit(2);
    }

    return {sumset_size, energy};
}

}  // namespace

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);

    std::size_t k = 0;
    if (!(std::cin >> k)) {
        std::cerr << "Failed to read k\n";
        return 1;
    }

    std::vector<u64> roots(k);
    u64 max_r = 0;
    for (std::size_t i = 0; i < k; ++i) {
        if (!(std::cin >> roots[i])) {
            std::cerr << "Failed to read root " << i << "\n";
            return 1;
        }
        if (roots[i] > max_r) {
            max_r = roots[i];
        }
    }

    std::sort(roots.begin(), roots.end());
    for (std::size_t i = 1; i < k; ++i) {
        if (roots[i] == roots[i - 1]) {
            std::cerr << "Duplicate root detected: " << roots[i] << "\n";
            return 1;
        }
    }

    // 3_000_000_000^2 * 2 = 1.8e19 < 2^64 - 1 (~1.844e19)
    std::pair<u64, u128> res;
    if (max_r <= 3000000000ULL) {
        res = evaluate_squares<u64>(roots);
    } else if (max_r <= (1ULL << 62)) {
        res = evaluate_squares<u128>(roots);
    } else {
        std::cerr << "Root exceeds 2^62; use pure-Python big-integer evaluator\n";
        return 3;
    }

    std::cout << res.first << " " << to_string_u128(res.second) << "\n";
    return 0;
}
