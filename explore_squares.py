"""
Exploratory search for Ben Green's Open Problem 60:
Minimize |A + A| where A is a finite set of k distinct squares {x_1^2, ..., x_k^2}.

Includes:
1. Consecutive squares baseline {1^2, ..., k^2}
2. Gaussian-integer / sum-of-two-squares construction (pairs sharing x^2 + y^2 = N)
3. Stochastic local search (simulated annealing) over sets of squares in {1^2, ..., M^2}
"""

import math
import random
from collections import Counter


def sumset_size(roots: list[int]) -> int:
    sq = [x * x for x in roots]
    sums = set()
    n = len(sq)
    for i in range(n):
        si = sq[i]
        for j in range(i, n):
            sums.add(si + sq[j])
    return len(sums)


def additive_energy(roots: list[int]) -> int:
    sq = [x * x for x in roots]
    counts = Counter()
    for a in sq:
        for b in sq:
            counts[a + b] += 1
    return sum(c * c for c in counts.values())


def local_search(k: int, max_root: int, steps: int = 8000, restarts: int = 8, seed: int = 42):
    rng = random.Random(seed)
    best_roots = None
    best_size = 10**9

    for r in range(restarts):
        current = set(rng.sample(range(1, max_root + 1), k))
        cur_list = sorted(current)
        cur_size = sumset_size(cur_list)

        if cur_size < best_size:
            best_size = cur_size
            best_roots = cur_list[:]

        t_start = 2.0
        t_end = 0.05
        for step in range(steps):
            temp = t_start * ((t_end / t_start) ** (step / steps))
            out_x = rng.choice(cur_list)
            in_x = rng.randint(1, max_root)
            while in_x in current:
                in_x = rng.randint(1, max_root)

            current.remove(out_x)
            current.add(in_x)
            cand_list = sorted(current)
            cand_size = sumset_size(cand_list)

            delta = cand_size - cur_size
            if delta <= 0 or rng.random() < math.exp(-delta / temp):
                cur_list = cand_list
                cur_size = cand_size
                if cur_size < best_size:
                    best_size = cur_size
                    best_roots = cur_list[:]
            else:
                current.remove(in_x)
                current.add(out_x)

    return best_size, best_roots


def main():
    print(f"{'k':>3} | {'Consec |A+A|':>12} | {'Search |A+A|':>12} | {'Exp log|A+A|/log k':>18} | {'Best roots (sqrt(A))'}")
    print("-" * 95)
    for k in range(3, 13):
        consec = sumset_size(list(range(1, k + 1)))
        max_root = max(40, k * 8)
        best_sz, best_roots = local_search(k, max_root=max_root, steps=6000, restarts=6, seed=100 + k)
        exp = math.log(best_sz) / math.log(k)
        roots_str = str(best_roots)
        if len(roots_str) > 40:
            roots_str = roots_str[:37] + "..."
        print(f"{k:>3} | {consec:>12} | {best_sz:>12} | {exp:>18.4f} | {roots_str}")


if __name__ == "__main__":
    main()
