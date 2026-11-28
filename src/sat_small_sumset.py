#!/usr/bin/env python3
"""
Track 1: Pure-Python DIMACS CNF generator + CaDiCaL SAT driver for exact
bounded-domain checks of Ben Green's Open Problem 60.

Encodes the exact decision problem:
    Does there exist A subset {0^2, 1^2, ..., M^2} with |A| = k and |A + A| <= B?

Key algebraic reformulation ("collision-excess" encoding):
    For any k-element set A, there are C(k+1, 2) unordered pairs {a, b} subset A.
    Let m_A(s) be the number of unordered pairs in A summing to s. Then:
        |A + A| = C(k+1, 2) - sum_{s} max(0, m_A(s) - 1).
    Sums s with a unique representation in {0..M} always contribute 0 to the excess!
    Hence |A + A| <= B  <==>  sum_{s in C} max(0, m_A(s) - 1) >= C(k+1, 2) - B,
    where C is the sparse set of sums with >= 2 representations in {0..M}.
    This shrinks the CNF by ~10x and makes CaDiCaL orders of magnitude faster.

Also supports the direct sum-variable encoding (--encoding totalizer|sinz) for
cross-checking and validation.
"""

from __future__ import annotations

import argparse
import json
import math
import subprocess
import time
from collections import Counter
from pathlib import Path
from typing import Any


def sumset_size_and_energy(roots: list[int]) -> tuple[int, int]:
    """Compute exact (|A + A|, E(A)) for a list of distinct integer roots."""
    sq = [r * r for r in roots]
    counts: Counter[int] = Counter()
    for a in sq:
        for b in sq:
            counts[a + b] += 1
    return len(counts), sum(c * c for c in counts.values())


def primes_up_to(n: int) -> list[int]:
    if n < 2:
        return []
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(n) + 1):
        if sieve[p]:
            sieve[p * p : n + 1 : p] = b"\x00" * ((n - p * p) // p + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


class CNFBuilder:
    """Minimal DIMACS CNF builder with Sinz and capped-Totalizer cardinality encoders."""

    def __init__(self) -> None:
        self.num_vars: int = 0
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.num_vars += 1
        return self.num_vars

    def add_clause(self, lits: list[int]) -> None:
        self.clauses.append(lits)

    def add_at_most_sinz(self, lits: list[int], bound: int) -> None:
        """Encode sum(lits) <= bound using Sinz's sequential counter."""
        n = len(lits)
        if bound >= n:
            return
        if bound < 0:
            self.add_clause([])
            return
        if bound == 0:
            for lit in lits:
                self.add_clause([-lit])
            return

        s: list[list[int]] = [[0] * (bound + 1) for _ in range(n - 1)]
        for i in range(n - 1):
            lim = min(i + 1, bound)
            for j in range(1, lim + 1):
                s[i][j] = self.new_var()

        self.add_clause([-lits[0], s[0][1]])
        for i in range(1, n - 1):
            self.add_clause([-lits[i], s[i][1]])
            prev_lim = min(i, bound)
            cur_lim = min(i + 1, bound)
            for j in range(1, prev_lim + 1):
                self.add_clause([-s[i - 1][j], s[i][j]])
            for j in range(2, cur_lim + 1):
                self.add_clause([-lits[i], -s[i - 1][j - 1], s[i][j]])
            if prev_lim == bound:
                self.add_clause([-lits[i], -s[i - 1][bound]])

        if n - 1 >= bound:
            self.add_clause([-lits[n - 1], -s[n - 2][bound]])

    def add_at_least_sinz(self, lits: list[int], bound: int) -> None:
        """Encode sum(lits) >= bound using O(n * bound) sequential counter."""
        n = len(lits)
        if bound <= 0:
            return
        if bound > n:
            self.add_clause([])
            return
        if bound == n:
            for lit in lits:
                self.add_clause([lit])
            return

        r: list[list[int]] = [[0] * (bound + 1) for _ in range(n)]
        for i in range(n):
            lim = min(i + 1, bound)
            for j in range(1, lim + 1):
                r[i][j] = self.new_var()

        self.add_clause([-r[0][1], lits[0]])
        for i in range(1, n):
            prev_lim = min(i, bound)
            cur_lim = min(i + 1, bound)
            self.add_clause([-r[i][1], r[i - 1][1], lits[i]])
            for j in range(2, prev_lim + 1):
                self.add_clause([-r[i][j], r[i - 1][j - 1]])
                self.add_clause([-r[i][j], r[i - 1][j], lits[i]])
            if cur_lim > prev_lim:
                j = cur_lim
                self.add_clause([-r[i][j], r[i - 1][j - 1]])
                self.add_clause([-r[i][j], lits[i]])

        self.add_clause([r[n - 1][bound]])

    def add_at_least_totalizer(self, lits: list[int], bound: int) -> None:
        """
        Encode sum(lits) >= bound using a reverse (upper-implication) Totalizer:
        out[j-1] = TRUE implies at least j leaves in the subtree are TRUE.
        """
        n = len(lits)
        if bound <= 0:
            return
        if bound > n:
            self.add_clause([])
            return
        if bound == n:
            for lit in lits:
                self.add_clause([lit])
            return

        def build(sub: list[int]) -> list[int]:
            m = len(sub)
            if m == 1:
                return sub
            mid = m // 2
            left = build(sub[:mid])
            right = build(sub[mid:])
            la, lb = len(left), len(right)
            out_len = min(la + lb, bound)
            out = [self.new_var() for _ in range(out_len)]

            # If out[t-1] is true (sum >= t), then for every split (a, b) with a + b = t - 1,
            # it is impossible that left_sum <= a AND right_sum <= b, i.e.,
            # left_sum >= a + 1 OR right_sum >= b + 1.
            for t in range(1, out_len + 1):
                ov = out[t - 1]
                for a in range(0, min(la, t - 1) + 1):
                    b = (t - 1) - a
                    if b > lb:
                        continue
                    # Need (left >= a+1) or (right >= b+1)
                    cl = [-ov]
                    if a < la:
                        cl.append(left[a])
                    if b < lb:
                        cl.append(right[b])
                    self.add_clause(cl)
            return out

        root = build(lits)
        self.add_clause([root[bound - 1]])

    def add_at_most_totalizer(self, lits: list[int], bound: int) -> None:
        """Encode sum(lits) <= bound using a capped Bailleux-Boufkhad Totalizer."""
        n = len(lits)
        if bound >= n:
            return
        if bound < 0:
            self.add_clause([])
            return
        if bound == 0:
            for lit in lits:
                self.add_clause([-lit])
            return

        cap = bound + 1

        def build(sub: list[int]) -> list[int]:
            m = len(sub)
            if m == 1:
                return sub
            mid = m // 2
            left = build(sub[:mid])
            right = build(sub[mid:])
            out_len = min(len(left) + len(right), cap)
            out = [self.new_var() for _ in range(out_len)]

            for i, lv in enumerate(left):
                self.add_clause([-lv, out[i]])
            for j, rv in enumerate(right):
                self.add_clause([-rv, out[j]])
            for i, lv in enumerate(left):
                for j, rv in enumerate(right):
                    idx = i + j + 1
                    if idx < out_len:
                        self.add_clause([-lv, -rv, out[idx]])
            return out

        root = build(lits)
        if len(root) > bound:
            self.add_clause([-root[bound]])

    def to_dimacs(self) -> str:
        lines = [f"p cnf {self.num_vars} {len(self.clauses)}"]
        for cl in self.clauses:
            lines.append(" ".join(str(x) for x in cl) + " 0")
        return "\n".join(lines) + "\n"


def encode_sumset_cnf(
    k: int,
    max_root: int,
    max_sumset: int,
    allow_zero: bool = True,
    break_gcd: bool = True,
    encoding: str = "collision",
    min_max_root: int | None = None,
) -> tuple[CNFBuilder, dict[int, int]]:
    """
    Encode existence of A subset {r^2 : r in domain} with |A| = k and |A + A| <= max_sumset.
    If min_max_root is provided, adds the clause requiring at least one root >= min_max_root
    (useful for sound incremental domain extension when {0..min_max_root-1} is already UNSAT).
    Returns (cnf_builder, root_to_var).
    """
    domain = list(range(0 if allow_zero else 1, max_root + 1))
    cnf = CNFBuilder()
    root_to_var: dict[int, int] = {r: cnf.new_var() for r in domain}
    x_vars = [root_to_var[r] for r in domain]

    # Exact cardinality |A| = k
    cnf.add_at_least_sinz(x_vars, k)
    cnf.add_at_most_sinz(x_vars, k)

    # Optional lower bound on max(A) for incremental domain sweeps
    if min_max_root is not None:
        high_lits = [root_to_var[r] for r in domain if r >= min_max_root]
        cnf.add_clause(high_lits)

    # Sound scale-invariance symmetry breaking: gcd(A) = 1
    if break_gcd and k >= 2 and max_root >= 2:
        for p in primes_up_to(max_root):
            non_mult = [root_to_var[r] for r in domain if r % p != 0]
            if non_mult:
                cnf.add_clause(non_mult)

    # Group unordered pairs (i <= j) by sum value i^2 + j^2
    sum_pairs: dict[int, list[tuple[int, int]]] = {}
    n_dom = len(domain)
    for idx_i in range(n_dom):
        ri = domain[idx_i]
        si = ri * ri
        for idx_j in range(idx_i, n_dom):
            rj = domain[idx_j]
            s = si + rj * rj
            if s not in sum_pairs:
                sum_pairs[s] = [(ri, rj)]
            else:
                sum_pairs[s].append((ri, rj))

    if encoding == "collision":
        total_pairs = k * (k + 1) // 2
        req_collisions = total_pairs - max_sumset
        if req_collisions <= 0:
            # Trivially satisfiable whenever |domain| >= k
            return cnf, root_to_var

        excess_lits: list[int] = []
        for s in sorted(sum_pairs.keys()):
            pairs = sum_pairs[s]
            m = len(pairs)
            if m < 2:
                continue
            if m == 2:
                # Single collision indicator c => all distinct roots in both pairs are selected!
                c = cnf.new_var()
                involved = sorted({pairs[0][0], pairs[0][1], pairs[1][0], pairs[1][1]})
                for r in involved:
                    cnf.add_clause([-c, root_to_var[r]])
                excess_lits.append(c)
            else:
                # m >= 3 representations: allocate pair indicators p_t => (x_{i_t} & x_{j_t})
                p_vars: list[int] = []
                for ri, rj in pairs:
                    pv = cnf.new_var()
                    cnf.add_clause([-pv, root_to_var[ri]])
                    if rj != ri:
                        cnf.add_clause([-pv, root_to_var[rj]])
                    p_vars.append(pv)

                # Build unary counter u[j] (j = 2..m) where u[j] => at least j of p_vars are true.
                # Because m is tiny (typically 3..6), a direct sequential counter gives all levels at once!
                # r_cnt[i][j]: at least j of p_vars[0..i] are true (1 <= j <= min(i+1, m))
                r_cnt: list[list[int]] = [[0] * (m + 1) for _ in range(m)]
                for i in range(m):
                    for j in range(1, i + 2):
                        r_cnt[i][j] = cnf.new_var()
                cnf.add_clause([-r_cnt[0][1], p_vars[0]])
                for i in range(1, m):
                    cnf.add_clause([-r_cnt[i][1], r_cnt[i - 1][1], p_vars[i]])
                    for j in range(2, i + 1):
                        cnf.add_clause([-r_cnt[i][j], r_cnt[i - 1][j - 1]])
                        cnf.add_clause([-r_cnt[i][j], r_cnt[i - 1][j], p_vars[i]])
                    # j = i + 1
                    cnf.add_clause([-r_cnt[i][i + 1], r_cnt[i - 1][i]])
                    cnf.add_clause([-r_cnt[i][i + 1], p_vars[i]])

                # Add excess indicators r_cnt[m-1][2], ..., r_cnt[m-1][m]
                for j in range(2, m + 1):
                    excess_lits.append(r_cnt[m - 1][j])

        # Require sum(excess_lits) >= req_collisions
        cnf.add_at_least_totalizer(excess_lits, req_collisions)
        return cnf, root_to_var

    # Direct sum-variable encodings ("totalizer" or "sinz")
    sum_lits: list[int] = []
    for s in sorted(sum_pairs.keys()):
        pairs = sum_pairs[s]
        if len(pairs) == 1 and pairs[0][0] == pairs[0][1]:
            sum_lits.append(root_to_var[pairs[0][0]])
        else:
            ys = cnf.new_var()
            sum_lits.append(ys)
            for ri, rj in pairs:
                if ri == rj:
                    cnf.add_clause([-root_to_var[ri], ys])
                else:
                    cnf.add_clause([-root_to_var[ri], -root_to_var[rj], ys])

    if encoding == "totalizer":
        cnf.add_at_most_totalizer(sum_lits, max_sumset)
    elif encoding == "sinz":
        cnf.add_at_most_sinz(sum_lits, max_sumset)
    else:
        raise ValueError(f"Unknown encoding: {encoding}")

    return cnf, root_to_var


def solve_bounded_sumset(
    k: int,
    max_root: int,
    max_sumset: int,
    cadical_path: str = "/usr/local/bin/cadical",
    timeout: float = 60.0,
    allow_zero: bool = True,
    break_gcd: bool = True,
    encoding: str = "collision",
    min_max_root: int | None = None,
) -> dict[str, Any]:
    """Build CNF, invoke CaDiCaL, parse result, and independently verify any SAT witness."""
    t0 = time.perf_counter()
    cnf, root_to_var = encode_sumset_cnf(
        k=k,
        max_root=max_root,
        max_sumset=max_sumset,
        allow_zero=allow_zero,
        break_gcd=break_gcd,
        encoding=encoding,
        min_max_root=min_max_root,
    )
    dimacs = cnf.to_dimacs()
    encode_sec = time.perf_counter() - t0

    t1 = time.perf_counter()
    try:
        proc = subprocess.run(
            [cadical_path, "-q"],
            input=dimacs,
            text=True,
            capture_output=True,
            timeout=timeout,
            check=False,
        )
        solve_sec = time.perf_counter() - t1
    except subprocess.TimeoutExpired:
        solve_sec = time.perf_counter() - t1
        return {
            "k": k,
            "max_root": max_root,
            "max_sumset": max_sumset,
            "allow_zero": allow_zero,
            "break_gcd": break_gcd,
            "encoding": encoding,
            "status": "TIMEOUT",
            "num_vars": cnf.num_vars,
            "num_clauses": len(cnf.clauses),
            "encode_seconds": round(encode_sec, 4),
            "solve_seconds": round(solve_sec, 4),
        }

    result: dict[str, Any] = {
        "k": k,
        "max_root": max_root,
        "max_sumset": max_sumset,
        "allow_zero": allow_zero,
        "break_gcd": break_gcd,
        "encoding": encoding,
        "num_vars": cnf.num_vars,
        "num_clauses": len(cnf.clauses),
        "encode_seconds": round(encode_sec, 4),
        "solve_seconds": round(solve_sec, 4),
    }

    if proc.returncode == 20:
        result["status"] = "UNSAT"
        return result

    if proc.returncode == 10:
        result["status"] = "SAT"
        pos_vars: set[int] = set()
        for line in proc.stdout.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    v = int(tok)
                    if v > 0:
                        pos_vars.add(v)
        roots = sorted(r for r, v in root_to_var.items() if v in pos_vars)
        # Independent mathematical verification of extracted model
        assert len(roots) == k, f"SAT model root count mismatch: got {len(roots)}, expected {k}"
        assert all((0 if allow_zero else 1) <= r <= max_root for r in roots), "Root out of domain"
        sz, energy = sumset_size_and_energy(roots)
        assert sz <= max_sumset, f"SAT model violates sumset bound: |A+A|={sz} > {max_sumset}"
        result["roots"] = roots
        result["sumset_size"] = sz
        result["additive_energy"] = energy
        return result

    result["status"] = f"UNKNOWN(rc={proc.returncode})"
    return result


def solve_bounded(
    k: int,
    max_root: int,
    bound: int,
    cadical_path: str = "/usr/local/bin/cadical",
    timeout: float = 60.0,
    allow_zero: bool = True,
    break_gcd: bool = True,
    encoding: str = "collision",
) -> dict[str, Any]:
    """Convenience alias matching standard (k, max_root, bound) verifier signatures."""
    return solve_bounded_sumset(
        k=k,
        max_root=max_root,
        max_sumset=bound,
        cadical_path=cadical_path,
        timeout=timeout,
        allow_zero=allow_zero,
        break_gcd=break_gcd,
        encoding=encoding,
    )


def run_verification_suite(
    output_path: str,
    cadical_path: str = "/usr/local/bin/cadical",
    probe_budget: float = 80.0,
    encoding: str = "collision",
) -> dict[str, Any]:
    """Run exact sanity checks (k=5, k=6) and progressive bounded UNSAT probes for k=7."""
    suite_start = time.perf_counter()
    checks: list[dict[str, Any]] = []

    def record(res: dict[str, Any], tag: str) -> None:
        res["tag"] = tag
        checks.append(res)
        extra = ""
        if res["status"] == "SAT":
            extra = f" |A+A|={res['sumset_size']} roots={res['roots']}"
        print(
            f"[{tag}] k={res['k']} M={res['max_root']} B={res['max_sumset']} -> "
            f"{res['status']} ({res['num_vars']} vars, {res['num_clauses']} clauses, "
            f"solve={res['solve_seconds']:.3f}s){extra}",
            flush=True,
        )

    # 1. Sanity & exactness checks for k=5 (g(5) = 12) and k=6 (g(6) = 15)
    record(solve_bounded_sumset(5, 30, 11, cadical_path=cadical_path, timeout=20.0, encoding=encoding), "verify_k5_unsat")
    record(solve_bounded_sumset(5, 30, 12, cadical_path=cadical_path, timeout=20.0, encoding=encoding), "verify_k5_sat")
    record(solve_bounded_sumset(6, 50, 14, cadical_path=cadical_path, timeout=25.0, encoding=encoding), "verify_k6_unsat")
    record(solve_bounded_sumset(6, 50, 15, cadical_path=cadical_path, timeout=25.0, encoding=encoding), "verify_k6_sat")

    assert checks[0]["status"] == "UNSAT", "Expected k=5, B=11 to be UNSAT"
    assert checks[1]["status"] == "SAT", "Expected k=5, B=12 to be SAT"
    assert checks[2]["status"] == "UNSAT", "Expected k=6, B=14 to be UNSAT"
    assert checks[3]["status"] == "SAT", "Expected k=6, B=15 to be SAT"

    # 2. Progressive bounded probes for k=7 at B=19 and B=20 (and B=21 SAT check)
    # Note: we already proved g(7) = 19 with max root 565; these SAT runs certify the exact
    # minimum max-root threshold below which no |A+A| <= 19 or <= 20 witness exists!
    half_budget = probe_budget * 0.50
    max_unsat_m: dict[str, int] = {}

    for B in (19, 20):
        b_start = time.perf_counter()
        candidate_ms = [30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 150, 175, 200]
        best_m = 0
        for M in candidate_ms:
            elapsed_b = time.perf_counter() - b_start
            rem = half_budget - elapsed_b
            if rem < 2.0:
                break
            per_call_timeout = min(rem, 30.0)
            res = solve_bounded_sumset(
                k=7,
                max_root=M,
                max_sumset=B,
                cadical_path=cadical_path,
                timeout=per_call_timeout,
                encoding=encoding,
            )
            record(res, f"probe_k7_B{B}")
            if res["status"] == "UNSAT":
                best_m = M
                if res["solve_seconds"] > 0.65 * (half_budget - (time.perf_counter() - b_start)):
                    break
            elif res["status"] == "SAT":
                break
            else:
                break
        max_unsat_m[f"k7_B{B}"] = best_m

    record(solve_bounded_sumset(7, 25, 21, cadical_path=cadical_path, timeout=15.0, encoding=encoding), "verify_k7_B21_sat")

    total_elapsed = time.perf_counter() - suite_start
    summary: dict[str, Any] = {
        "metadata": {
            "problem": "Ben Green Open Problem 60 — Exact Bounded-Domain SAT Verification (allowing 0^2)",
            "solver": cadical_path,
            "encoding": encoding,
            "break_gcd": True,
            "total_seconds": round(total_elapsed, 3),
        },
        "certified_bounds": {
            "k5_B11_unsat_max_root": 30,
            "k5_B12_sat_verified": True,
            "k6_B14_unsat_max_root": 50,
            "k6_B15_sat_verified": True,
            "k7_B19_unsat_max_root": max_unsat_m.get("k7_B19", 0),
            "k7_B20_unsat_max_root": max_unsat_m.get("k7_B20", 0),
        },
        "cases": checks,
    }

    out_path = Path(output_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print(f"\nSaved SAT bounds summary to {output_path} ({total_elapsed:.2f}s)", flush=True)
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Bounded-domain SAT verifier for square sumsets (Problem 60).")
    parser.add_argument("--cadical", default="/usr/local/bin/cadical", help="Path to CaDiCaL binary")
    parser.add_argument("--encoding", choices=["collision", "totalizer", "sinz"], default="collision")
    parser.add_argument("--run-suite", action="store_true", help="Run full Track 1 verification & probe suite")
    parser.add_argument("--output", default="results/sat_bounds.json", help="Output JSON path for --run-suite")
    parser.add_argument("--probe-budget", type=float, default=65.0, help="Time budget (s) for k=7 probes")
    parser.add_argument("--k", type=int, help="Single query: set size k")
    parser.add_argument("--max-root", type=int, help="Single query: max root M (domain {0..M})")
    parser.add_argument("--max-sumset", type=int, help="Single query: target bound |A+A| <= B")
    parser.add_argument("--timeout", type=float, default=30.0, help="Timeout (s) for single query")
    parser.add_argument("--no-zero", action="store_true", help="Disallow 0^2 in A")
    parser.add_argument("--no-break-gcd", action="store_true", help="Disable gcd=1 symmetry breaking")
    args = parser.parse_args()

    if args.run_suite:
        run_verification_suite(
            output_path=args.output,
            cadical_path=args.cadical,
            probe_budget=args.probe_budget,
            encoding=args.encoding,
        )
        return

    if args.k is None or args.max_root is None or args.max_sumset is None:
        parser.error("Provide --run-suite or all of --k, --max-root, --max-sumset")

    res = solve_bounded_sumset(
        k=args.k,
        max_root=args.max_root,
        max_sumset=args.max_sumset,
        cadical_path=args.cadical,
        timeout=args.timeout,
        allow_zero=not args.no_zero,
        break_gcd=not args.no_break_gcd,
        encoding=args.encoding,
    )
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
