#!/usr/bin/env python3
"""
Verifier and CLI wrapper for Track 1 (Small-k Extremal Frontier) of
Ben Green's Open Problem 60: minimize |A + A| over k distinct squares
A = {x_1^2, ..., x_k^2} subset N (allowing 0^2).

Provides:
  1. Exact pure-Python helpers `sumset_size(roots)` and `additive_energy(roots)`.
  2. Independent verification and formatted summary reporting for
     `results/small_k_results.json`.
  3. Optional compilation and execution wrapper (`--run`) for the C++20 + OpenMP
     search engine `src/square_sumset_search.cpp`.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any


def sumset_size(roots: list[int]) -> int:
    """Return exact |A + A| where A = {x^2 : x in roots}."""
    sq = [x * x for x in roots]
    sums: set[int] = set()
    n = len(sq)
    for i in range(n):
        si = sq[i]
        for j in range(i, n):
            sums.add(si + sq[j])
    return len(sums)


def additive_energy(roots: list[int]) -> int:
    """Return exact additive energy E(A) = sum_n r_{A+A}(n)^2 where A = {x^2 : x in roots}."""
    sq = [x * x for x in roots]
    counts: Counter[int] = Counter()
    for a in sq:
        for b in sq:
            counts[a + b] += 1
    return sum(c * c for c in counts.values())


def proven_lower_bound(k: int) -> int:
    """Return the proven exact lower bound on g(k) (allowing 0^2)."""
    exact = {1: 1, 2: 3, 3: 5, 4: 8, 5: 12, 6: 15}
    return exact.get(k, 3 * k - 2)


def verify_results_file(results_path: Path) -> list[dict[str, Any]]:
    """Load and independently verify every record in a Track 1 results JSON file."""
    with results_path.open("r", encoding="utf-8") as f:
        data = json.load(f)

    records = data.get("records", [])
    if not records:
        raise ValueError(f"No records found in {results_path}")

    verified: list[dict[str, Any]] = []
    for rec in records:
        k = int(rec["k"])
        roots = [int(x) for x in rec["roots"]]
        if len(roots) != k:
            raise ValueError(f"k={k}: expected {k} roots, got {len(roots)}")
        if len(set(roots)) != k:
            raise ValueError(f"k={k}: duplicate roots in {roots}")
        if any(r < 0 for r in roots):
            raise ValueError(f"k={k}: negative root in {roots}")

        sz = sumset_size(roots)
        en = additive_energy(roots)
        lb = proven_lower_bound(k)
        consec_sz = sumset_size(list(range(1, k + 1)))
        alpha = math.log(sz) / math.log(k)

        if sz != int(rec["sumset_size"]):
            raise ValueError(f"k={k}: sumset_size mismatch (file={rec['sumset_size']}, actual={sz})")
        if en != int(rec["additive_energy"]):
            raise ValueError(f"k={k}: additive_energy mismatch (file={rec['additive_energy']}, actual={en})")
        if sz < lb:
            raise ValueError(f"k={k}: sumset_size {sz} violates proven lower bound {lb}!")

        verified.append(
            {
                "k": k,
                "lb": lb,
                "consec": consec_sz,
                "sumset_size": sz,
                "additive_energy": en,
                "exponent": alpha,
                "method": rec.get("method", "unknown"),
                "roots": roots,
            }
        )
    return verified


def print_table(rows: list[dict[str, Any]]) -> None:
    header = (
        f"{'k':>3} | {'LB':>4} | {'Consec':>6} | {'|A+A|':>6} | "
        f"{'E(A)':>7} | {'log|A+A|/log k':>14} | {'Method':>22} | Roots (sqrt(A))"
    )
    print(header)
    print("-" * len(header) + "-" * 24)
    for row in rows:
        roots_str = str(row["roots"])
        if len(roots_str) > 46:
            roots_str = roots_str[:43] + "..."
        print(
            f"{row['k']:>3} | {row['lb']:>4} | {row['consec']:>6} | {row['sumset_size']:>6} | "
            f"{row['additive_energy']:>7} | {row['exponent']:>14.4f} | {row['method']:>22} | {roots_str}"
        )


def compile_and_run_cpp(
    repo_root: Path,
    results_path: Path,
    threads: int = 3,
    sa_seconds: float = 60.0,
    track_m_max: int = 3000,
    quick: bool = False,
) -> None:
    """Compile src/square_sumset_search.cpp with strict flags and execute it."""
    src_path = repo_root / "src" / "square_sumset_search.cpp"
    bin_dir = repo_root / "bin"
    bin_dir.mkdir(parents=True, exist_ok=True)
    bin_path = bin_dir / "square_sumset_search"

    compile_cmd = [
        "g++",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-O3",
        "-std=c++20",
        "-fopenmp",
        str(src_path),
        "-o",
        str(bin_path),
    ]
    subprocess.run(compile_cmd, check=True)

    run_cmd = [
        str(bin_path),
        "--threads",
        str(threads),
        "--output",
        str(results_path),
    ]
    if quick:
        run_cmd.append("--quick")
    else:
        run_cmd.extend(["--sa-seconds", str(sa_seconds), "--track-m-max", str(track_m_max)])

    env = os.environ.copy()
    env["OMP_NUM_THREADS"] = str(threads)
    subprocess.run(run_cmd, check=True, env=env)


def main() -> int:
    parser = argparse.ArgumentParser(description="Verifier & wrapper for Ben Green Problem 60 small-k frontier.")
    parser.add_argument(
        "--results",
        default="results/small_k_results.json",
        help="Path to small-k results JSON to verify and display",
    )
    parser.add_argument("--run", action="store_true", help="Compile and run C++20 search before verifying")
    parser.add_argument("--quick", action="store_true", help="Use fast --quick settings when --run is passed")
    parser.add_argument("--threads", type=int, default=3, help="OpenMP thread cap (default: 3)")
    parser.add_argument("--sa-seconds", type=float, default=60.0, help="SA/Tabu budget in seconds")
    parser.add_argument("--track-m-max", type=int, default=3000, help="Max m for congruent-number 3-AP search")
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent
    results_path = Path(args.results)
    if not results_path.is_absolute():
        results_path = repo_root / results_path

    if args.run:
        compile_and_run_cpp(
            repo_root=repo_root,
            results_path=results_path,
            threads=args.threads,
            sa_seconds=args.sa_seconds,
            track_m_max=args.track_m_max,
            quick=args.quick,
        )

    if results_path.exists():
        rows = verify_results_file(results_path)
        print_table(rows)
        print(f"\nVerified {len(rows)} records in {results_path} (exact |A+A|, E(A), distinctness, and lower bounds).")
        return 0

    print(f"Results file not found at {results_path}. Run with --run to generate it.", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
