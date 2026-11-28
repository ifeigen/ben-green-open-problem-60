"""Independent pure-Python verification suite for Ben Green's Open Problem 60.

Uses only the Python standard library to independently verify:
1. Exact |A+A|, additive energy E(A), and squareness of witness sets
   (baseline k=2..8 from deep-research-result.md, plus results/small_k_results.json
   and results/sat_bounds.json when present).
2. The arithmetic block-partition proof of g(5)=12, g(6)=15, and g(k) >= 3k-2 (k >= 7).
3. Exact 2D/3D/4D Hilbert cube validation (every 2^d vertex is an exact square via
   math.isqrt and all 2^d vertices are distinct), plus results/hilbert_cubes_summary.json.
4. Track 2 scaling CSV consistency (results/constructions_scaling.csv when present).
5. CaDiCaL SAT solver sanity checks and src/sat_small_sumset.py verification when present.
"""

from __future__ import annotations

import csv
import importlib.util
import json
import math
import os
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from typing import Any, Iterable, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
RESULTS_DIR = REPO_ROOT / "results"
SRC_DIR = REPO_ROOT / "src"
CADICAL_BIN = Path("/usr/local/bin/cadical")


# ---------------------------------------------------------------------------
# Core independent mathematical primitives
# ---------------------------------------------------------------------------


def is_exact_square(n: int) -> bool:
    """Return True iff n is a non-negative integer and an exact perfect square."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 0:
        return False
    r = math.isqrt(n)
    return r * r == n


def validate_square_set(values: Sequence[int], *, are_roots: bool = True) -> list[int]:
    """Validate distinctness and squareness, returning sorted squares."""
    if not isinstance(values, (list, tuple)):
        raise ValueError(f"Expected sequence of ints, got {type(values).__name__}")
    squares: list[int] = []
    for v in values:
        if not isinstance(v, int) or isinstance(v, bool) or v < 0:
            raise ValueError(f"Invalid non-negative integer element: {v!r}")
        if are_roots:
            squares.append(v * v)
        else:
            if not is_exact_square(v):
                raise ValueError(f"Element {v} is not an exact perfect square")
            squares.append(v)
    if len(set(squares)) != len(squares):
        raise ValueError("Duplicate squares detected in witness set")
    return sorted(squares)


def exact_sumset_size(squares: Sequence[int]) -> int:
    """Return exact |A + A| for a sequence of distinct squares A."""
    sq = sorted(squares)
    n = len(sq)
    sums: set[int] = set()
    for i in range(n):
        si = sq[i]
        for j in range(i, n):
            sums.add(si + sq[j])
    return len(sums)


def exact_additive_energy(squares: Sequence[int]) -> int:
    """Return exact E(A) = sum_s r_{A+A}(s)^2 over ordered pairs (a, b) in A x A."""
    sq = sorted(squares)
    n = len(sq)
    counts: Counter[int] = Counter()
    for i in range(n):
        si = sq[i]
        counts[si + si] += 1
        for j in range(i + 1, n):
            counts[si + sq[j]] += 2
    return sum(c * c for c in counts.values())


def proven_lower_bound(k: int) -> int:
    """Return proven lower bound on g(k) (allowing 0^2 in A)."""
    exact_small = {1: 1, 2: 3, 3: 5, 4: 8, 5: 12, 6: 15}
    if k in exact_small:
        return exact_small[k]
    if k >= 7:
        return 3 * k - 2
    raise ValueError(f"k must be >= 1, got {k}")


def count_squares_in_ap(length: int, step: int, start: int = 1) -> int:
    """Count exact perfect squares in {start + j*step : 0 <= j < length}."""
    return sum(1 for j in range(length) if is_exact_square(start + j * step))


def verify_hilbert_cube(
    b0: int,
    steps: Sequence[int],
    *,
    require_positive: bool = False,
) -> tuple[bool, str, list[int]]:
    """Verify a reduced d-dimensional Hilbert cube of squares H(b0; b1, ..., bd).

    Checks:
      - d = len(steps) >= 1
      - b0 >= 0 (or b0 > 0 if require_positive)
      - every step b_i is a strictly positive integer
      - every 2^d subset sum b0 + sum_{i in I} b_i is an exact square via math.isqrt
      - all 2^d vertices are distinct (reduced Hilbert cube)

    Returns (ok, message, sorted_roots).
    """
    if not isinstance(b0, int) or isinstance(b0, bool):
        return False, f"b0 is not an int: {b0!r}", []
    if require_positive and b0 <= 0:
        return False, f"b0 must be > 0 when require_positive=True, got {b0}", []
    if b0 < 0:
        return False, f"b0 must be >= 0, got {b0}", []

    if not isinstance(steps, (list, tuple)) or len(steps) < 1:
        return False, "steps must be a non-empty sequence of positive integers", []
    for idx, s in enumerate(steps):
        if not isinstance(s, int) or isinstance(s, bool) or s <= 0:
            return False, f"step[{idx}] must be positive int, got {s!r}", []

    d = len(steps)
    vertices: list[int] = []
    for mask in range(1 << d):
        val = b0
        for bit in range(d):
            if (mask >> bit) & 1:
                val += steps[bit]
        if require_positive and val <= 0:
            return False, f"vertex {val} (mask={mask}) is not strictly positive", []
        if not is_exact_square(val):
            return False, f"vertex {val} (mask={mask}) is not an exact square", []
        vertices.append(val)

    if len(set(vertices)) != (1 << d):
        return (
            False,
            f"vertices are not all distinct: {len(set(vertices))} unique out of {1 << d}",
            [],
        )

    roots = sorted(math.isqrt(v) for v in vertices)
    return True, "ok", roots


def _extract_records(data: Any) -> list[dict[str, Any]]:
    """Flexibly extract a list of record dicts from Track 1 JSON schemas."""
    if isinstance(data, list):
        return [r for r in data if isinstance(r, dict)]
    if isinstance(data, dict):
        for key in ("records", "results", "witnesses", "best_by_k", "bounds", "cases"):
            val = data.get(key)
            if isinstance(val, list):
                return [r for r in val if isinstance(r, dict)]
            if isinstance(val, dict):
                out = []
                for k_str, rec in val.items():
                    if isinstance(rec, dict):
                        item = dict(rec)
                        if "k" not in item and str(k_str).isdigit():
                            item["k"] = int(k_str)
                        out.append(item)
                if out:
                    return out
        # Fallback: top-level mapping from integer strings "3", "4", ...
        out = []
        for k_str, rec in data.items():
            if isinstance(rec, dict) and str(k_str).isdigit():
                item = dict(rec)
                item.setdefault("k", int(k_str))
                out.append(item)
        return out
    return []


def _extract_cube_entries(obj: Any) -> list[dict[str, Any]]:
    """Recursively collect Hilbert cube candidate dicts from Track 3 JSON."""
    cubes: list[dict[str, Any]] = []
    if isinstance(obj, dict):
        has_base = any(k in obj for k in ("b0", "base", "a0"))
        has_steps = any(k in obj for k in ("steps", "b", "diffs", "generators")) or (
            "b1" in obj and "b2" in obj
        )
        if has_base and has_steps:
            cubes.append(obj)
        else:
            for v in obj.values():
                cubes.extend(_extract_cube_entries(v))
    elif isinstance(obj, list):
        for item in obj:
            cubes.extend(_extract_cube_entries(item))
    return cubes


def _parse_cube_dict(entry: dict[str, Any]) -> tuple[int, list[int]]:
    """Parse (b0, steps) from a Hilbert cube dict."""
    if "b0" in entry:
        b0 = int(entry["b0"])
    elif "base" in entry:
        b0 = int(entry["base"])
    else:
        b0 = int(entry["a0"])

    for key in ("steps", "b", "diffs", "generators"):
        if key in entry and isinstance(entry[key], list):
            return b0, [int(x) for x in entry[key]]

    steps: list[int] = []
    idx = 1
    while f"b{idx}" in entry:
        steps.append(int(entry[f"b{idx}"]))
        idx += 1
    return b0, steps


# ---------------------------------------------------------------------------
# 1. Known Small-k Witnesses & Baselines (deep-research-result.md)
# ---------------------------------------------------------------------------


class TestKnownSmallKWitnesses(unittest.TestCase):
    """Independently verify all baseline witnesses from deep-research-result.md."""

    KNOWN_WITNESSES: list[tuple[int, int, list[int]]] = [
        (2, 3, [0, 1]),
        (2, 3, [1, 2]),
        (3, 5, [1, 5, 7]),
        (4, 8, [7, 13, 17, 23]),
        (5, 12, [1, 7, 11, 13, 17]),
        (6, 15, [1, 23, 29, 37, 41, 47]),
        (7, 21, [1, 7, 11, 13, 17, 19, 23]),
        (8, 26, [1, 23, 29, 37, 41, 47, 67, 73]),
        (8, 26, [1, 11, 23, 29, 31, 37, 41, 47]),
    ]

    def test_known_witnesses_exact_sumset_and_energy(self) -> None:
        for k, expected_sumset, roots in self.KNOWN_WITNESSES:
            with self.subTest(k=k, roots=roots):
                self.assertEqual(len(roots), k)
                squares = validate_square_set(roots, are_roots=True)
                self.assertEqual(len(squares), k)
                sz = exact_sumset_size(squares)
                energy = exact_additive_energy(squares)
                self.assertEqual(sz, expected_sumset)
                self.assertGreaterEqual(sz, proven_lower_bound(k))
                # Cauchy-Schwarz: E(A) * |A+A| >= |A|^4
                self.assertGreaterEqual(energy * sz, k**4)
                # Trivial energy bounds: 2k^2 - k <= E(A) <= k^3
                self.assertGreaterEqual(energy, 2 * k * k - k)
                self.assertLessEqual(energy, k**3)

    def test_k3_exact_energy_value(self) -> None:
        # {1, 25, 49}: sums are 2(1), 26(2), 50(3), 74(2), 98(1) -> E = 1+4+9+4+1 = 19
        squares = validate_square_set([1, 5, 7], are_roots=True)
        self.assertEqual(exact_additive_energy(squares), 19)

    def test_k6_gap_structure(self) -> None:
        # {1, 23, 29, 37, 41, 47}^2 = {1^2, 29^2, 41^2} + {0, 528}
        lhs = set(validate_square_set([1, 23, 29, 37, 41, 47], are_roots=True))
        rhs = {a + b for a in (1**2, 29**2, 41**2) for b in (0, 528)}
        self.assertEqual(lhs, rhs)
        self.assertEqual(exact_sumset_size(sorted(lhs)), 15)

    def test_consecutive_squares_baseline_table(self) -> None:
        expected = {3: 6, 4: 10, 5: 15, 6: 21, 7: 27, 8: 34}
        for k, exp_sz in expected.items():
            sq = validate_square_set(list(range(1, k + 1)), are_roots=True)
            self.assertEqual(exact_sumset_size(sq), exp_sz)

    def test_modular_sieve_k400_report_numbers(self) -> None:
        # deep-research-result.md Section 4: at k=400, consecutive -> 51420,
        # gcd(x,6)=1 -> 46729, gcd(x,30)=1 -> 44164
        k = 400
        consec = [x * x for x in range(1, k + 1)]
        self.assertEqual(exact_sumset_size(consec), 51420)

        def first_coprime(m: int, count: int) -> list[int]:
            out: list[int] = []
            x = 1
            while len(out) < count:
                if math.gcd(x, m) == 1:
                    out.append(x * x)
                x += 1
            return out

        self.assertEqual(exact_sumset_size(first_coprime(6, k)), 46729)
        self.assertEqual(exact_sumset_size(first_coprime(30, k)), 44164)


# ---------------------------------------------------------------------------
# 2. Block-Partition Proof Check for g(5)=12, g(6)=15, g(k) >= 3k-2 (k >= 7)
# ---------------------------------------------------------------------------


class TestBlockPartitionProof(unittest.TestCase):
    """Verify the arithmetic inequalities underlying g(5)=12, g(6)=15, g(k)>=3k-2."""

    def test_q_24_1_exact_values_and_small_k_bounds(self) -> None:
        q24 = [count_squares_in_ap(N, step=24, start=1) for N in range(53)]
        # Exact values used for g(5)=12 and g(6)=15 via Gonzalez-Jimenez & Xarles
        self.assertEqual(q24[7], 4)   # Q(7) = 4 < 5 => g(5) >= 12
        self.assertEqual(q24[9], 5)   # Q(9) = 5 < 6 => g(6) >= 15
        self.assertEqual(q24[13], 6)  # Q(13) = 6 used as block length

        # Direct check for 7 <= k <= 26 (13 <= 2k - 1 <= 51)
        for k in range(7, 27):
            N = 2 * k - 1
            self.assertLess(
                q24[N],
                k,
                f"Expected Q({N}; 24, 1) < {k}, got {q24[N]}",
            )

    def test_q5_witness_span_5(self) -> None:
        # Q(5) = 4 is attained by {7, 13, 17, 23}^2 in step-120 AP of length 5
        squares = [r * r for r in (7, 13, 17, 23)]
        self.assertEqual(squares, [49, 169, 289, 529])
        ap = [49 + 120 * j for j in range(5)]
        self.assertTrue(set(squares).issubset(set(ap)))
        self.assertEqual(count_squares_in_ap(5, step=120, start=49), 4)

    def test_block_partition_inequality_all_k_ge_27(self) -> None:
        # Exact Q(r) for 0 <= r <= 13 (Gonzalez-Jimenez & Xarles arXiv:1301.5122):
        # Q(0..5) = [0, 1, 2, 3, 3, 4], Q(r) = Q(r; 24, 1) for 6 <= r <= 13.
        q24 = [count_squares_in_ap(N, step=24, start=1) for N in range(14)]
        Q = [0, 1, 2, 3, 3, 4] + q24[6:14]
        self.assertEqual(Q[13], 6)
        # Verify exact values explicitly:
        self.assertEqual(Q, [0, 1, 2, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 6])

        # For N = 2k - 1 = 13m + r (m >= 4, 0 <= r <= 12):
        # Subadditivity gives Q(N) <= m*Q(13) + Q(r) = 6m + Q(r).
        # We need 2*Q(N) <= 2k - 2 = 13m + r - 1, i.e.,
        #   12m + 2*Q(r) <= 13m + r - 1  <==>  2*Q(r) - r + 1 <= m.
        margins = [2 * Q[r] - r + 1 for r in range(13)]
        self.assertEqual(max(margins), 4)
        for r in range(13):
            self.assertLessEqual(
                2 * Q[r] - r + 1,
                4,
                f"Block-partition inequality failed at remainder r={r}",
            )

        # Spot-check concrete odd N = 2k - 1 from k = 27 up to k = 500
        for k in range(27, 501):
            N = 2 * k - 1
            m, r = divmod(N, 13)
            self.assertGreaterEqual(m, 4)
            upper_q = m * Q[13] + Q[r]
            self.assertLess(
                upper_q,
                k,
                f"Block-partition bound failed for k={k} (N={N}, m={m}, r={r})",
            )


# ---------------------------------------------------------------------------
# 3. Exact 2D/3D/4D Hilbert Cube Validator & Track 3 Artifact Check
# ---------------------------------------------------------------------------


class TestHilbertCubeValidator(unittest.TestCase):
    """Test exact Hilbert cube validation and Track 3 summary artifact if present."""

    def test_valid_3d_hilbert_cubes_of_squares(self) -> None:
        # Smallest strictly positive 3D Hilbert cube of squares:
        # 100 + {0,2400} + {0,4389} + {0,8736} -> {10,50,67,83,94,106,115,125}^2
        ok, msg, roots = verify_hilbert_cube(
            100, [2400, 4389, 8736], require_positive=True
        )
        self.assertTrue(ok, msg)
        self.assertEqual(roots, [10, 50, 67, 83, 94, 106, 115, 125])

        ok2, msg2, roots2 = verify_hilbert_cube(
            2116, [5280, 9765, 12768], require_positive=True
        )
        self.assertTrue(ok2, msg2)
        self.assertEqual(len(roots2), 8)

    def test_invalid_hilbert_cubes_rejected(self) -> None:
        # Non-square vertex
        ok, _, _ = verify_hilbert_cube(100, [2400, 4389, 8737])
        self.assertFalse(ok)

        # Duplicate vertex (non-reduced: b1 + b2 == b3)
        ok, _, _ = verify_hilbert_cube(0, [1, 3, 4])
        self.assertFalse(ok)

        # Non-positive step
        ok, _, _ = verify_hilbert_cube(100, [0, 2400, 4389])
        self.assertFalse(ok)
        ok, _, _ = verify_hilbert_cube(100, [-2400, 4389, 8736])
        self.assertFalse(ok)

        # Zero base rejected when require_positive=True (valid 2D cube with 0^2: 0, 9, 16, 25)
        ok_allow_zero, _, roots0 = verify_hilbert_cube(0, [9, 16], require_positive=False)
        self.assertTrue(ok_allow_zero)
        self.assertEqual(roots0, [0, 3, 4, 5])
        ok_pos, _, _ = verify_hilbert_cube(0, [9, 16], require_positive=True)
        self.assertFalse(ok_pos)

    def test_track3_hilbert_summary_artifact_if_present(self) -> None:
        summary_path = RESULTS_DIR / "hilbert_cubes_summary.json"
        if not summary_path.exists():
            self.skipTest(f"{summary_path.name} not yet present")

        data = json.loads(summary_path.read_text(encoding="utf-8"))
        self.assertIsInstance(data, dict)

        # Verify all reported cube samples/candidates (2D, 3D, or 4D)
        cube_entries = _extract_cube_entries(data)
        self.assertGreater(
            len(cube_entries),
            0,
            "hilbert_cubes_summary.json must include at least one concrete sample cube",
        )
        for idx, entry in enumerate(cube_entries):
            b0, steps = _parse_cube_dict(entry)
            with self.subTest(cube_index=idx, b0=b0, steps=steps):
                req_pos = bool(entry.get("strictly_positive", False))
                ok, msg, roots = verify_hilbert_cube(b0, steps, require_positive=req_pos)
                self.assertTrue(ok, f"Invalid Hilbert cube #{idx}: {msg}")
                if "dimension" in entry:
                    self.assertEqual(len(steps), int(entry["dimension"]))
                if "roots" in entry and isinstance(entry["roots"], list):
                    self.assertEqual(sorted(int(r) for r in entry["roots"]), roots)
                if "vertices" in entry and isinstance(entry["vertices"], list):
                    self.assertEqual(
                        sorted(int(v) for v in entry["vertices"]),
                        [r * r for r in roots],
                    )


# ---------------------------------------------------------------------------
# 4. Track 1 Artifact Verifier (small_k_results.json & sat_bounds.json)
# ---------------------------------------------------------------------------


class TestTrack1Artifacts(unittest.TestCase):
    """Verify Track 1 JSON artifacts when present."""

    KNOWN_UPPER_BOUNDS = {3: 5, 4: 8, 5: 12, 6: 15, 7: 21, 8: 26}

    def test_small_k_results_if_present(self) -> None:
        path = RESULTS_DIR / "small_k_results.json"
        if not path.exists():
            self.skipTest(f"{path.name} not yet present")

        data = json.loads(path.read_text(encoding="utf-8"))
        records = _extract_records(data)
        self.assertGreater(len(records), 0, "small_k_results.json contains no records")

        seen_k: set[int] = set()
        for rec in records:
            if "roots" in rec:
                squares = validate_square_set(rec["roots"], are_roots=True)
            elif "squares" in rec:
                squares = validate_square_set(rec["squares"], are_roots=False)
            else:
                continue

            k = int(rec.get("k", len(squares)))
            seen_k.add(k)
            with self.subTest(k=k):
                self.assertEqual(len(squares), k)
                sz = exact_sumset_size(squares)
                energy = exact_additive_energy(squares)

                # Check reported sumset size
                for sz_key in ("sumset_size", "sumset", "size_A_plus_A", "A_plus_A"):
                    if sz_key in rec and rec[sz_key] is not None:
                        self.assertEqual(int(rec[sz_key]), sz)

                # Check reported energy
                for e_key in ("additive_energy", "energy", "E_A", "E"):
                    if e_key in rec and rec[e_key] is not None:
                        self.assertEqual(int(rec[e_key]), energy)

                # Check reported exponent log|A+A|/log(k)
                if k >= 2:
                    expected_alpha = math.log(sz) / math.log(k)
                    for a_key in ("alpha", "exponent", "log_ratio"):
                        if a_key in rec and rec[a_key] is not None:
                            self.assertAlmostEqual(
                                float(rec[a_key]), expected_alpha, places=5
                            )

                # Proven lower bound & no regression vs deep-research-result.md
                self.assertGreaterEqual(sz, proven_lower_bound(k))
                if k in self.KNOWN_UPPER_BOUNDS:
                    self.assertLessEqual(sz, self.KNOWN_UPPER_BOUNDS[k])

        self.assertTrue(
            set(range(3, 9)).issubset(seen_k),
            f"Expected k=3..8 in small_k_results.json, found {sorted(seen_k)}",
        )

    def test_sat_bounds_if_present(self) -> None:
        path = RESULTS_DIR / "sat_bounds.json"
        if not path.exists():
            self.skipTest(f"{path.name} not yet present")

        data = json.loads(path.read_text(encoding="utf-8"))
        records = _extract_records(data)
        self.assertGreater(len(records), 0, "sat_bounds.json contains no records")

        known_witness_max_root = {
            3: (5, 7),
            4: (8, 23),
            5: (12, 17),
            6: (15, 47),
            7: (21, 23),
            8: (26, 47),
        }

        for idx, rec in enumerate(records):
            status = str(rec.get("status", rec.get("result", ""))).upper()
            k = rec.get("k")
            bound = rec.get("B", rec.get("bound", rec.get("max_sumset")))
            max_root = rec.get("M", rec.get("max_root"))
            if k is None or bound is None or status not in ("SAT", "UNSAT"):
                continue
            k = int(k)
            bound = int(bound)
            with self.subTest(idx=idx, k=k, B=bound, M=max_root, status=status):
                if status == "SAT":
                    self.assertGreaterEqual(bound, proven_lower_bound(k))
                    roots = rec.get("roots", rec.get("witness"))
                    if isinstance(roots, list):
                        sq = validate_square_set(roots, are_roots=True)
                        self.assertEqual(len(sq), k)
                        if max_root is not None:
                            self.assertLessEqual(max(roots), int(max_root))
                        self.assertLessEqual(exact_sumset_size(sq), bound)
                elif status == "UNSAT" and max_root is not None:
                    # Must not contradict a known witness inside [0, M]
                    if k in known_witness_max_root:
                        w_sumset, w_max_r = known_witness_max_root[k]
                        if int(max_root) >= w_max_r and bound >= w_sumset:
                            self.fail(
                                f"Contradictory UNSAT for k={k}, M={max_root}, B={bound}: "
                                f"known witness achieves |A+A|={w_sumset} with max root {w_max_r}"
                            )


# ---------------------------------------------------------------------------
# 5. Track 2 Scaling CSV Verifier (results/constructions_scaling.csv)
# ---------------------------------------------------------------------------


class TestTrack2Artifacts(unittest.TestCase):
    """Verify Track 2 scaling CSV outputs when present."""

    def test_constructions_scaling_csv_if_present(self) -> None:
        csv_path = RESULTS_DIR / "constructions_scaling.csv"
        if not csv_path.exists():
            self.skipTest(f"{csv_path.name} not yet present")

        with csv_path.open("r", encoding="utf-8", newline="") as f:
            reader = csv.DictReader(f)
            rows = list(reader)

        self.assertGreater(len(rows), 0, "constructions_scaling.csv is empty")
        families: set[str] = set()

        for row_idx, row in enumerate(rows):
            norm = {k.strip().lower(): (v.strip() if v is not None else "") for k, v in row.items()}
            family = norm.get("family", norm.get("construction", ""))
            k_val = int(norm["k"])
            sz_key = next(
                (key for key in ("sumset_size", "sumset", "a_plus_a", "|a+a|") if key in norm and norm[key]),
                None,
            )
            self.assertIsNotNone(sz_key, f"Row {row_idx} missing sumset size column: {norm}")
            sz = int(norm[sz_key])  # type: ignore[index]
            families.add(family)

            with self.subTest(row=row_idx, family=family, k=k_val):
                self.assertGreaterEqual(k_val, 2)
                self.assertGreaterEqual(sz, proven_lower_bound(k_val))
                self.assertLessEqual(sz, k_val * (k_val + 1) // 2)

                # Verify Landau-normalized ratio |A+A|*sqrt(log k)/k^2
                expected_landau = sz * math.sqrt(math.log(k_val)) / (k_val * k_val)
                for l_key in ("landau_ratio", "landau_norm", "landau", "normalized_ratio"):
                    if l_key in norm and norm[l_key]:
                        self.assertAlmostEqual(
                            float(norm[l_key]), expected_landau, places=4
                        )

                # Verify alpha(k) = log(|A+A|) / log(k)
                expected_alpha = math.log(sz) / math.log(k_val)
                for a_key in ("alpha", "alpha_k", "exponent"):
                    if a_key in norm and norm[a_key]:
                        self.assertAlmostEqual(
                            float(norm[a_key]), expected_alpha, places=4
                        )

                # Verify energy bounds when E(A) is provided
                for e_key in ("energy", "additive_energy", "e_a", "e"):
                    if e_key in norm and norm[e_key] and norm[e_key].lower() not in ("na", "nan", "none", "null"):
                        energy = int(float(norm[e_key]))
                        self.assertGreaterEqual(energy * sz, k_val**4)
                        self.assertGreaterEqual(energy, 2 * k_val * k_val - k_val)
                        self.assertLessEqual(energy, k_val**3)

                # Exact cross-check for consecutive squares at small k <= 100
                if "consecutive" in family.lower() and k_val <= 100:
                    sq = [x * x for x in range(1, k_val + 1)]
                    self.assertEqual(sz, exact_sumset_size(sq))

        self.assertGreaterEqual(
            len(families),
            4,
            f"Expected at least 4 construction families, found {sorted(families)}",
        )


# ---------------------------------------------------------------------------
# 6. CaDiCaL SAT Solver & src/sat_small_sumset.py Sanity Verifier
# ---------------------------------------------------------------------------


class TestSatSanity(unittest.TestCase):
    """Verify CaDiCaL binary and src/sat_small_sumset.py when present."""

    def test_cadical_binary_sat_and_unsat(self) -> None:
        if not CADICAL_BIN.exists():
            self.skipTest(f"{CADICAL_BIN} not found")

        with tempfile.TemporaryDirectory() as tmpdir:
            sat_cnf = Path(tmpdir) / "sat.cnf"
            sat_cnf.write_text("p cnf 2 2\n1 2 0\n-1 2 0\n", encoding="utf-8")
            proc_sat = subprocess.run(
                [str(CADICAL_BIN), "-q", str(sat_cnf)],
                capture_output=True,
                text=True,
                timeout=15,
            )
            self.assertEqual(proc_sat.returncode, 10, f"Expected SAT (10), got {proc_sat.returncode}")

            unsat_cnf = Path(tmpdir) / "unsat.cnf"
            unsat_cnf.write_text("p cnf 1 2\n1 0\n-1 0\n", encoding="utf-8")
            proc_unsat = subprocess.run(
                [str(CADICAL_BIN), "-q", str(unsat_cnf)],
                capture_output=True,
                text=True,
                timeout=15,
            )
            self.assertEqual(proc_unsat.returncode, 20, f"Expected UNSAT (20), got {proc_unsat.returncode}")

    def test_sat_small_sumset_module_if_present(self) -> None:
        sat_script = SRC_DIR / "sat_small_sumset.py"
        if not sat_script.exists():
            self.skipTest(f"{sat_script.name} not yet present")
        if not CADICAL_BIN.exists():
            self.skipTest(f"{CADICAL_BIN} not found")

        # Verify syntax/import cleanliness first
        spec = importlib.util.spec_from_file_location("sat_small_sumset", sat_script)
        self.assertIsNotNone(spec)
        assert spec is not None and spec.loader is not None
        mod = importlib.util.module_from_spec(spec)
        sys.modules["sat_small_sumset"] = mod
        spec.loader.exec_module(mod)

        # Look for a clean callable solver entrypoint, falling back to CLI --help check
        solve_fn = None
        for name in ("solve_bounded", "solve_instance", "check_bound", "solve"):
            cand = getattr(mod, name, None)
            if callable(cand):
                solve_fn = cand
                break

        if solve_fn is not None:
            # Try standard signature (k, M, B) or keyword args
            try:
                res_sat = solve_fn(k=5, max_root=17, bound=12)
                res_unsat = solve_fn(k=5, max_root=17, bound=11)
            except TypeError:
                try:
                    res_sat = solve_fn(5, 17, 12)
                    res_unsat = solve_fn(5, 17, 11)
                except TypeError:
                    res_sat = None
                    res_unsat = None

            if res_sat is not None and res_unsat is not None:
                def _status_and_roots(res: Any) -> tuple[str, list[int] | None]:
                    if isinstance(res, dict):
                        st = str(res.get("status", res.get("result", ""))).upper()
                        if not st and "sat" in res:
                            st = "SAT" if res["sat"] else "UNSAT"
                        return st, res.get("roots", res.get("witness"))
                    if isinstance(res, tuple) and len(res) >= 2:
                        first, second = res[0], res[1]
                        if isinstance(first, bool):
                            return ("SAT" if first else "UNSAT"), second
                        return str(first).upper(), second
                    return str(res).upper(), None

                st_sat, roots_sat = _status_and_roots(res_sat)
                st_unsat, _ = _status_and_roots(res_unsat)
                self.assertEqual(st_sat, "SAT")
                self.assertEqual(st_unsat, "UNSAT")
                if isinstance(roots_sat, list):
                    sq = validate_square_set(roots_sat, are_roots=True)
                    self.assertEqual(len(sq), 5)
                    self.assertLessEqual(max(roots_sat), 17)
                    self.assertLessEqual(exact_sumset_size(sq), 12)
                return

        # Fallback: verify CLI executes cleanly with --help
        proc = subprocess.run(
            [sys.executable, str(sat_script), "--help"],
            capture_output=True,
            text=True,
            timeout=15,
        )
        self.assertEqual(proc.returncode, 0, f"sat_small_sumset.py --help failed: {proc.stderr}")


if __name__ == "__main__":
    unittest.main()
