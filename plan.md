# Implementation Plan: Tackling Ben Green's Open Problem 60 (Sumsets of Squares)

## Goal Description

Ben Green's Open Problem 60 asks whether an absolute constant $c > 0$ exists such that every finite set of squares $A \subset \mathbb{N}$ ($|A| \ge 2$) satisfies $|A + A| \ge |A|^{1+c}$. As established in [deep-research-result.md](deep-research-result.md), a direct unconditional asymptotic proof faces a hard $\exp(c\sqrt{\log |A|})$ barrier under Freiman + 1D-AP slicing and requires resolving uniform Jacobian-rank bounds to make Shkredov–Solymosi's conditional $|A|^{4/3}$ bound unconditional.

This plan lays out a concrete, verifiable **4-track computational + theoretical research program** tailored to our WSL Debian environment (8 CPU cores, 3.8 GiB RAM, `g++` 14.2.0, `cadical`, `python3` 3.13.5, `pdflatex`):

```mermaid
flowchart LR
    R["deep-research-result.md\n(Literature & g(2..6) Proofs)"] --> T1["Track 1: Exact Small-k Frontier\nC++20 Search + CaDiCaL SAT"]
    R --> T2["Track 2: Large-k Scaling\nGaussian / Modular / Track Constructions"]
    R --> T3["Track 3: Solymosi Route\n4D Hilbert Cube Search (C++20)"]
    T1 --> T4["Track 4: Synthesis & Formal Output\nREADME + AMS LaTeX + Optional Lean 4"]
    T2 --> T4
    T3 --> T4
```

---

## User Review Required

> [!IMPORTANT]
> **Lean 4 Installation Choice:** `elan`/`lean`/`lake` are not currently installed in WSL Debian, and WSL has **3.8 GiB RAM** (3.2 GiB free). Installing Lean 4 + Mathlib4 (even with prebuilt `.olean` caches via `lake exe cache get`) can hit memory pressure during elaboration. Please confirm whether you want:
> - **Option A (Recommended):** Skip Lean 4 for now; focus first on Tracks 1–3 (C++20, CaDiCaL SAT, Python) + AMS LaTeX (`pdflatex`), and add a lightweight Lean 4 project only if needed later.
> - **Option B:** Install `elan` + Lean 4 in WSL and formalize `Opn.green_60` plus finite witness proofs ($g(3)\le 5, \dots, g(8)\le 26$ and $g(4)=8$).

> [!NOTE]
> **Zero-Dependency Runtime:** Python 3.13 in WSL currently has only the standard library (`numpy`/`sympy`/`pysat` are not installed). All heavy kernels in this plan use standalone **C++20 + OpenMP (`g++ -O3 -march=native -fopenmp`)** and direct DIMACS CNF piped to **`/usr/local/bin/cadical`**, keeping dependencies minimal and memory well under 3 GiB.

---

## Open Questions

1. **Primary priority across the 4 tracks:** Should we execute all 4 tracks sequentially (starting with Track 1 small-$k$ frontier, then Track 2 large-$k$ constructions, then Track 3 4D Hilbert cubes, then Track 4 LaTeX write-up), or prioritize **Track 3 (4D Hilbert cube hunt)** or **Track 1 (exact $g(7)$)** first?
2. **Search time budget:** For the C++20 OpenMP searches (Tracks 1 & 3), is a default budget of **1–5 minutes per run** good, or would you like long-running overnight searches prepared?

---

## Proposed Changes

### Workspace Structure (`ben-green-open-problem-60/`)

```text
ben-green-open-problem-60/
├── README.md                        # [MODIFY] Updated chronology, frontier table, build/run docs
├── deep-research-result.md          # Existing verified research report
├── plan.md                          # Committed copy of this implementation plan
├── Makefile                         # [NEW] One-command C++20 builds, benchmarks, tests, LaTeX PDF
├── src/
│   ├── square_sumset_search.cpp     # [NEW] Track 1: OpenMP SA/tabu + parallel congruent-number track search
│   ├── sat_small_sumset.py          # [NEW] Track 1: DIMACS CNF encoder + CaDiCaL driver for exact bounded g(k)
│   ├── benchmark_constructions.py   # [NEW] Track 2: Consecutive, mod-24/30/210, Gaussian-integer & track scaling
│   └── hilbert_cube_search.cpp      # [NEW] Track 3: OpenMP 3D->4D Hilbert cube of squares search
├── tests/
│   └── test_verifiers.py            # [NEW] Automated verification of all witnesses, bounds, and SAT checks
├── results/
│   └── .gitkeep                     # [NEW] CSV/JSON outputs from benchmarks and searches
└── paper/
    └── green60_squares_sumsets.tex  # [NEW] Track 4: AMS LaTeX manuscript following ../latex_guideline.md
```

---

### Track 1: Exact Small-$k$ Extremal Frontier ($g(k)$ for $k \le 24$)

Goal: Close the gap $19 \le g(7) \le 21$, tighten $22 \le g(8) \le 26$, and compute strong upper bounds + bounded-domain UNSAT certificates for $k = 7 \dots 24$.

#### [NEW] `src/square_sumset_search.cpp`
- Standalone C++20 + OpenMP binary (`g++ -O3 -std=c++20 -march=native -fopenmp`).
- Implements two complementary search modes:
  1. **Fast incremental Simulated Annealing / Tabu Search:** Maintains a hash-count table of pairwise sums $x_i^2 + x_j^2$ so each single-element swap evaluates $\Delta |A+A|$ in $O(k)$ time (instead of $O(k^2)$ in the current Python prototype), supporting $10^7+$ swaps/sec across 8 threads.
  2. **Parallel Congruent-Number Track Builder:** Enumerates 3-APs of squares $\{a^2, b^2, c^2\}$ grouped by common difference $d = b^2 - a^2 = c^2 - b^2$ (using the classical parametrization $d = m n (m^2 - n^2) \cdot s^2$), then greedily/combinatorially combines parallel tracks sharing step $d$ (the exact structure behind our $g(6)=15$ and $g(8)\le 26$ witnesses).
- Outputs JSON/CSV records with exact roots, $|A+A|$, additive energy $E(A)$, and implied exponent $\alpha(k) = \frac{\log |A+A|}{\log k}$.

#### [NEW] `src/sat_small_sumset.py`
- Pure Python DIMACS CNF generator invoking `/usr/local/bin/cadical` for bounded-domain exact lower bounds:
  - Given $k$, target bound $B$, and root domain $D \subseteq \{0, 1, \dots, M\}$, encodes selection variables $x_r \in \{0,1\}$ ($\sum x_r = k$ via sequential counter cardinality encoding) and sum variables $y_s$ ($x_i \land x_j \implies y_{i^2 + j^2}$) with $\sum y_s \le B$.
  - Used to:
    1. Mechanically verify exact bounded UNSAT for $g(5) > 11$, $g(6) > 14$, and probe whether any $k=7$ subset with roots $\le M$ achieves $|A+A| \le 20$ (or $k=8$ achieves $\le 25$).
    2. Validate the SAT encoding by confirming `SAT` at $B = g(k)$ and verifying the extracted model independently.

#### [MODIFY] `explore_squares.py`
- Keep as a lightweight pure-Python verifier/wrapper that invokes the compiled C++ binary and prints the summary table (fixing the unused `additive_energy` helper and inaccurate docstring flagged in the audit).

---

### Track 2: Large-$k$ Constructions & Scaling Benchmark ($k = 10 \dots 10{,}000$)

Goal: Systematically measure $|A+A|$, additive energy $E(A)$, the Landau-normalized ratio $|A+A| \sqrt{\log k} / k^2$, and the empirical exponent $\alpha(k) = \frac{\log |A+A|}{\log k}$ across four distinct algebraic families.

#### [NEW] `src/benchmark_constructions.py`
- Implements and benchmarks four families of square sets:
  1. **Consecutive squares:** $\{1^2, 2^2, \dots, k^2\}$.
  2. **Modularly sieved squares:** Roots coprime to $6$ ($x^2 \equiv 1 \pmod{24}$), coprime to $30$, and coprime to $210$.
  3. **Gaussian-integer / high-$r_2(N)$ sets:** Factor products of primes $p \equiv 1 \pmod 4$ in $\mathbb{Z}[i]$ to generate integers $N$ with maximal representation count $r_2(N) = 2^{t-1}$, and assemble $A$ from squares participating in dense collision clusters $x^2 + y^2 = N$ (plus multi-modulus unions).
  4. **Multi-track congruent-number grids:** Unions of parallel 3-APs of squares sharing a highly composite congruent-number step $d$.
- Writes reproducible benchmark tables to `results/constructions_scaling.csv`.

---

### Track 3: Solymosi's Hilbert Cube Route (4D Hilbert Cubes of Squares)

Goal: Search for a reduced **4-dimensional Hilbert cube** of squares $H(b_0; b_1, b_2, b_3, b_4) \subset \mathcal{S}$ (16 distinct squares) — an open problem directly linked to Problem 60 via Solymosi's $c = 1/(2^{d-1}-1)$ theorem.

#### [NEW] `src/hilbert_cube_search.cpp`
- Standalone C++20 + OpenMP binary (`g++ -O3 -std=c++20 -march=native -fopenmp`).
- Mathematical reduction:
  - A 4D Hilbert cube $H(b_0; b_1, b_2, b_3, b_4)$ is the union of two **3D Hilbert cubes** $H(b_0; b_1, b_2, b_3)$ and $H(b_0 + b_4; b_1, b_2, b_3)$ with identical step triple $(b_1, b_2, b_3)$ (ordered $0 < b_1 < b_2 < b_3$).
  - Step 1: Enumerate all 2D cubes (4-tuples $a^2, a^2+b_1, a^2+b_2, a^2+b_1+b_2$) via divisor enumeration of $b_1 = (u-v)(u+v)$ or fast square-difference hashing up to max root $R$.
  - Step 2: Match pairs of 2D cubes sharing $(b_1, b_2)$ to form 3D Hilbert cubes $H(b_0; b_1, b_2, b_3)$ (keeping memory bounded under 2 GiB via sharding by $(b_1, b_2) \bmod S$).
  - Step 3: Detect any collision on $(b_1, b_2, b_3)$ among distinct $b_0$ — immediately outputting any reduced 4D Hilbert cube of squares, or certifying a new exhaustive/structured search bound if none exist in the scanned box.

---

### Track 4: Documentation, AMS LaTeX Manuscript, & Build Automation

#### [MODIFY] `README.md`
- Update mathematical context with the verified literature chronology (Bourgain/Chang 2001–2004, Schoen 2011, Sanders 2012/2013 $\exp(\Omega((\log |A|)^{1/6 - o(1)}))$, Cilleruelo–Granville 2007, Shkredov–Solymosi 2021 conditional $|A|^{4/3}$), the exact small-$k$ frontier ($g(2..6)=3,5,8,12,15$; $g(k) \ge 3k-2$ for $k \ge 7$), and quick-start `make` commands.

#### [NEW] `Makefile`
- Targets: `all`, `search`, `sat-verify`, `benchmark`, `hilbert`, `test`, `paper`, `clean`.

#### [NEW] `paper/green60_squares_sumsets.tex`
- Strictly follows [../latex_guideline.md](../latex_guideline.md) (`\documentclass[11pt,reqno]{amsart}`, `\numberwithin{equation}{section}`, $\le 150$-word abstract, zero AI meta-commentary, explicit proofs with `\begin{proof}...\end{proof}`).
- Contains:
  1. Complete self-contained proofs of $g(5) = 12$, $g(6) = 15$, and Theorem $g(k) \ge 3k - 2$ for all $k \ge 7$.
  2. Best small-$k$ records and bounded SAT verification results from Track 1.
  3. Large-$k$ construction scaling results from Track 2 and 4D Hilbert cube search bounds from Track 3.
- Compiled cleanly with `pdflatex` with zero undefined references or warnings.

#### [NEW] `tests/test_verifiers.py`
- Independent pure-Python verification suite checking every reported witness set, every SAT model, every 3D/4D Hilbert cube candidate (verifying exact `isqrt(x)**2 == x` and all $2^d$ vertices distinct), and the block-partition inequality for $g(k) \ge 3k - 2$.

---

## Verification Plan

### Automated Tests
1. **Build all C++20 targets cleanly with warnings enabled:**
   ```bash
   wsl -d Debian -- sh -c "cd ~/math-conjecture/ben-green-open-problem-60 && make all"
   ```
   (Compiled with `-Wall -Wextra -Werror -O3 -std=c++20 -fopenmp`.)
2. **Run independent Python verification suite:**
   ```bash
   wsl -d Debian -- sh -c "cd ~/math-conjecture/ben-green-open-problem-60 && python3 -m unittest discover -s tests -v"
   ```
   Verifies:
   - Exact $|A+A|$ and squareness for every witness $k = 3 \dots 20$.
   - SAT encoder sanity checks: `SAT` at $k=5, B=12$ and `UNSAT` at $k=5, B=11$ (and $k=6, B=14$ vs $15$) on bounded domains via `/usr/local/bin/cadical`.
   - Hilbert cube verifier checks all discovered 3D cubes (and any 4D cube) satisfy exact squareness and distinctness of all $2^d$ vertices.
3. **Compile AMS LaTeX paper:**
   ```bash
   wsl -d Debian -- sh -c "cd ~/math-conjecture/ben-green-open-problem-60/paper && pdflatex -interaction=nonstopmode green60_squares_sumsets.tex && pdflatex -interaction=nonstopmode green60_squares_sumsets.tex"
   ```
   Verify exit code 0, PDF produced, and no undefined citations/references.
4. **Git hygiene check:**
   Verify `git status` and commit each logical milestone cleanly on branch `main`.

### Manual Verification
- Inspect `results/constructions_scaling.csv` and the compiled `paper/green60_squares_sumsets.pdf` to check mathematical clarity, table formatting, and whether any new $g(7)$ or $g(8)$ improvements or 4D Hilbert cube candidates merit deeper follow-up runs.
