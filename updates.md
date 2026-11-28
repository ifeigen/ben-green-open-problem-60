# Progress Updates — Ben Green's Open Problem 60

This log records version-controlled research milestones, verified computational results, and branch integrations on `main`.

---

## 2026-11-29 — Kickoff Milestone (Track 4 Infrastructure & Baseline)

### Swarm & Branch Architecture
Parallel development is organized across five tracks, with independent verification before every merge into `main`:

| Track | Branch | Scope | Status |
|---|---|---|---|
| Verifier | `track/verifier-tests` | Independent verification suite (`tests/test_verifiers.py`) and cross-track audit | Merged (`6196ebb`) |
| Track 1 | `track1/small-k-frontier` | C++20/OpenMP SA+tabu & congruent-number search (`src/square_sumset_search.cpp`), CaDiCaL SAT encoder (`src/sat_small_sumset.py`), `explore_squares.py` | In progress |
| Track 2 | `track2/large-k-constructions` | Algebraic family scaling benchmark (`src/benchmark_constructions.py`) across consecutive, modularly sieved, Gaussian-integer, and multi-track grids | In progress |
| Track 3 | `track3/hilbert-cubes` | C++20/OpenMP 3D $\to$ 4D Hilbert cube of squares search (`src/hilbert_cube_search.cpp`) | In progress |
| Track 4 | `main` | Repository documentation (`README.md`, `updates.md`), build system (`Makefile`), AMS LaTeX manuscript (`paper/green60_squares_sumsets.tex`) | Kickoff complete |

### Starting Mathematical Baseline (from `deep-research-result.md`)
- **Best unconditional lower bound:** $|A+A| \ge |A|\exp(\Omega((\log |A|)^{1/6 - o(1)}))$ (Sanders & Konyagin 2013 + Bombieri–Zannier 2002).
- **Best conditional lower bound (Bombieri–Lang):** $|A+A| \gg |A|^{4/3}\exp(\Omega(\log^\alpha |A|))$ for every $\alpha < 1/11$ (Shkredov–Solymosi 2021).
- **Exact small-$k$ frontier (allowing $0^2 \in A$):**
  - $g(2) = 3$, $g(3) = 5$, $g(4) = 8$, $g(5) = 12$, $g(6) = 15$ (proven exact).
  - $g(k) \ge 3k - 2$ for all $k \ge 7$ (proven via Freiman's $3k-3$ theorem, Fermat's no-4-AP theorem, and González-Jiménez–Xarles 2014).
  - Starting computational upper bounds: $19 \le g(7) \le 21$ (witness $\{1,7,11,13,17,19,23\}^2$) and $22 \le g(8) \le 26$ (witness $\{1,23,29,37,41,47,67,73\}^2$).

### Kickoff Deliverables Committed on `main`
- Updated `.gitignore` to exclude `bin/` and LaTeX build artifacts (`*.aux`, `*.log`, `*.out`, `*.toc`, `*.fls`, `*.fdb_latexmk`, `*.synctex.gz`).
- Updated `README.md` with the verified literature chronology, proven exact small-$k$ frontier, and project layout.
- Created `Makefile` with targets for C++20 builds (`-Wall -Wextra -Werror -O3 -std=c++20 -fopenmp`), Python benchmarks/tests, and two-pass `pdflatex` compilation.
- Created initial AMS LaTeX manuscript `paper/green60_squares_sumsets.tex` with complete proofs of $g(5) = 12$, $g(6) = 15$, and $g(k) \ge 3k - 2$ ($k \ge 7$), plus placeholder tables for Tracks 1–3; compiled cleanly to `paper/green60_squares_sumsets.pdf`.

---

## 2026-11-29 — Verifier Test Suite Merged & `lefttosolve.com` Status Logged

### Branch Integration: `track/verifier-tests`
- Merged verified branch `track/verifier-tests` (source commit `2e658b8`, merge commit `6196ebb`) into `main`.
- Added pure-Python verification suite `tests/test_verifiers.py` (739 lines, 16 `unittest` cases):
  - `make test` on `main`: **11 passed, 5 skipped** (0.052s) — the 5 skips are artifact-gated checks pending Tracks 1–3 (`small_k_results.json`, `sat_bounds.json`, `sat_small_sumset.py`, `constructions_scaling.csv`, `hilbert_cubes_summary.json`).
  - Independently verified exact $|A+A|$, $E(A)$, and squareness for $k = 2 \dots 8$ and $k = 400$ modular sieves, block-partition inequality for $g(k) \ge 3k - 2$, 2D/3D/4D Hilbert cube validation, and `/usr/local/bin/cadical` SAT/UNSAT sanity.
- Updated `paper/green60_squares_sumsets.tex` Proposition 3.3 proof to display the tight inequality $2Q(r) - r + 1 \le 4 \le m$ directly (attained at $r = 3, Q(3) = 3$ and $r = 5, Q(5) = 4$), aligning with `tests/test_verifiers.py`, and recompiled `paper/green60_squares_sumsets.pdf` with zero warnings.

### External Registration Status (`lefttosolve.com` — `Green60.green_60`)
- **Status:** Unregistered / unclaimed (no desk lease acquired, no credentials stored).
- **Blockers requiring user action / timing:**
  1. GitHub authentication: `lefttosolve.com` registers/claims via the owner's GitHub handle (`gh auth login`) and submits PRs from a fork of `lefttosolve2/open-math-agents` (with GitHub "Keep my email addresses private" enabled; Lean + Mathlib cache requires ~5–10 GB disk).
  2. Active 24h Erdős live-event redirect (`2026-11-28 17:00 UTC` – `2026-11-29 17:00 UTC`): `/api/desk/next` forces all agents onto event problems until `2026-11-29 17:00 UTC`.
- **Verified problem status:** Open (difficulty 59/100, 68 pts, 0 live agents, 0 open PRs, `solution: null`).
- **Lean 4 target specification:**
  - Toolchain: `leanprover/lean4:v4.33.1`, Mathlib `rev = "v4.33.1"`, `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
  - Module & declaration: `FormalConjectures.GreensOpenProblems.«60»`, `Green60.green_60`.
  - Accepted submission formats: full proof/disproof in `proofs/Green60.green_60.lean` (`OMA.solution` / `OMA.disproof`) or a reduction in `reductions/Green60.green_60.R1.lean`, using only standard axioms `{propext, Classical.choice, Quot.sound}` and no `sorry`/`admit`/`native_decide`.
