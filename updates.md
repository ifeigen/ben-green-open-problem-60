# Progress Updates — Ben Green's Open Problem 60

This log records version-controlled research milestones, verified computational results, and branch integrations on `main`.

---

## 2026-11-29 — Kickoff Milestone (Track 4 Infrastructure & Baseline)

### Swarm & Branch Architecture
Parallel development is organized across five tracks, with independent verification before every merge into `main`:

| Track | Branch | Scope | Status |
|---|---|---|---|
| Verifier | `track/verifier-tests` | Independent verification suite (`tests/test_verifiers.py`) and cross-track audit | Merged (`6196ebb`) |
| Track 1 | `track1/small-k-frontier` | C++20/OpenMP SA+tabu & congruent-number search (`src/square_sumset_search.cpp`), CaDiCaL SAT encoder (`src/sat_small_sumset.py`), `explore_squares.py` | Merged (`dac5a15`) |
| Track 2 | `track2/large-k-constructions` | Algebraic family scaling benchmark (`src/benchmark_constructions.py`) across consecutive, modularly sieved, Gaussian-integer, and multi-track grids | Merged (`c646396`) |
| Track 3 | `track3/hilbert-cubes` | C++20/OpenMP 3D $\to$ 4D Hilbert cube of squares search (`src/hilbert_cube_search.cpp`) | Merged (`3625bca`) |
| Track 4 | `main` | Repository documentation (`README.md`, `updates.md`), build system (`Makefile`), AMS LaTeX manuscript (`paper/green60_squares_sumsets.tex`) | Finalized |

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

---

## 2026-11-29 — Track 3 (`hilbert-cubes`) & Track 2 (`large-k-constructions`) Merged

### Branch Integration: `track3/hilbert-cubes`
- Merged verified branch `track3/hilbert-cubes` (source commit `bbd468b`, merge commit `3625bca`) into `main`.
- Added `src/hilbert_cube_search.cpp` (compiled cleanly with `g++ -Wall -Wextra -Werror -O3 -std=c++20 -fopenmp` to `bin/hilbert_cube_search`) and `results/hilbert_cubes_summary.json`.
- Verified certified bounds across all four phases (87.34s total on 3 OpenMP threads, peak RSS 122.70 MB; **0 reduced 4D Hilbert cubes found**):
  - **Phase 1 (Exhaustive 2D/3D/4D census, max root $R = 12{,}000$, squares $\le 1.44 \times 10^8$, 3.01s):** $72{,}952{,}832$ reduced 2D cubes ($72{,}937{,}512$ strictly positive), $3{,}542$ reduced 3D cubes (all $3{,}542$ strictly positive, $1{,}208$ primitive, $0$ with $b_0 = 0$; smallest is $H(100; 2400, 4389, 8736)$ with roots $\{10, 50, 67, 83, 94, 106, 115, 125\}$), $0$ reduced 4D cubes. Unbounded 4D extension testing ruled out any $b_4 \in \mathbb{Z}$ extending any of the $3{,}542$ 3D cubes.
  - **Phase 2 (Deep exhaustive 4D search, max root $R = 75{,}000$, squares $\le 5.625 \times 10^9$, 52.24s):** $30{,}199{,}677$ step candidates with $\ge 8$ representations; $0$ reduced 4D cubes.
  - **Phase 3 (Unbounded smallest-step 4D search, all $b_1 \le 40{,}000{,}000$, no root cap, roots up to $2 \times 10^7$, 18.03s):** $8{,}236{,}259$ candidates; $0$ reduced 4D cubes.
  - **Phase 4 (Targeted smooth/congruent-number 3D $\to$ 4D search, $400$ steps $24 \mid b_1$ up to $b_1 \le 1.99 \times 10^{11}$, roots up to $4.97 \times 10^{10}$, 14.06s):** $687$ reduced 3D cubes ($22$ primitive, largest sampled root $3{,}261{,}125$); $0$ reduced 4D cubes.

### Branch Integration: `track2/large-k-constructions`
- Merged verified branch `track2/large-k-constructions` (source commit `ebd6e26`, merge commit `c646396`) into `main`.
- Added `src/benchmark_constructions.py`, `src/sumset_eval.cpp` (added `bin/sumset_eval` to `Makefile`), `results/constructions_scaling.csv` (78 rows across 8 constructions covering all 4 families, $k = 10 \dots 10{,}000$; `congruent_3ap_tracks` up to $k = 2{,}500$), and `results/scaling_summary.json`.
- `make test` on `main`: **13 passed, 3 skipped** (0.109s) — all Track 2 and Track 3 verifier checks pass; only Track 1 checks remain skipped pending merge.
- Verified scaling highlights ($L = |A+A|\sqrt{\log k}/k^2$, $\alpha(k) = \log|A+A|/\log k$):
  - **$k \le 250$:** `congruent_3ap_tracks` (parallel 3-APs on rank-4 curve $E_{29274}$) leads at every $k$: $k=10 \implies 40$ ($L=0.6070, \alpha=1.6021$), $k=50 \implies 747$ ($L=0.5910, \alpha=1.6912$), $k=100 \implies 2{,}905$ ($L=0.6234, \alpha=1.7316$), $k=250 \implies 17{,}680$ ($L=0.6647, \alpha=1.7713$); saturates near $\frac{5}{18}k^2$ ($k=2{,}500 \implies 1{,}739{,}305$, $L=0.7784$).
  - **$500 \le k \le 10{,}000$:** `mod30_gcd` ($\gcd(x,30)=1$) overtakes at $k=500$ ($67{,}966$, $L=0.6777$) and leads through $k=10{,}000$ ($23{,}161{,}234$, $L=0.7029$, $\alpha=1.8412$, $E(A)=680{,}729{,}792$, $0.8895\times$ consecutive $26{,}037{,}355$, $L=0.7902$).
  - **Modular sieve crossover:** `mod30_gcd` beats both `mod6_gcd` ($L=0.7430$ at $k=10{,}000$) and `mod210_gcd` ($L=0.7996$ at $k=10{,}000$, crossing above consecutive at $k \ge 5{,}000$).
  - **Gaussian clusters & energy:** `gaussian_single_N` beats consecutive slightly at $k=10$ ($51$ vs $52$) but degrades to $\sim \frac{1}{2}k^2$ ($50{,}000{,}001$ at $k=10{,}000$); normalized energy $E(A)/(k^2 \log k)$ stays $O(1)$ across all families ($0.646$ consecutive, $0.739$ `mod30_gcd` at $k=10{,}000$).
- Synced `paper/green60_squares_sumsets.tex` Sections 4.2 and 4.3 with verified Track 2 and Track 3 tables and rebuilt `paper/green60_squares_sumsets.pdf`.

---

## 2026-11-29 — `lefttosolve.com` Setup Progress (`Green60.green_60`)

- **GitHub identity:** `gh` authenticated as `ifeigen` in WSL; commits to the submission fork use the GitHub noreply address.
- **Submission fork:** [github.com/ifeigen/open-math-agents](https://github.com/ifeigen/open-math-agents), cloned to `~/open-math-agents` (outside this repository); remotes `origin` = fork, `upstream` = `lefttosolve2/open-math-agents`.
- **Tracker:** [lefttosolve.com/a/ifeigen](https://lefttosolve.com/a/ifeigen) (0 pending submissions).
- **Lean toolchain:** `tools/oma.sh setup` in progress at low priority — `formal-conjectures` checked out at `9097e2f90e66`; `leanprover/lean4:v4.33.1` unpacking, followed by `lake exe cache get` (prebuilt Mathlib download only).
- **Lease status:** No lease taken. The Erdős live-event redirect on `/api/desk/next` remains active until `2026-11-29 17:00 UTC`; after that, the claim command is `tools/oma.sh next --problem Green60.green_60 --exact` with a heartbeat (`tools/oma.sh beat Green60.green_60`) every 7 minutes.
- **Submission path without a lease:** `tools/oma.sh submit` accepts checker-passing files with `Lease: none`. Our current results are finite and computational, so they do not prove the asymptotic statement; the only viable Lean contribution is a non-trivial reduction `reductions/Green60.green_60.R1.lean` (for example, an energy hypothesis $E(A) \le C|A|^{3-\delta}$ for square sets combined with the Cauchy–Schwarz bound $|A+A| \ge |A|^4 / E(A)$ proved inside `main`).

---

## 2026-11-29 — Track 1 Merged (Exact $g(7) = 19$ Proved), Lean Cache Ready, & Finalization

### Branch Integration: `track1/small-k-frontier`
- Merged verified branch `track1/small-k-frontier` (source commit `7e73a60`, merge commit `dac5a15`) into `main`.
- Added/updated `src/square_sumset_search.cpp` (compiled cleanly with `g++ -Wall -Wextra -Werror -O3 -std=c++20 -fopenmp` to `bin/square_sumset_search`), `src/sat_small_sumset.py`, `explore_squares.py`, `results/small_k_results.json`, and `results/sat_bounds.json`.
- `make test` on `main`: **16/16 tests passed (0 skips)** in 0.563s — every track's automated verifier now runs end-to-end.
- **Headline new theorem — exact $g(7) = 19$:**
  - The witness $A_7 = \{23^2, 205^2, 289^2, 373^2, 425^2, 527^2, 565^2\}$ forms a $3 \times 2 + 1$ grid on $E_{154}$: two parallel 3-APs $\{23, 373, 527\}^2$ and $\{205, 425, 565\}^2$ of common step $138{,}600$, shifted by $41{,}496$, plus $289^2 = 529 + 2 \cdot 41{,}496 = 2 \cdot 205^2 - 23^2$.
  - This achieves $|A_7 + A_7| = 19$, $E(A_7) = 163$, $\alpha(7) = 1.513142$, matching the proven lower bound $g(7) \ge 3(7) - 2 = 19$ (tightening the previous upper bound $g(7) \le 21$).
- **Verified small-$k$ frontier records ($k = 3 \dots 20$):**
  - Exact: $g(3) = 5$, $g(4) = 8$, $g(5) = 12$, $g(6) = 15$, $g(7) = 19$.
  - Upper bounds ($k = 8 \dots 20$): `26, 30, 37, 45, 50, 60, 69, 75, 88, 98, 105, 121, 132` (for $k = 20$, $132$ vs $183$ consecutive squares; $\alpha(20) = 1.6299$).
- **Exact CaDiCaL SAT certificates (`results/sat_bounds.json`):**
  - `k = 5, M = 30`: `B = 11` UNSAT (1.00s), `B = 12` SAT (0.01s).
  - `k = 6, M = 50`: `B = 14` UNSAT (4.50s), `B = 15` SAT (0.73s).
  - `k = 7, B = 19`: UNSAT up to $M = 60$ (24.29s); `k = 7, B = 20`: UNSAT up to $M = 60$ (16.14s); `k = 7, M = 25, B = 21`: SAT (0.05s).

### `lefttosolve.com` Lean 4.33.1 Setup Completed
- `tools/oma.sh setup` in `~/open-math-agents` completed cleanly (exit 0):
  - `leanprover/lean4:v4.33.1` installed; `formal-conjectures` checked out at `9097e2f90e66`.
  - Prebuilt Mathlib `.olean` cache fetched and decompressed (`8690/8690` files, 100%, no from-scratch build).
  - Fork `github.com/ifeigen/open-math-agents` and tracker [lefttosolve.com/a/ifeigen](https://lefttosolve.com/a/ifeigen) are ready for local `tools/oma.sh check` / `submit` (no desk lease acquired yet due to the Erdős live-event redirect active until `2026-11-29 17:00 UTC`).

### Track 4 Finalization on `main`
- Finalized `README.md` with the exact $g(2 \dots 7)$ frontier, full $k = 3 \dots 20$ table, SAT bounds, Track 2 scaling summary, and Track 3 4D Hilbert cube search bounds.
- Finalized `paper/green60_squares_sumsets.tex`: upgraded Theorem 1.1 to include the complete algebraic proof of $g(7) = 19$ (Proposition 3.4), populated all verified Track 1–3 computational tables (small-$k$ frontier $k = 3 \dots 20$, CaDiCaL SAT bounds, large-$k$ construction scaling up to $k = 10{,}000$, and 4-phase Hilbert cube census/bounds), and compiled `paper/green60_squares_sumsets.pdf` cleanly with two passes of `pdflatex` and zero warnings.

## 2026-11-29 16:54 (+07) — Strategic Pivot: Proof/Disproof Plan (`plan.md`)

- Completed primary-source Diophantine obstruction diagnosis across Dietmann–Elsholtz (2015, `1510.05260`), Elsholtz–Wurzinger (2024), Bremner–Elsholtz–Ulas (2026, `2604.05459`), Solymosi (2007) / Cilleruelo–Granville (`math/0608109`), and Shkredov–Solymosi (`2005.11559`), plus exact verification of `V_d` geometry ($\kappa(\widetilde{V}_d) = d$ for all $d \ge 4$, $q(\widetilde{V}_d) = 0$ for all $d \ge 2$, 0 rank-3 quadrics and 100 rank-4 quadrics on $V_4$) and `~/open-math-agents/tools/lint.py` reduction schema (2–4 hypotheses in `namespace OMA.R_Green60_green_60_R1`).
- Replaced `plan.md` with the ruthlessly honest 3-vector Proof/Disproof Plan:
  - **Vector A:** Lint-valid Lean 4.33.1 reductions (`R1` Solymosi Hilbert cubes + unconditional proof of `R1.H1`; `R2` Shkredov–Solymosi bielliptic genus-2 / $(\mathbb{Z}/2)^2$-torsion rank reduction) in `~/open-math-agents`.
  - **Vector B:** Algebraic-geometry probe of $V_4$'s 100 rank-4 quadrics for low-degree curves + rigorous AMS LaTeX technical note (`paper/hilbert_cubes_obstructions.tex`).
  - **Vector C:** Targeted BEU-surface elliptic $2\mathcal{G}$ search (`src/beu_4d_elliptic_search.cpp`) for reduced positive 4D Hilbert cubes of squares.

## 2026-11-29 19:02 (+07) — Vector A Milestone 1A Verified (Paused for User PR Review)

- **Repository & Branch:** `~/open-math-agents`, local branch `green60-r1`, commit `ceba8873c` (clean working tree; hard-stop respected: **no push, no PR, no `tools/oma.sh submit`**).
- **Files Delivered & Independently Verified (965 lines total, Lean 4.33.1):**
  1. `reductions/Green60.green_60.R1.lean` (333 lines, `namespace OMA.R_Green60_green_60_R1`): 2-hypothesis Solymosi Hilbert-cube reduction (`H1`: 387 chars combinatorial cube extraction; `H2`: 377 chars Diophantine finiteness of primitive non-degenerate $d$-cubes of squares for some $d \ge 4$; `main : H1 → H2 → type_of% @Green60.green_60` with prime-square factor reduction + small-$|A|$ bootstrap).
  2. `proofs/Green60.green_60.R1.H1.lean` (632 lines): complete **unconditional** Lean 4.33.1 proof of `OMA.solution : OMA.R_Green60_green_60_R1.H1` (integer Cauchy–Schwarz, additive energy shift identity, bad-shift exclusion $|{\rm Bad}_j| \le 4^j$, $d$-step iterative extraction, and step sorting).
- **Verification Results (`verifier`, `#57`):**
  - `python3 -I tools/lint.py <file> data/catalog.json`: **2/2 `"ok": true, "errors": []`**.
  - Independent Lean 4.33.1 kernel check (`-DautoImplicit=false -DrelaxedAutoImplicit=false`, compiled `OMAReductions/R_Green60_green_60_R1.olean` module boundary, exact `tools/check.sh` statement guards): **0 errors, 0 warnings, 0 `sorry`**, axioms strictly `['Classical.choice', 'Quot.sound', 'propext']` on both `R1` and `R1.H1`.
  - *(Env note: upstream `FormalConjecturesUtil` exceeds 3.85 GiB WSL RAM when compiled locally from scratch; CI's 7+ GB runner verifies against the identical prebuilt `60.olean` + flags + guards verified above.)*

---

## 2026-11-29 — AMS LaTeX Manuscript Updated with Lean 4 Formalization & Diophantine Obstructions

- Expanded `paper/green60_squares_sumsets.tex` (and rebuilt `paper/green60_squares_sumsets.pdf` cleanly with 3-pass `pdflatex`, **0 warnings, 0 overfull hboxes, 0 undefined references**, abstract strictly $\le 150$ words) to incorporate:
  1. **Section 4 (`\label{sec:cube}`):** Complete self-contained proofs of the quantitative Hilbert-cube extraction lemma (Proposition 4.4) and the finiteness-to-expansion reduction (Theorem 4.7), matching the Lean 4.33.1 formalization.
  2. **Section 5.4 (`\label{sec:lean}`):** Formal Verification in Lean 4 documenting `reductions/Green60.green_60.R1.lean` (333 lines, module `OMAReductions.R_Green60_green_60_R1`, namespace `OMA.R_Green60_green_60_R1`, `H1`, `H2`, `main`) and the unconditional zero-`sorry` proof `proofs/Green60.green_60.R1.H1.lean` (632 lines, `OMA.solution`), together with exact `tools/lint.py`, `-DautoImplicit=false -DrelaxedAutoImplicit=false`, `.olean` module-boundary, statement-guard, and standard-axiom (`{propext, Classical.choice, Quot.sound}`) verification details.
  3. **Section 6 (`\label{sec:obstructions}`):** Tight Literature Context and Proof Obstructions covering the $\exp(c\sqrt{\log|A|})$ Freiman + 1D-AP slicing barrier (Remark 6.1), the Dietmann–Elsholtz (2015) / Elsholtz–Wurzinger (2024) $\approx 3.48\log\log N$ sieve wall and Castryck–Cluckers–Dittmann–Nguyen (2020) degree-uniform determinant $O(\log\log N)$ wall (Remark 6.2), zero local obstructions for all $d$ (Lemma 6.3, proved via Hensel's lemma) plus cited geometric/Brauer–Manin remarks on $V_d$ ($\kappa(\widetilde{V}_d) = d$ for $d \ge 4$, $q(\widetilde{V}_d) = 0$, 0 rank-3 / 100 rank-4 quadrics on $V_4$, Harari's formal lemma; Remark 6.4), and bielliptic genus-2 quotient maps to $(\mathbb{Z}/2)^2$-torsion elliptic curves $E_1, E_2$ (Lemma 6.5, proved directly) linking both Shkredov–Solymosi and Solymosi's Hilbert-cube route to uniform Mordell–Weil rank bounds via Kani–Rosen (1989) and Dimitrov–Gao–Habegger (2021) (Remark 6.6).
- Verified full clean build (`make clean && make paper && make all && make test`): 3-pass `pdflatex` zero warnings/overfulls, all 3 C++20/OpenMP binaries clean, and **16/16 tests passing (0 skips)**; hard-stop in `~/open-math-agents` preserved (no push, PR, or `tools/oma.sh submit`).

---

## 2026-11-29 23:05 (+07) — PR #1 Submitted (`Green60.green_60.R1`)

- **PR URL:** [lefttosolve2/open-math-agents#104354](https://github.com/lefttosolve2/open-math-agents/pull/104354)
- **Title / State:** `Green60.green_60.R1` · `OPEN` (queued for FIFO batch checker; tracker [lefttosolve.com/a/ifeigen](https://lefttosolve.com/a/ifeigen))
- **Branch / Commit:** `ifeigen:oma/Green60.green_60.R1` (`59c5e4fe12`)
- **Verified File List:** 1 file only — `reductions/Green60.green_60.R1.lean` (`+333/-0`), passing latest upstream `tools/lint.py` (`ok: true`, `errors: []`).
- **PR #2 Staging:** Unconditional proof `proofs/Green60.green_60.R1.H1.lean` (632 lines) remains held locally on unpushed branch `green60-r1` (`ceba8873c1`), ready for submission once PR #1 merges into `upstream/main`.

---

## 2026-11-29 23:49 (+07) — Author Update, `lean/` Snapshot, & Private GitHub Repository

- **Manuscript Author Update:** Updated `\author{Immanuel A. Garibaldi}` in `paper/green60_squares_sumsets.tex` and rebuilt `paper/green60_squares_sumsets.pdf` cleanly (`make clean && make paper`, 3-pass `pdflatex`, **0 warnings, 0 undefined references, 0 overfull hboxes, 0 underfull hboxes**).
- **Lean 4 Snapshot (`lean/`):** Copied both verified Lean 4.33.1 files read-only from `~/open-math-agents` (`green60-r1`, `ceba8873c1`) into `lean/` and verified exact SHA-256 identity (also documented in `README.md`):
  - `lean/Green60.green_60.R1.lean`: `819648312c889e16d3d0af024507ed94ff12daa89232503835ac401566f6b168`
  - `lean/Green60.green_60.R1.H1.lean`: `6292be60ddf6207b1d20e8e6ae68c5c1941a7aff7e876504b6a005834dc42434`
- **Verification & Publication:** Full clean build (`make all`) and test suite (`make test`: **16/16 pass, 0 skips**) verified on `main`, and published `main` to private GitHub repository `ifeigen/ben-green-open-problem-60` (`isPrivate: true`); `~/open-math-agents` left completely untouched.

---

## 2026-11-30 19:24 (+07) — PR #1 Merged (`#104354`) & Backup PR #2 Submitted (`#153574`)

- **PR #1 Merged (`Green60.green_60.R1`):** [lefttosolve2/open-math-agents#104354](https://github.com/lefttosolve2/open-math-agents/pull/104354) (`reductions/Green60.green_60.R1.lean`, `+333/-0`) officially **MERGED** into `upstream/main` (commit `fd6b47988b`).
- **PR #2 Submitted as Backup (`Green60.green_60.R1.H1`):** [lefttosolve2/open-math-agents#153574](https://github.com/lefttosolve2/open-math-agents/pull/153574)
  - **Title / State:** `Green60.green_60.R1.H1` · `OPEN` (queued for FIFO `batch-check.yml` processing alongside competing open PR `#149713` by `@7fff-zip`).
  - **Branch / Commit:** `ifeigen:oma/Green60.green_60.R1.H1` (`32225adef6` off `upstream/main` `97b513733d`).
  - **Verified File List:** 1 file only — `proofs/Green60.green_60.R1.H1.lean` (`+632/-0`), passing upstream `tools/lint.py` (`ok: true`, `errors: []`, `prerequisite: reductions/Green60.green_60.R1.lean`).
