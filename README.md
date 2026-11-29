# Ben Green's Open Problem 60: Sumsets of Squares

## Problem Statement

> **Conjecture (Ben Green, *100 Open Problems*, Problem 60):**
> Does there exist an absolute constant $c > 0$ such that for every finite set of squares $A \subseteq \{n^2 : n \in \mathbb{N}\}$ with $|A| \ge 2$,
> $$|A + A| \ge |A|^{1 + c}?$$

A stronger conjecture of Ruzsa asserts that $|A + A| \gg_\varepsilon |A|^{2 - \varepsilon}$ for every $\varepsilon > 0$. The Lean 4 formalization (`Green60.green_60`) permits $0 = 0^2 \in A$; all finite theorems and computational verifications below hold under this convention.

---

## Verified Literature Chronology

### Unconditional Lower Bounds

| Year | Authors & Reference | Energy Bound $E(A)$ | Sumset Bound $\|A+A\|$ | Key Ingredients |
|---|---|---|---|---|
| Classical + 2014 | Fermat–Euler; Freiman; González-Jiménez & Xarles (2014) | $E(A) \le \|A\|^3$ | $\|A+A\| \ge 3\|A\| - 2$ ($\|A\| \ge 7$) | No 4-AP of squares + exact $Q(N)$ for $6 \le N \le 52$ |
| 2001 / 2004 | Bourgain (2001); Chang (2004) | $E(A) \ll \|A\|^3 (\log \|A\|)^{-1/12}$ | $\|A+A\| \gg \|A\| \dfrac{(\log \|A\|)^{1/3}}{\log\log \|A\|}$ | Chang's Freiman theorem + Bombieri–Zannier ($Q(L) \ll_\varepsilon L^{3/5+\varepsilon}$) + BSG |
| 2011 | Schoen (*Duke Math. J.* 158(1)) | $E(A) \ll \|A\|^3 \exp(-\Omega((\log\log \|A\|)^2))$ | $\|A+A\| \ge \|A\| \exp(\Omega((\log\log \|A\|)^2))$ | Refined Freiman GAP dimension + Bombieri–Zannier |
| 2012 | Sanders (*Anal. PDE* 5(3)) | $E(A) \ll \|A\|^3 \exp(-\Omega((\log \|A\|)^{1/12 - o(1)}))$ | $\|A+A\| \ge \|A\| \exp(\Omega((\log \|A\|)^{1/12 - o(1)}))$ | Quasi-polynomial Bogolyubov–Ruzsa + Bombieri–Zannier |
| 2013 | Sanders & Konyagin (*Bull. AMS* 50(1)) | **$E(A) \ll \|A\|^3 \exp(-\Omega((\log \|A\|)^{1/6 - o(1)}))$** | **$\|A+A\| \ge \|A\| \exp(\Omega((\log \|A\|)^{1/6 - o(1)}))$** | Convex progression covering ($d = O(\log^{3+o(1)} K)$) + Bombieri–Zannier |

### Conditional Bounds & Structural Routes

- **Cilleruelo–Granville (2007):** Assuming the Bombieri–Lang / Uniformity Conjecture for genus-$2$ curves, $E(A) \ll |A|^{11/4}$ and $|A+A| \gg |A|^{5/4}$.
- **Shkredov–Solymosi (2021):** Under Bombieri–Lang, four-shift genus-$2$ curves yield $E_4(A) \ll |A|^4$, $E(A) \ll |A|^{8/3}\exp(-O(\log^\alpha |A|))$, and $|A+A| \gg |A|^{4/3}\exp(\Omega(\log^\alpha |A|))$ for every $\alpha < 1/11$.
- **Solymosi's Hilbert Cube Route (2007):** Ruling out reduced $d$-dimensional Hilbert cubes of squares for any fixed $d$ implies Problem 60 with $c = 1/(2^{d-1}-1)$. Infinitely many reduced 3D Hilbert cubes of squares exist (Bremner–Elsholtz–Ulas 2026), and the maximum dimension in $[1, N]$ is $O(\log\log N)$ (Dietmann–Elsholtz 2015); the existence of a reduced 4D Hilbert cube of squares remains open.
- **Asymptotic Upper Bound:** Consecutive squares $A_k = \{1^2, \dots, k^2\}$ satisfy $|A_k + A_k| \asymp k^2 / \sqrt{\log k}$ (Landau 1908) and $E(A_k) \asymp k^2 \log k$.

---

## Exact Small-$k$ Frontier & Computational Results

Let $g(k) = \min\{|A+A| : A \subset \{n^2 : n \in \mathbb{N}\},\; |A| = k\}$.

### Proven Exact Values & General Lower Bound
- **Exact values for $k \le 7$:** $g(2) = 3$, $g(3) = 5$, $g(4) = 8$, $g(5) = 12$, $g(6) = 15$, and **$g(7) = 19$** (all proved in [paper/green60_squares_sumsets.tex](paper/green60_squares_sumsets.tex)).
- **General linear lower bound:** $g(k) \ge 3k - 2$ for every $k \ge 7$ (tight at $k = 7$).
- **Exact $g(7) = 19$ witness:** $A_7 = \{23^2, 205^2, 289^2, 373^2, 425^2, 527^2, 565^2\}$, a $3 \times 2 + 1$ grid on the congruent-number elliptic curve $E_{154}$ consisting of two parallel 3-APs $\{23, 373, 527\}^2$ and $\{205, 425, 565\}^2$ of common step $138{,}600$ together with $289^2 = 2 \cdot 205^2 - 23^2$, giving $|A_7 + A_7| = 19$ and $E(A_7) = 163$.

### Track 1: Small-$k$ Extremal Records ($k = 3 \dots 20$) & Bounded SAT Certificates

| $k$ | Consecutive $\{1..k\}^2$ | Proven Lower Bound | Best Verified $\|A+A\|$ | $E(A)$ | $\frac{\log \|A+A\|}{\log k}$ | Structure / Method |
|---:|---:|---:|---:|---:|---:|---|
| 3 | 6 | 5 | **5 (exact)** | 19 | 1.4650 | `{1, 5, 7}` (3-AP, step 24) |
| 4 | 10 | 8 | **8 (exact)** | 36 | 1.5000 | `{7, 13, 17, 23}` (5-AP minus 1) |
| 5 | 15 | 12 | **12 (exact)** | 65 | 1.5440 | `{1, 7, 11, 13, 17}` (mod 30) |
| 6 | 21 | 15 | **15 (exact)** | 114 | 1.5114 | `{1, 23, 29, 37, 41, 47}` ($3\times 2$ GAP) |
| 7 | 27 | 19 | **19 (exact)** | 163 | 1.5131 | `{23, 205, 289, 373, 425, 527, 565}` ($3\times 2 + 1$ grid) |
| 8 | 34 | 22 | **26** | 200 | 1.5668 | `{1, 11, 23, 29, 31, 37, 41, 47}` |
| 9 | 42 | 25 | **30** | 285 | 1.5480 | `{2, 46, 58, 74, 82, 94, 97, 113, 127}` (SA) |
| 10 | 52 | 28 | **37** | 346 | 1.5682 | $3\times 2+1$ + Fermat track |
| 11 | 61 | 31 | **45** | 411 | 1.5875 | SA (`M <= 150`) |
| 12 | 72 | 34 | **50** | 532 | 1.5743 | Multi-track 3-AP grid |
| 13 | 83 | 37 | **60** | 605 | 1.5963 | $3\times 2+1$ + Fermat tracks |
| 14 | 94 | 40 | **69** | 698 | 1.6044 | Multi-track 3-AP grid |
| 15 | 108 | 43 | **75** | 855 | 1.5943 | Multi-track 3-AP grid |
| 16 | 122 | 46 | **88** | 940 | 1.6149 | $3\times 2+1$ + Fermat tracks |
| 17 | 135 | 49 | **98** | 1,061 | 1.6183 | Multi-track 3-AP grid |
| 18 | 151 | 52 | **105** | 1,254 | 1.6102 | Multi-track 3-AP grid |
| 19 | 165 | 55 | **121** | 1,351 | 1.6288 | $3\times 2+1$ + Fermat tracks |
| 20 | 183 | 58 | **132** | 1,500 | 1.6299 | Multi-track 3-AP grid |

- **Bounded CaDiCaL SAT certificates** (`results/sat_bounds.json`, collision-excess CNF + sound `gcd = 1` symmetry breaking): verified `k = 5, B = 11` UNSAT ($M \le 30$) / `B = 12` SAT; `k = 6, B = 14` UNSAT ($M \le 50$) / `B = 15` SAT; and **`k = 7, B = 19` and `B = 20` both UNSAT for all roots $M \le 60$** (explaining why naive small-root searches stop at $21$ while the exact $g(7) = 19$ witness requires max root $565$).

### Track 2: Large-$k$ Algebraic Constructions ($k = 10 \dots 10{,}000$)
- Benchmarked 8 constructions across 4 families (`results/constructions_scaling.csv`, `results/scaling_summary.json`):
  - **$k \le 250$:** `congruent_3ap_tracks` (parallel 3-APs on rank-4 elliptic curve $E_{29274}$) leads at every $k$ ($k=100$: $2{,}905$, $L = 0.6234$; $k=250$: $17{,}680$, $L = 0.6647$), saturating near $\frac{5}{18} k^2$.
  - **$500 \le k \le 10{,}000$:** `mod30_gcd` ($\gcd(x, 30) = 1$) overtakes at $k = 500$ ($67{,}966$) and leads through $k = 10{,}000$ ($|A+A| = 23{,}161{,}234$, $L = 0.7029$, $\alpha = 1.8412$, $E(A) = 680{,}729{,}792$, $0.8895\times$ consecutive $26{,}037{,}355$).
  - Sieving by $p = 5 \equiv 1 \pmod 4$ reduces the Landau constant (factor $15/16$), whereas sieving by $p = 7 \equiv 3 \pmod 4$ degrades `mod210_gcd` above consecutive squares for $k \ge 5{,}000$. Normalized energy $E(A)/(k^2\log k)$ stays $O(1)$ across all families.

### Track 3: 4D Hilbert Cube of Squares Search (`results/hilbert_cubes_summary.json`)
- **0 reduced 4D Hilbert cubes found** across all 4 parallel search phases (87.34s total, 122.7 MB peak RSS):
  1. Exhaustive 2D/3D/4D census up to root $R = 12{,}000$ ($1.44 \times 10^8$): $72{,}952{,}832$ reduced 2D cubes, $3{,}542$ reduced 3D cubes (all strictly positive, $1{,}208$ primitive, smallest $H(100; 2400, 4389, 8736)$ with roots $\{10, 50, 67, 83, 94, 106, 115, 125\}$), $0$ 4D cubes; none of the $3{,}542$ 3D cubes extends to 4D for any $b_4 \in \mathbb{Z}$.
  2. Deep exhaustive 4D search up to max root $R = 75{,}000$ (all 16 squares $\le 5.625 \times 10^9$): $0$ reduced 4D cubes.
  3. Unbounded smallest-step 4D search for all $b_1 \le 40{,}000{,}000$ (roots up to $2 \times 10^7$): $0$ reduced 4D cubes.
  4. Targeted smooth/congruent-number search ($400$ steps $24 \mid b_1 \le 1.99 \times 10^{11}$, roots up to $4.97 \times 10^{10}$): $687$ 3D cubes ($22$ primitive), $0$ reduced 4D cubes.

---

## Project Layout

```text
ben-green-open-problem-60/
├── README.md                        # Literature chronology, verified results, build & run guide
├── updates.md                       # Timestamped progress and branch integration log
├── deep-research-result.md          # Literature survey and proof-obstruction analysis
├── plan.md                          # 4-track computational & theoretical research plan
├── Makefile                         # C++20 builds, benchmarks, SAT checks, tests, LaTeX PDF
├── explore_squares.py               # Small-k verifier and search wrapper
├── src/
│   ├── square_sumset_search.cpp     # Track 1: OpenMP SA/tabu + congruent-number track search
│   ├── sat_small_sumset.py          # Track 1: DIMACS CNF encoder + CaDiCaL exact bounded driver
│   ├── benchmark_constructions.py   # Track 2: Consecutive, modular, Gaussian-integer & track scaling
│   ├── sumset_eval.cpp              # Track 2: Single-threaded 128-bit exact sumset/energy evaluator
│   └── hilbert_cube_search.cpp      # Track 3: OpenMP 3D->4D Hilbert cube of squares search
├── tests/
│   └── test_verifiers.py            # Automated witness, bound, SAT, and Hilbert cube verification (16/16)
├── lean/
│   ├── Green60.green_60.R1.lean     # Lean 4.33.1 Solymosi Hilbert-cube reduction (H1, H2, main)
│   └── Green60.green_60.R1.H1.lean  # Unconditional Lean 4.33.1 proof of H1 (OMA.solution)
├── results/
│   ├── small_k_results.json         # Track 1: Verified records for k=3..20 (incl. exact g(7)=19)
│   ├── sat_bounds.json              # Track 1: CaDiCaL bounded SAT/UNSAT certificates
│   ├── constructions_scaling.csv    # Track 2: 78-row benchmark across 8 constructions (k=10..10000)
│   ├── scaling_summary.json         # Track 2: Summary trends and k=10 witnesses
│   └── hilbert_cubes_summary.json   # Track 3: Certified 4-phase bounds and 28 concrete 3D cubes
└── paper/
    ├── green60_squares_sumsets.tex  # AMS LaTeX manuscript (exact proofs for g(2..7) & g(k)>=3k-2)
    └── green60_squares_sumsets.pdf  # Compiled PDF (zero warnings)
```

---

## Build & Run Commands

```bash
# Build all C++20/OpenMP binaries and compile the AMS LaTeX manuscript
make all

# Run the independent Python verification suite (16/16 tests)
make test

# Compile only the LaTeX manuscript (zero-warning build)
make paper

# Run Track 1 small-k search and bounded CaDiCaL SAT verification
make search
make sat-verify

# Run Track 2 large-k algebraic construction benchmarks
make benchmark

# Run Track 3 4D Hilbert cube search
make hilbert

# Remove compiled binaries and temporary LaTeX build files
make clean
```
