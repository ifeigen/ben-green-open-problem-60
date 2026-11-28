# Ben Green's Open Problem 60: Sumsets of Squares

## Problem Statement

> **Conjecture (Ben Green, *100 Open Problems*, Problem 60):**
> Does there exist an absolute constant $c > 0$ such that for every finite set of squares $A \subseteq \{n^2 : n \in \mathbb{N}\}$ with $|A| \ge 2$,
> $$|A + A| \ge |A|^{1 + c}?$$

A stronger conjecture of Ruzsa asserts that $|A + A| \gg_\varepsilon |A|^{2 - \varepsilon}$ for every $\varepsilon > 0$. The Lean 4 formalization (`Opn.green_60`) permits $0 = 0^2 \in A$; all finite bounds below hold under this convention.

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
- **Shkredov–Solymosi (2021):** Under Bombieri–Lang, four-shift genus-$2$ curves give $E_4(A) \ll |A|^4$, $E(A) \ll |A|^{8/3}\exp(-O(\log^\alpha |A|))$, and $|A+A| \gg |A|^{4/3}\exp(\Omega(\log^\alpha |A|))$ for every $\alpha < 1/11$ (current conditional state of the art).
- **Solymosi's Hilbert Cube Route (2007):** Ruling out $d$-dimensional Hilbert cubes of squares for any fixed $d$ implies Problem 60 with $c = 1/(2^{d-1}-1)$. Infinitely many reduced 3D Hilbert cubes of squares exist (Bremner–Elsholtz–Ulas 2026), and the maximum dimension in $[1, N]$ is $O(\log\log N)$ (Dietmann–Elsholtz 2015); the existence of a reduced 4D Hilbert cube of squares remains open.
- **Asymptotic Upper Bound:** Consecutive squares $A_k = \{1^2, \dots, k^2\}$ satisfy $|A_k + A_k| \asymp k^2 / \sqrt{\log k}$ (Landau 1908) and $E(A_k) \asymp k^2 \log k$.

---

## Proven Exact Small-$k$ Frontier

Let $g(k) = \min\{|A+A| : A \subset \{n^2 : n \in \mathbb{N}\},\; |A| = k\}$.

- **Exact values:** $g(2) = 3$, $g(3) = 5$, $g(4) = 8$, $g(5) = 12$, $g(6) = 15$.
- **General linear lower bound:** $g(k) \ge 3k - 2$ for every $k \ge 7$ (proved in [paper/green60_squares_sumsets.tex](paper/green60_squares_sumsets.tex)).

| $k$ | Consecutive $\{1..k\}^2$ | Proven Bounds / Best Known | Verified Witness $\sqrt{A}$ | $\frac{\log \|A+A\|}{\log k}$ |
|---:|---:|---|---|---:|
| 2 | 3 | $g(2) = 3$ (exact) | `{0, 1}` | 1.5850 |
| 3 | 6 | $g(3) = 5$ (exact) | `{1, 5, 7}` | 1.4650 |
| 4 | 10 | $g(4) = 8$ (exact) | `{7, 13, 17, 23}` | 1.5000 |
| 5 | 15 | $g(5) = 12$ (exact) | `{1, 7, 11, 13, 17}` | 1.5440 |
| 6 | 21 | $g(6) = 15$ (exact) | `{1, 23, 29, 37, 41, 47}` | 1.5114 |
| 7 | 27 | $19 \le g(7) \le 21$ | `{1, 7, 11, 13, 17, 19, 23}` | 1.5646 |
| 8 | 34 | $22 \le g(8) \le 26$ | `{1, 23, 29, 37, 41, 47, 67, 73}` | 1.5668 |

*(Higher-$k$ records, bounded SAT bounds, large-$k$ construction benchmarks, and 4D Hilbert cube search bounds are tracked as tracks merge; see [updates.md](updates.md).)*

---

## Project Layout

```text
ben-green-open-problem-60/
├── README.md                        # Literature chronology, frontier table, build & run guide
├── updates.md                       # Timestamped progress and integration log
├── deep-research-result.md          # Full literature survey and proof-obstruction analysis
├── plan.md                          # 4-track computational & theoretical research plan
├── Makefile                         # C++20 builds, benchmarks, SAT checks, tests, LaTeX PDF
├── explore_squares.py               # Small-k verifier and search wrapper
├── src/
│   ├── square_sumset_search.cpp     # Track 1: OpenMP SA/tabu + congruent-number track search
│   ├── sat_small_sumset.py          # Track 1: DIMACS CNF encoder + CaDiCaL exact bounded driver
│   ├── benchmark_constructions.py   # Track 2: Consecutive, modular, Gaussian-integer & track scaling
│   └── hilbert_cube_search.cpp      # Track 3: OpenMP 3D->4D Hilbert cube of squares search
├── tests/
│   └── test_verifiers.py            # Automated witness, bound, SAT, and Hilbert cube verification
├── results/                         # Reproducible CSV/JSON outputs from Tracks 1-3
└── paper/
    ├── green60_squares_sumsets.tex  # AMS LaTeX manuscript
    └── green60_squares_sumsets.pdf  # Compiled PDF
```

---

## Build & Run Commands

```bash
# Build C++20/OpenMP binaries and compile the AMS LaTeX manuscript
make all

# Compile only the LaTeX manuscript (two passes)
make paper

# Run Track 1 small-k search and bounded CaDiCaL SAT verification
make search
make sat-verify

# Run Track 2 large-k algebraic construction benchmarks
make benchmark

# Run Track 3 4D Hilbert cube search
make hilbert

# Run the independent Python verification suite
make test

# Remove compiled binaries and temporary LaTeX build files
make clean
```
