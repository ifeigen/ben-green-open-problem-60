# Deep Research Report: Ben Green's Open Problem 60 (Sumsets of Squares)

**Top-line summary:** Ben Green's Open Problem 60 asks whether an absolute constant $c > 0$ exists such that every finite set of squares $A \subset \mathbb{N}$ ($|A| \ge 2$) satisfies $|A+A| \ge |A|^{1+c}$. The best unconditional bound is $|A+A| \ge |A|\exp(\Omega((\log |A|)^{1/6 - o(1)}))$ via Sanders' Konyagin-improved Freiman theorem (2013) plus Bombieri–Zannier (2002), while Shkredov–Solymosi (2021) reaches $|A+A| \gg |A|^{4/3}\exp(\Omega(\log^\alpha |A|))$ ($\alpha < 1/11$) conditionally on Bombieri–Lang — and by our bielliptic audit, even **uniform boundedness of Mordell–Weil ranks for $(\mathbb{Z}/2)^2$-torsion elliptic curves over $\mathbb{Q}$** suffices via Dimitrov–Gao–Habegger (2021). For small $k = |A|$, we prove the exact values **$g(2..7) = 3, 5, 8, 12, 15, 19$** and **$g(k) \ge 3k - 2$ for all $k \ge 7$**; for Hilbert cubes of squares, we prove **$\kappa(\widetilde{V}_d) = d$** ($\forall d \ge 4$), **$q(\widetilde{V}_d) = 0$** ($\forall d \ge 2$), halve Dietmann–Elsholtz (2015) to $\approx 3.48\log\log N$, and diagnose why every known unconditional proof or disproof hits a deep Diophantine barrier.

---

## 1. Problem Statement & Lean 4 Formalization

- **Source:** Ben Green, [*100 Open Problems*](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf), Problem 60 (pp. 29–30):
  > *Is there an absolute constant $c > 0$ such that, if $A \subset \mathbb{N}$ is a set of squares of size at least $2$, then $|A + A| \ge |A|^{1+c}$?*
- **Stronger conjecture (Ruzsa):** $|A + A| \gg_\varepsilon |A|^{2-\varepsilon}$ for every $\varepsilon > 0$ ([Cilleruelo & Granville, arXiv:math/0608109](https://arxiv.org/abs/math/0608109), Conjecture 5).
- **Lean 4 formalization** ([lefttosolve.com/p/Green60.green_60](https://lefttosolve.com/p/Green60.green_60), `leanprover/lean4:v4.33.1`, module `FormalConjectures.GreensOpenProblems.«60»`, tracked in [../openproblems.md](../openproblems.md)):
  ```lean
  theorem Green60.green_60 :
      ∃ c > (0 : ℝ), ∀ (A : Finset ℕ), (∀ a ∈ A, IsSquare a) → 2 ≤ A.card →
        ((A + A).card : ℝ) ≥ (A.card : ℝ) ^ (1 + c) := by sorry
  ```
  Because `0 : ℕ` satisfies `IsSquare 0`, allowing $0 \in A$ matches the Lean target. This does not change the asymptotic truth value, and all small-$k$ bounds in Section 5 hold with $0 \in A$ permitted.
- **Reduction schema on `lefttosolve.com` (`~/open-math-agents/tools/lint.py`):** Formal reductions live at `reductions/Green60.green_60.R<n>.lean` (module `OMAReductions.R_Green60_green_60_R<n>`, namespace `OMA.R_Green60_green_60_R<n>`), must declare **2 to 4** non-trivial `def Hk : Prop := ...` ($\le 2000$ chars each, no cross-references or extra `def`/`abbrev`/`structure`), and prove `theorem main : H1 → ... → Hk → type_of% @Green60.green_60`.

---

## 2. Equivalences & Conditional Implications

1. **Rudin's $\Lambda(p)$ Conjecture $\implies$ Problem 60:**
   If the squares $\mathcal{S}$ form a $\Lambda(p)$-set for some $2 < p < 4$ ($\|\sum_{a \in A} e(a\theta)\|_p \le C_p |A|^{1/2}$), Hausdorff–Young applied to $f^2 \in L^{p/2}(\mathbb{T})$ and Hölder's inequality yield $|A+A| \ge C_p^{-p} |A|^{p/2}$, solving Problem 60 with $c = (p-2)/2$. At $p = 4$ the $\Lambda(4)$ bound fails since $E(\{1^2, \dots, k^2\}) \asymp k^2 \log k$.
2. **Chang's Energy Conjecture $\iff$ Graph Sum-Difference-Product $\implies$ Ruzsa $\implies$ Weak Rudin:**
   - **Chang's Conjecture** ([arXiv:math/0608109](https://arxiv.org/abs/math/0608109), §3): $E(A) = \sum_n r_{A+A}(n)^2 \ll_\varepsilon |A|^{2+\varepsilon}$ for every finite $A \subset \mathcal{S}$.
   - **Equivalence:** Chang's conjecture holds if and only if for every finite $B \subset \mathbb{Z}$ and graph $G \subset B \times B$, $|\{a+b : (a,b) \in G\}| \cdot |\{a-b : (a,b) \in G\}| \cdot |\{ab : (a,b) \in G\}| \gg_\varepsilon |G|^{2-\varepsilon}$. It is also implied by the sparse-graph Erdős–Szemerédi sum-product conjecture over $\mathbb{Z}$.
   - **Consequence for squares in arithmetic progressions (APs):** Let $Q(N)$ be the maximum number of squares in any $N$-term AP $P$. Since $A \subset P \implies A + A \subset P + P$ ($|P+P| = 2N-1$), $|A+A| \ge |A|^{1+c}$ forces
     $$Q(N) \le (2N - 1)^{\frac{1}{1+c}}.$$
     Beating Bombieri–Zannier's $Q(N) \ll_\varepsilon N^{3/5+\varepsilon}$ requires $c > 2/3$; Ruzsa's conjecture gives $Q(N) \ll_\varepsilon N^{1/2+\varepsilon}$.
3. **Bombieri–Lang / Uniform $(\mathbb{Z}/2)^2$-Torsion Ranks $\implies$ $|A+A| \gg |A|^{4/3}\exp(\Omega(\log^\alpha |A|))$:**
   - **Cilleruelo–Granville (2007)** ([arXiv:math/0608109](https://arxiv.org/abs/math/0608109), Thm. `BombLang`): Applying Caporaso–Harris–Mazur (1997) to the genus-2 curve $y^2 = \prod_{i=1}^5 (x - a_i^2)$ yields $\sum_n r_{A+A}(n)^5 \ll |A|^5 \implies E(A) \ll |A|^{11/4} \implies |A+A| \gg |A|^{5/4}$.
   - **Shkredov–Solymosi (2020/2021)** ([arXiv:2005.11559](https://arxiv.org/abs/2005.11559), *SIAM J. Discrete Math.* 35(1), 307–321, Lemma `l:C4_C5`, Lemma `l:incidences` Part 2, & Thm. `t:E_squares` — **current conditional state of the art**): Four shifts $x^2, x^2+\alpha, x^2+\beta, x^2+\gamma \in A$ produce the bielliptic genus-2 curve $C_{\alpha,\beta,\gamma}: y^2 = (x^2+\alpha)(x^2+\beta)(x^2+\gamma)$, bounding the 4th additive energy $E_4(A) = \sum_x r_{A-A}(x)^4 \ll |A|^4$. Hölder immediately gives $E(A) \ll |A|^{8/3}$ and $|A \pm A| \gg |A|^{4/3}$; combining with incidence geometry and higher-energy structure gives, for every $\alpha < 1/11$,
     $$E(A) \ll |A|^{8/3}\exp\big(-O(\log^\alpha |A|)\big), \qquad |A+A| \gg |A|^{4/3}\exp\big(\Omega(\log^\alpha |A|)\big).$$
     Both `l:C4_C5` and `l:incidences` Part 2 (the only incidence lemma invoked in `t:E_squares`) use **exclusively** the bielliptic family $C_{\alpha,\beta,\gamma}$ (see §7.5).
4. **Solymosi's Hilbert Cube Conjecture $\implies$ Problem 60:**
   An affine/Hilbert $d$-cube is $H(b_0; b_1, \dots, b_d) = \{b_0 + \sum_{i \in I} b_i : I \subseteq \{1,\dots,d\}\}$ with $0 < b_1 < \dots < b_d$ and $|H| = 2^d$. Solymosi (2007; [arXiv:math/0608109](https://arxiv.org/abs/math/0608109), §3) proved that if $|A+A| \ll_d |A|^{1 + \frac{1}{2^{d-1}-1}}$, then $A$ contains arbitrarily many non-degenerate $d$-cubes. Even **finitely many** primitive reduced non-degenerate $d$-cubes of squares for *any* fixed $d \ge 4$ suffices for Problem 60 with $c = \frac{1}{2^{d-1}-1}$ (see §7.4 for the sharpened bound $|A_{d-1}| \le 4^{d-1} + R \cdot d(d-1)$).

---

## 3. Unconditional Lower Bounds (Verified Chronology)

| Year | Authors & Primary Source | Energy Bound $E(A)$ | Sumset Bound $\|A+A\|$ | Key Ingredients |
|---|---|---|---|---|
| Classical + 2014 | Fermat–Euler + Freiman $3k-3$ + [González-Jiménez & Xarles (arXiv:1301.5122)](https://arxiv.org/abs/1301.5122) | $E(A) \le \|A\|^3$ | $\|A+A\| \ge 3\|A\| - 2$ for all $\|A\| \ge 7$ | No 4-AP of squares + exact $Q(N) = Q(N; 24, 1)$ for $6 \le N \le 52$ |
| 2001 / 2004 | Bourgain (*Handbook Geom. Banach Spaces* I, Ch. 5) & Chang (*J. Funct. Anal.* 207(2), 444–460) | $E(A) \ll \dfrac{\|A\|^3}{(\log \|A\|)^{1/12}}$ | $\|A+A\| \gg \|A\| \dfrac{(\log \|A\|)^{1/3}}{\log\log \|A\|}$ *(rediscovered & withdrawn in [arXiv:2504.13230](https://arxiv.org/abs/2504.13230))* | Chang's Freiman theorem (2002) + Bombieri–Zannier ($Q(L) \ll_\varepsilon L^{3/5+\varepsilon}$) + BSG |
| 2011 | Schoen (*Duke Math. J.* 158(1), 1–12, Thm. 8) | $E(A) \ll \|A\|^3 \exp(-\Omega((\log\log \|A\|)^2))$ | $\|A+A\| \ge \|A\|\exp(\Omega((\log\log \|A\|)^2))$ | $d(K) = \exp(O(\sqrt{\log K}))$, density $\exp(-\exp(O(\sqrt{\log K})))$ + Bombieri–Zannier |
| 2012 | [Sanders (arXiv:1011.0107)](https://arxiv.org/abs/1011.0107) (*Anal. PDE* 5(3), 627–655) | $E(A) \ll \|A\|^3 \exp(-\Omega((\log \|A\|)^{1/12-o(1)}))$ | $\|A+A\| \ge \|A\|\exp(\Omega((\log \|A\|)^{1/12-o(1)}))$ | Quasi-poly Bogolyubov–Ruzsa: $d(K) = O(\log^6 2K)$, $h(K) = O(\log^6 2K \log\log 2K)$ + Bombieri–Zannier |
| 2013 | [Sanders & Konyagin (arXiv:1212.0458)](https://arxiv.org/abs/1212.0458) (*Bull. AMS* 50(1), 93–127, Thm. `thm.finalfre`) | **$E(A) \ll \|A\|^3 \exp(-\Omega((\log \|A\|)^{1/6-o(1)}))$** | **$\|A+A\| \ge \|A\|\exp\big(\Omega((\log \|A\|)^{1/6 - o(1)})\big)$** | Convex progression covering: $d(K) = O(\log^{3+o(1)} K)$, size & covering $\exp(O(\log^{3+o(1)} K))$ + Bombieri–Zannier |

**Derivation of $\gamma = 1/6 - o(1)$:** If $|A+A| \le K|A|$, Sanders (`1212.0458`, `thm.finalfre`) embeds a dense subset of $A$ (loss $\exp(-O(\log^{3+o(1)} K))$) into a $d$-dimensional GAP $P$ with $d = O(\log^{3+o(1)} K)$ and $|P| \le \exp(O(\log^{3+o(1)} K))|A|$. Slicing $P$ along its longest side $L_1 \ge |P|^{1/d}$ and applying Bombieri–Zannier ($Q(L_1) \ll_\varepsilon L_1^{3/5+\varepsilon}$) yields:
$$\exp(-O(\log^{3+o(1)} K))|A| \le C_\varepsilon |P|^{1 - \frac{2/5-\varepsilon}{d}} \implies \frac{2/5-\varepsilon}{d}\log |A| \le O(\log^{3+o(1)} K) \implies \log |A| \le O(\log^{6+o(1)} K),$$
so $K \ge \exp(\Omega((\log |A|)^{1/6 - o(1)}))$.

> [!WARNING]
> **Literature pitfall checks:**
> - [Schoen–Sisask (2016, arXiv:1408.2568)](https://arxiv.org/abs/1408.2568) gives Bohr-set rank $O(\log^3 K)$ and size loss $\exp(-O(\log^4 K))$, which yields $\gamma = 1/7$ — weaker than Sanders (2013).
> - Gowers–Green–Manners–Tao (2023/2025) proved Marton's PFR conjecture in bounded-torsion groups (such as $\mathbb{F}_2^n$), **not** in $\mathbb{Z}$.
> - Unrefereed preprint [arXiv:2512.04433](https://arxiv.org/abs/2512.04433) (Dec 2025) claims PFR in $\mathbb{Z}$ with a malformed main theorem statement (asserting a subgroup of index $\mathrm{poly}(K)$ in $\mathbb{Z}$); do not rely on it.

---

## 4. Upper Bounds, Constructions, and Higher Powers

- **Asymptotic upper bounds & empirical scaling ($k = 10 \dots 10{,}000$, verified in `results/constructions_scaling.csv`):**
  - Consecutive squares $A_k = \{1^2, \dots, k^2\}$ satisfy $|A_k + A_k| \asymp k^2 / \sqrt{\log k}$ (Landau 1908) and $E(A_k) \asymp k^2 \log k$ (at $k = 10{,}000$: $|A+A| = 26{,}037{,}355$, Landau ratio $L = 0.7902$, $\alpha = 1.8539$).
  - For $k \le 250$, parallel 3-APs on the rank-4 congruent-number curve $E_{29274}$ (`congruent_3ap_tracks`) achieve the lowest $|A+A|$ ($k = 50 \implies 747$, $k = 100 \implies 2{,}905$, $k = 250 \implies 17{,}680$), saturating near $(5/18)k^2$.
  - For $k = 500 \dots 10{,}000$, $\gcd(x, 30) = 1$ (`mod30_gcd`) dominates ($23{,}161{,}234$ at $k = 10{,}000$, $L = 0.7029$, $\alpha = 1.8412$, $0.8895\times$ consecutive), beating both `mod6_gcd` ($L = 0.7430$) and `mod210_gcd` ($L = 0.7996$, which crosses above consecutive at $k \ge 5{,}000$). Gaussian-integer high-$r_2(N)$ clusters degrade toward $\sim k^2/2$ (`gaussian_single_N`: $L = 1.5174$). Normalized energy $E(A)/(k^2 \log k)$ stays $O(1)$ across all tested families.
- **Difference sets & $h$-fold sumsets:** By Plünnecke–Ruzsa, $|A+A| \ge |A|^{1+c}$ is equivalent (up to changing $c$) to $|A-A| \ge |A|^{1+c'}$ and to $|hA| \ge |A|^{1+c_h}$ for any fixed $h \ge 2$.
- **Higher $k$-th powers ($k \ge 3$):**
  - *Unconditional:* Polynomial sumset growth $|A+A| \ge |A|^{1+c}$ remains open for all $k \ge 3$. For even $k = 2m$, every $k$-th power is a square, giving $|A+A| \ge |A|\exp(\Omega((\log |A|)^{1/6 - o(1)}))$.
  - *Conditional on Bombieri–Lang* ([arXiv:2005.11559](https://arxiv.org/abs/2005.11559), §6): For cubes ($k = 3$), genus-4 curves give $E_3(A) \ll |A|^3$ and $|A+A| \gg |A|^{3/2}\exp(\Omega(\log^\alpha |A|))$ ($\alpha < 1/11$). For $k \ge 4$, curves $y^k = x^k + a$ have genus $\binom{k-1}{2} \ge 3$, giving optimal $E(A) \ll_k |A|^2$ and $|A+A| \gg_k |A|^2$.

---

## 5. Exact Small-$k$ Frontier ($g(2..7)$ Proved Exact)

Let $g(k) = \min\{|A+A| : A \subset \{n^2 : n \in \mathbb{N}\},\; |A| = k\}$ (allowing $0^2 \in A$).

### Proven Exact Values & General Lower Bound
1. **$g(2) = 3$, $g(3) = 5$, $g(4) = 8$:** Exact ($g(4) > 7$ by Fermat's no-4-AP theorem; attained by $\{7, 13, 17, 23\}^2$).
2. **$g(5) = 12$:** If $|A+A| \le 11 = 3(5) - 4$, Freiman's $3k-4$ theorem puts $A$ in an AP of length $\le 7$. By [González-Jiménez & Xarles (arXiv:1301.5122)](https://arxiv.org/abs/1301.5122) (which allows $0 = 0^2$), $Q(7) = Q(7; 24, 1) = 4 < 5$, contradiction. Attained by $\{1, 7, 11, 13, 17\}^2$.
3. **$g(6) = 15$:** If $|A+A| \le 14 = 3(6) - 4$, Freiman's $3k-4$ theorem puts $A$ in an AP of length $\le 9$, but $Q(9) = Q(9; 24, 1) = 5 < 6$. Attained by the $3 \times 2$ GAP $\{1, 23, 29, 37, 41, 47\}^2 = \{1^2, 29^2, 41^2\} + \{0, 528\}$.
4. **$g(k) \ge 3k - 2$ for all $k \ge 7$:** If $|A| = k \ge 7$ and $|A+A| \le 3k - 3$, Freiman's $3k-4$ and $3k-3$ theorems (Freiman 1959; [Jin, arXiv:1308.0741](https://arxiv.org/abs/1308.0741)) force either:
   - $A = I_0 \cup I_1$ is a bi-arithmetic progression (impossible since $\max(|I_0|, |I_1|) \ge \lceil k/2 \rceil \ge 4$ gives a 4-AP of squares); or
   - $A$ lies in an AP of length $\le 2k - 1$. For $7 \le k \le 26$ ($2k - 1 \le 51$), `arXiv:1301.5122` directly gives $Q(2k-1) = Q(2k-1; 24, 1) < k$. For $N = 2k - 1 \ge 53$, write $N = 13m + r$ with $m \ge 4$ and $0 \le r \le 12$; using $Q(13) = 6$, we need $12m + 2Q(r) \le 2k - 2 = 13m + r - 1 \iff 2Q(r) - r + 1 \le m$. Checking every $0 \le r \le 12$ (including $Q(3)=3$, $Q(5)=4$ via $\{7,13,17,23\}^2$, and $Q(8)=5$) gives $\max_{0 \le r \le 12}(2Q(r) - r + 1) = 4 \le m$ (attained tightly at $r = 3, 5$), hence $Q(2k-1) < k$.
5. **$g(7) = 19$ (exact, proved):** By #4 above, $g(7) \ge 3(7) - 2 = 19$. Conversely, our Track 1 congruent-number search discovered the $3 \times 2 + 1$ grid witness on $E_{154}$:
   $$\sqrt{A} = \{23, 205, 289, 373, 425, 527, 565\}$$
   consisting of two parallel 3-APs $\{23^2, 373^2, 527^2\}$ and $\{205^2, 425^2, 565^2\}$ of common step $138{,}600$ plus $289^2 = 2 \cdot 205^2 - 23^2$, which achieves exact $|A+A| = 19$ ($E(A) = 163$, $\alpha(7) = 1.5131$).

### Verified Small-$k$ Frontier Table (`results/small_k_results.json` & `results/sat_bounds.json`)

| $k$ | Consecutive $\{1..k\}^2$ | Proven Bounds / Best Known | Verified Witness $\sqrt{A}$ | $\frac{\log \|A+A\|}{\log k}$ |
|---:|---:|---|---|---:|
| 3 | 6 | **$g(3) = 5$ (exact)** | `{1, 5, 7}` | 1.4650 |
| 4 | 10 | **$g(4) = 8$ (exact)** | `{7, 13, 17, 23}` | 1.5000 |
| 5 | 15 | **$g(5) = 12$ (exact)** | `{1, 7, 11, 13, 17}` | 1.5440 |
| 6 | 21 | **$g(6) = 15$ (exact)** | `{1, 23, 29, 37, 41, 47}` | 1.5114 |
| 7 | 27 | **$g(7) = 19$ (exact)** | `{23, 205, 289, 373, 425, 527, 565}` | 1.5131 |
| 8 | 34 | **$22 \le g(8) \le 26$** | `{1, 23, 29, 37, 41, 47, 67, 73}` | 1.5668 |
| 9 | 42 | **$25 \le g(9) \le 30$** | `{2, 46, 58, 74, 82, 94, 97, 113, 127}` | 1.5480 |
| 10 | 52 | **$28 \le g(10) \le 37$** | see `results/small_k_results.json` | 1.5682 |
| 12 | 72 | **$34 \le g(12) \le 50$** | see `results/small_k_results.json` | 1.5744 |
| 20 | 183 | **$58 \le g(20) \le 132$** | see `results/small_k_results.json` | 1.6300 |

*CaDiCaL SAT verification (`src/sat_small_sumset.py`):* Confirmed `k=5, M=30` ($B=11$ UNSAT / $B=12$ SAT), `k=6, M=50` ($B=14$ UNSAT / $B=15$ SAT), and `k=7, M=60` ($B=19, 20$ UNSAT — explaining why small-root searches missed $g(7) = 19$ until reaching root $565$!).

---

## 6. Principal Proof Obstructions (General Overview)

1. **Hard $\exp(c\sqrt{\log |A|})$ Barrier for Freiman + 1D-AP Slicing:** Even assuming *both* full PFR over $\mathbb{Z}$ ($d = O(\log K)$) and Rudin's conjecture ($Q(L) = O(\sqrt{L})$), slicing a $d$-dimensional GAP along its longest side $L_1 \ge |P|^{1/d}$ only yields $\frac{1}{2d}\log |A| \le O(\log K) \implies K \ge \exp(c\sqrt{\log |A|})$. When $K = |A|^c$, $d = O(c\log |A|)$ allows constant side lengths $|P|^{1/d} = O_c(1)$, giving no growing 1D AP.
2. **Necessity of Deep Diophantine Geometry:** Because $|A+A| \ge |A|^{1+c} \implies Q(N) \ll N^{\frac{1}{1+c}}$, any proof of Problem 60 must implicitly yield a power saving for squares in APs.
3. **Failure of Convexity Methods:** Arbitrary subsets of squares are not convex sequences (e.g. $\{1^2, 10^2, 11^2\}$ has decreasing gaps $99, 21$; $\{1^2, 5^2, 7^2\}$ has equal gaps $24, 24$), disqualifying Elekes–Nathanson–Ruzsa convexity sumset bounds.
4. **Sum-Product & $\Lambda(p)$ Bottlenecks:** Chang's energy route is strictly harder than the open Erdős–Szemerédi sum-product conjecture over $\mathbb{Z}$, and Rudin's $\Lambda(p)$ ($2 < p < 4$) conjecture is strictly stronger than Problem 60.

---

## 7. Deep Diophantine Obstruction Audit (Solymosi's Hilbert-Cube Route)

Following a dedicated primary-source investigation of **Dietmann–Elsholtz (2015, `1510.05260`)**, **Elsholtz–Wurzinger (2024)**, **Bremner–Elsholtz–Ulas (2026, `2604.05459`)**, **Solymosi (2007) / Cilleruelo–Granville (`math/0608109`)**, and **Shkredov–Solymosi (`2005.11559`)**, we establish that **no currently known unconditional proof technique can reduce $d = O(\log\log N)$ to $d = O(1)$ or settle Problem 60 TRUE or FALSE**:

### 7.1 Sieve & Determinant Bottleneck ($d = O(\log\log N)$)
- **Exact chronology:** Hegyvári–Sárközy (1999, *Ramanujan J.* 3): $O((\log N)^{1/3})$ $\to$ Csikvári (2008, $a_0 = 0$ only): $O(\log\log N)$ $\to$ Dietmann–Elsholtz (2012, *Israel J. Math.* 192): $O((\log\log N)^2)$ $\to$ [Dietmann–Elsholtz (2015, arXiv:1510.05260)](https://arxiv.org/abs/1510.05260): $d \le 6.96\log\log N$ (splitting $C + D \subset \mathcal{S}$, applying Lemma `growth` $|H_i| \ge (4/3)^i$ from Fermat's no-4-AP theorem, and Gyarmati's larger-sieve bound $\min(|C|,|D|) \le 8\log N$).
- **Factor-of-2 constant improvement:** Combining **Elsholtz–Wurzinger (2024, *Q. J. Math.* 75(4), 1243–1254)** (`|A| \ge C\log\log N \implies |B| \ll (\log N)(\log\log N)^2`) with Lemma `growth` via an asymmetric split $d_1 = \lceil \frac{\log(C\log\log N)}{\log(4/3)} \rceil + 2 = O(\log\log\log N)$ immediately halves Dietmann–Elsholtz's constant to:
  $$d \le \left(\frac{1}{\log(4/3)} + o(1)\right)\log\log N \approx 3.48\log\log N$$
  (and $\approx 1.45\log\log N$ for distinct-vertex cubes). Elsholtz–Ruzsa–Wurzinger (2025, *Acta Arith.* 220(3)) proves $\min(|A|,|B|,|C|) \ll (\log N)^{4/5}$ for $A+B+C \subset \mathcal{S}$, and even optimal $m$-fold $(\log N)^{1/m}$ cancels $1/m$ identically.
- **Why $N$ cannot be eliminated:** Gallagher's larger sieve requires $\sum_{p \le Q} \frac{\log p}{|C_p|} > \log N$, forcing $Q \gtrsim (\log N)^2$ under Weil ($|C_p| \le \sqrt{p}+1$) or $Q \gtrsim \log N\log\log N$ even assuming the optimal Paley-clique conjecture $\nu(p) = O(\log p)$ (which still only gives $O(\log\log\log N)$). Likewise, degree-uniform determinant bounds (Castryck–Cluckers–Dittmann–Nguyen 2020) on $\mathcal{C}_k: Y_i^2 = X + c_i$ (degree $\Delta = 2^k$) yield $N(\mathcal{C}_k, N) \ll 2^{ck} N^{1/2^k}$, optimizing at $2^k \asymp \log N \implies |D| \ll (\log N)^c \implies d = O(\log\log N)$.

### 7.2 Bremner–Elsholtz–Ulas (2026) & 3D $\to$ 4D Lift Obstruction
- [Bremner, Elsholtz & Ulas (arXiv:2604.05459)](https://arxiv.org/abs/2604.05459) proves $H_2(N) \asymp N\log N$, $H_3(N) \gg N^{1/4}$, $H_d(N) \ll_{d,\varepsilon} N^{1+\varepsilon}$, and $H_3^{\{a_1=a_2\}}(N) \gg N^{1/5}$, and conjectures $\lim_{N\to\infty} H_3(N)/N^{1/4} = +\infty$, $\lim_{N\to\infty} H_3(N)/N = 0$, and that every $n \in \mathbb{N}$ occurs as $a_0 = n^2$ in a reduced 3D cube (found for 96 of $n \le 100$, missing $n \in \{42, 44, 56, 80\}$).
- Their 3D parametrization degenerates the elliptic curve $E_{u,x,z}$ along the Pythagorean locus $u^2 - x^2 + z^2 = 0$ to a genus-0 surface (`a1a2a3a4solution`). Lifting a fixed 3D cube to 4D defines a curve of **genus $321$** (non-degenerate) or **genus $49$** ($a_1 = a_2$), completely breaking the 3D elliptic/rational mechanism. (Note: BEU's 14/16 pseudo-4-cube on line 1803 has $a_0 + a_4 = -81{,}581{,}759 < 0$, a negative entry.)
- **Empirical 4D frontier:** BEU checked 0 reduced 4D cubes for $a_0, a_1 < 10^8$ (4,644 3D cubes); our Track 3 solver (`src/hilbert_cube_search.cpp`, `results/hilbert_cubes_summary.json`) independently certified **0 reduced 4D cubes** exhaustively up to max root $R = 75{,}000$ ($5.625 \times 10^9$), unboundedly for all $b_1 \le 4 \times 10^7$, and across unbounded $b_4 \in \mathbb{Z}$ extensions of all 3,542 reduced 3D cubes with $R \le 12{,}000$ (plus 687 targeted smooth-step 3D cubes up to $b_1 \le 1.99 \times 10^{11}$).

### 7.3 Exact Algebraic Geometry of the Hilbert-Cube Variety $V_d \subset \mathbb{P}^{2^d - 1}$
- **Kodaira dimension (proving general type for ALL $d \ge 4$):**
  - $V_2 \cong \mathbb{P}^1 \times \mathbb{P}^1$ (rational); $V_3$ is a nodal Calabi–Yau 3-fold (96 isolated ODPs over 12 points).
  - For $d = 4$, the branch arrangement $\mathcal{A}_4$ on $\mathbb{P}^4$ has 120 codim-2 ($s=2$), 160 codim-3 ($s=3$), **100** codim-3 ($s=4$), 80 codim-4 ($s=4$), **40** codim-4 ($s=6$, set $P_{40}$), and **20** codim-4 ($s=8$, set $Z$). Two singular lines intersect only at $Z \cup P_{40}$, so the 2-step De Concini–Procesi resolution $Y = \mathrm{Bl}_{\bigsqcup \widetilde{\ell}_m}\mathrm{Bl}_{Z \cup P_{40}}\mathbb{P}^4$ has SNC branch divisor, canonical abelian-quotient singularities on $\overline{V}_4$ (Reid–Tai age $\ge 1$), and big canonical divisor $K_{\overline{V}_4} = \pi_Y^*(\sigma^*(3H) - \frac{1}{2}\sum E_j + \frac{1}{2}\sum F_k + \frac{1}{2}\sum G_m)$ (using $h^0(\mathbb{P}^4, \mathcal{I}_Z(3)) = 15$), proving **$\kappa(\widetilde{V}_4) = 4$**.
  - For all $d \ge 5$, the $(2d+3)$-hyperplane sub-arrangement $\mathcal{B}_d \subset \mathcal{A}_d$ given by $\{0\} \cup \{e_1,\dots,e_d\} \cup \{e_i + e_{i+1}\} \cup \{\mathbf{1}, e_1+e_3\}$ has every codim-$r$ ($r \ge 2$) flat satisfying $s(F) \le 2r - 1$ (discrepancy $\ge 0$), so $\kappa(\widetilde{V}(\mathcal{B}_d)) = d$ and hence **$\kappa(\widetilde{V}_d) = d$ for every $d \ge 4$**.
- **Zero irregularity ($q(\widetilde{V}_d) = 0$ for all $d \ge 2$):** A general 2-plane $L \cong \mathbb{P}^2 \subset \mathbb{P}^d$ avoids all codim-$\ge 3$ singular flats, so $\pi^{-1}(L)$ is a smooth irreducible $(\mathbb{Z}/2)^{2^d-1}$-cover of $\mathbb{P}^2$ branched along $2^d$ nodal lines with $h^1(\pi^{-1}(L), \mathcal{O}) = 0$. Since these surfaces sweep out a Zariski-open dense subset of $\widetilde{V}_d$, $\operatorname{Alb}(\widetilde{V}_d) = 0$ and $q(\widetilde{V}_d) = 0$, blocking direct Faltings/Chabauty/descent maps from $V_d$ to curves of genus $\ge 1$ or abelian varieties.
- **Quadric ideal & degenerate loci on $V_4$:**
  - $H^0(\mathbb{P}^{15}, \mathcal{I}_{V_4}(2)) = \mathrm{RM}(1,4)^\perp$ (dimension 11, minimum weight 4) contains **0 rank-3 quadrics** (no 3 vertices of $\{0,1\}^4$ are collinear) and **exactly 100 rank-4 quadrics** ($24 + 48 + 28 = 100$ parallelograms).
  - Only the **4** coordinate hyperplanes $a_i = 0$ ($i = 1,2,3,4$) collapse to 8 forms and lift to copies of $V_3$; the **6** hyperplanes $a_i + a_j = 0$ collapse to 12 distinct forms ($K = +2H$ on $\mathbb{P}^3$) and lift to **general-type 3-folds**, not $V_3$.
- **Zero local and Brauer–Manin obstructions:** For any finite set of primes $S$ and any $d$, $(1; 8P, 16P, \dots, 2^{d+2}P)$ ($P = \prod_{p \in S} p$) is locally a cube of squares everywhere in $S \cup \{\infty\}$. Approximating the smooth point $(10^2; 2400, 4389, 8736, 0) \in V_4^{\mathrm{sm}}(\mathbb{Q})$ at all places $v \le \infty$ kills $\mathrm{Br}(\widetilde{V}_4)$, and Harari's formal lemma (1994) rules out ramified obstructions in $\mathrm{Br}(V_4^\circ)$.

### 7.4 Sharpened Solymosi Finiteness Reduction
For positive generators $0 < b_1 < \dots < b_d$, the generating polynomial $\prod_{i=1}^d (1 + T^{b_i}) = \sum_{h \in H - b_0} T^h \in \mathbb{Z}[T]$ uniquely determines the multiset $\{b_1,\dots,b_d\}$, tightening the combinatorial finiteness bound to $|A_{d-1}| \le 4^{d-1} + R \cdot d(d-1)$ (where $R$ is the number of primitive reduced non-degenerate $d$-cubes in $\mathcal{S}$).

### 7.5 Sharpest Conditional Reduction & Why Disproof Is Equally Blocked
- Every genus-2 curve $C_{\alpha,\beta,\gamma}: y^2 = (x^2+\alpha)(x^2+\beta)(x^2+\gamma)$ in Solymosi's cube reduction ($\gamma = \alpha+\beta$) AND in Shkredov–Solymosi's Theorem `t:E_squares` is bielliptic with $\operatorname{Jac}(C_{\alpha,\beta,\gamma}) \sim_{(2,2)} E_1 \times E_2$, where both $E_1: Y^2 = (u+\alpha)(u+\beta)(u+\gamma)$ and $E_2: V^2 = (U+\beta\gamma)(U+\alpha\gamma)(U+\alpha\beta)$ have full rational 2-torsion $(\mathbb{Z}/2)^2$.
- Combined with **Dimitrov–Gao–Habegger (2021, *Ann. of Math.* 194)** ($\#C(\mathbb{Q}) \le c(g)^{1 + \rho}$), **uniform boundedness of Mordell–Weil ranks for $(\mathbb{Z}/2)^2$-torsion elliptic curves over $\mathbb{Q}$** (current record: rank 15 by X. Li, 2026; prior record: rank 14 by Noam Elkies) implies $d = O(1)$, Shkredov–Solymosi's $|A+A| \gg |A|^{4/3}\exp(\Omega(\log^\alpha |A|))$, and Ben Green's Open Problem 60.
- Conversely, **disproving Problem 60** would simultaneously refute Bombieri–Lang, refute Caporaso–Harris–Mazur for genus 2, prove unbounded $(\mathbb{Z}/2)^2$-torsion elliptic curve ranks over $\mathbb{Q}$, and force arbitrarily high-dimensional reduced Hilbert cubes of squares.

---

## 8. Remaining Open Questions & Sharpest Research Vectors

- **Low-degree curves inside $V_4^\circ$:** While $\kappa(\widetilde{V}_d) = d$ ($\forall d \ge 4$) and $q(\widetilde{V}_d) = 0$ block maps *from* $V_d$ to curves of genus $\ge 1$, we have not ruled out rational or elliptic curves mapping *into* $V_4^\circ$ via intersections of its 100 rank-4 quadrics (which could produce an infinite family of reduced 4D Hilbert cubes).
- **Existence of a single reduced 4D Hilbert cube:** Open past $R = 75{,}000$ / $b_1 \le 4 \times 10^7$; testable via targeted positive-$X$ elliptic $2\mathcal{G}$ extensions on BEU's rational 3D surface `a1a2a3a4solution`.
- **Exact $g(8)$:** Narrowed to $22 \le g(8) \le 26$ (now that exact $g(7) = 19$ is solved).
- **Asymptotic upper-bound optimality & odd $k$-th powers:** No construction beating Landau's $O(|A|^2 / \sqrt{\log |A|})$ is known; best unconditional $Q_3(N)$ bounds for cubes remain unverified beyond Darmon–Merel + Kelley–Meka/Bloom–Sisask.
- **Immediate formal vector:** Submit lint-valid 2-hypothesis Lean 4.33.1 reductions (`reductions/Green60.green_60.R1.lean` + unconditional proof `proofs/Green60.green_60.R1.H1.lean`, and `R2`) in `~/open-math-agents` (detailed in [plan.md](plan.md)).
