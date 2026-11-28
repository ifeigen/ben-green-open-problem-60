# Deep Research Report: Ben Green's Open Problem 60 (Sumsets of Squares)

**Top-line summary:** Ben Green's Open Problem 60 asks whether an absolute constant $c > 0$ exists such that every finite set of squares $A \subset \mathbb{N}$ ($|A| \ge 2$) satisfies $|A+A| \ge |A|^{1+c}$. The best unconditional bound is $|A+A| \ge |A|\exp(\Omega((\log |A|)^{1/6 - o(1)}))$ via Sanders' Konyagin-improved Freiman theorem (2013) plus Bombieri–Zannier (2002), while Shkredov–Solymosi (2021) reaches $|A+A| \gg |A|^{4/3}\exp(\Omega(\log^\alpha |A|))$ ($\alpha < 1/11$) conditionally on Bombieri–Lang; for small $k = |A|$, we prove $g(5) = 12$, $g(6) = 15$, and $g(k) \ge 3k - 2$ for all $k \ge 7$, and lower the workspace records to $g(7) \le 21$ and $g(8) \le 26$.

---

## 1. Problem Statement & Lean 4 Formalization

- **Source:** Ben Green, [*100 Open Problems*](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf), Problem 60 (pp. 29–30):
  > *Is there an absolute constant $c > 0$ such that, if $A \subset \mathbb{N}$ is a set of squares of size at least $2$, then $|A + A| \ge |A|^{1+c}$?*
- **Stronger conjecture (Ruzsa):** $|A + A| \gg_\varepsilon |A|^{2-\varepsilon}$ for every $\varepsilon > 0$ ([Cilleruelo & Granville, arXiv:math/0608109](https://arxiv.org/abs/math/0608109), Conjecture 5).
- **Lean 4 formalization** ([lefttosolve.com/p/Green60.green_60](https://lefttosolve.com/p/Green60.green_60), tracked in [../openproblems.md](../openproblems.md)):
  ```lean
  theorem Opn.green_60 :
      ∃ c > (0 : ℝ), ∀ (A : Finset ℕ), (∀ a ∈ A, IsSquare a) → 2 ≤ A.card →
        ((A + A).card : ℝ) ≥ (A.card : ℝ) ^ (1 + c) := by sorry
  ```
  Because `0 : ℕ` satisfies `IsSquare 0`, allowing $0 \in A$ matches the Lean target. This does not change the asymptotic truth value, and all small-$k$ bounds in Section 5 hold with $0 \in A$ permitted.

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
3. **Bombieri–Lang / Uniformity Conjecture $\implies$ $|A+A| \gg |A|^{4/3}\exp(\Omega(\log^\alpha |A|))$:**
   - **Cilleruelo–Granville (2007)** ([arXiv:math/0608109](https://arxiv.org/abs/math/0608109), Thm. `BombLang`): Applying Caporaso–Harris–Mazur (1997) to the genus-2 curve $y^2 = \prod_{i=1}^5 (x - a_i^2)$ yields $\sum_n r_{A+A}(n)^5 \ll |A|^5 \implies E(A) \ll |A|^{11/4} \implies |A+A| \gg |A|^{5/4}$.
   - **Shkredov–Solymosi (2020/2021)** ([arXiv:2005.11559](https://arxiv.org/abs/2005.11559), *SIAM J. Discrete Math.* 35(1), 307–321, Lemma 1 & Thm. `t:E_squares` — **current conditional state of the art**): Four shifts $x^2, x^2+\alpha, x^2+\beta, x^2+\gamma \in A$ already produce a genus-2 curve $y^2 = (x^2+\alpha)(x^2+\beta)(x^2+\gamma)$, bounding the 4th additive energy $E_4(A) = \sum_x r_{A-A}(x)^4 \ll |A|^4$. Hölder immediately gives $E(A) \ll |A|^{8/3}$ and $|A \pm A| \gg |A|^{4/3}$; combining this with incidence geometry and higher-energy structure theorems gives, for every $\alpha < 1/11$,
     $$E(A) \ll |A|^{8/3}\exp\big(-O(\log^\alpha |A|)\big), \qquad |A+A| \gg |A|^{4/3}\exp\big(\Omega(\log^\alpha |A|)\big).$$
     They also prove a multidimensional GAP bound $|A \cap H| \ll 8^d |H|^{\frac{3}{4} - \frac{3}{32d+4}}$ for balanced proper $d$-dimensional GAPs $H$.
4. **Solymosi's Hilbert Cube Conjecture $\implies$ Problem 60:**
   An affine/Hilbert $d$-cube is $\{b_0 + \sum_{i \in I} b_i : I \subseteq \{1,\dots,d\}\}$ of size $2^d$. Solymosi (2007; [arXiv:math/0608109](https://arxiv.org/abs/math/0608109), §3) proved that if $|A+A| \ll_d |A|^{1 + \frac{1}{2^{d-1}-1}}$, then $A$ contains many $d$-cubes. Ruling out $d$-cubes of squares for *any* fixed $d$ proves Problem 60 with $c = \frac{1}{2^{d-1}-1}$.
   - **Current status:** [Bremner, Elsholtz & Ulas (arXiv:2604.05459)](https://arxiv.org/abs/2604.05459) (Apr 2026) proved there are $\gg N^{1/4}$ reduced 3D Hilbert cubes in $\mathcal{S} \cap [0, N]$; [Dietmann & Elsholtz (arXiv:1510.05260)](https://arxiv.org/abs/1510.05260) (*Rev. Mat. Iberoam.* 31(4), 2015) proved the maximum dimension in $\mathcal{S} \cap [1, N]$ is $O(\log\log N)$. Whether a single reduced 4D Hilbert cube of squares exists is open.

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

- **Asymptotic upper bounds for squares:** Consecutive squares $A_k = \{1^2, \dots, k^2\}$ satisfy $|A_k + A_k| \asymp k^2 / \sqrt{\log k}$ (Landau 1908) and $E(A_k) \asymp k^2 \log k$. Restricting roots to $\gcd(x, 6) = 1$ (so $x^2 \equiv 1 \pmod{24}$) or $\gcd(x, 30) = 1$ lowers the leading constant (at $k = 400$: $51{,}420 \to 46{,}729 \to 44{,}164$) without changing the $\Theta(k^2 / \sqrt{\log k})$ order.
- **Difference sets & $h$-fold sumsets:** By Plünnecke–Ruzsa, $|A+A| \ge |A|^{1+c}$ is equivalent (up to changing $c$) to $|A-A| \ge |A|^{1+c'}$ and to $|hA| \ge |A|^{1+c_h}$ for any fixed $h \ge 2$.
- **Higher $k$-th powers ($k \ge 3$):**
  - *Unconditional:* Polynomial sumset growth $|A+A| \ge |A|^{1+c}$ remains open for all $k \ge 3$. For even $k = 2m$, every $k$-th power is a square, giving $|A+A| \ge |A|\exp(\Omega((\log |A|)^{1/6 - o(1)}))$.
  - *Conditional on Bombieri–Lang* ([arXiv:2005.11559](https://arxiv.org/abs/2005.11559), §6): For cubes ($k = 3$), genus-4 curves give $E_3(A) \ll |A|^3$ and $|A+A| \gg |A|^{3/2}\exp(\Omega(\log^\alpha |A|))$ ($\alpha < 1/11$). For $k \ge 4$, curves $y^k = x^k + a$ have genus $\binom{k-1}{2} \ge 3$, giving optimal $E(A) \ll_k |A|^2$ and $|A+A| \gg_k |A|^2$.

---

## 5. Exact Small-$k$ Frontier & Workspace Audit

Let $g(k) = \min\{|A+A| : A \subset \{n^2 : n \in \mathbb{N}\},\; |A| = k\}$ (allowing $0^2 \in A$).

### Proven Exact Values & General Lower Bound
1. **$g(2) = 3$, $g(3) = 5$, $g(4) = 8$:** Exact ($g(4) > 7$ by Fermat's no-4-AP theorem; attained by $\{7, 13, 17, 23\}^2$).
2. **$g(5) = 12$:** If $|A+A| \le 11 = 3(5) - 4$, Freiman's $3k-4$ theorem puts $A$ in an AP of length $\le 7$. By [González-Jiménez & Xarles (arXiv:1301.5122)](https://arxiv.org/abs/1301.5122) (which allows $0 = 0^2$), $Q(7) = Q(7; 24, 1) = 4 < 5$, contradiction. Attained by $\{1, 7, 11, 13, 17\}^2$.
3. **$g(6) = 15$:** If $|A+A| \le 14 = 3(6) - 4$, Freiman's $3k-4$ theorem puts $A$ in an AP of length $\le 9$, but $Q(9) = Q(9; 24, 1) = 5 < 6$. Attained by the $3 \times 2$ GAP $\{1, 23, 29, 37, 41, 47\}^2 = \{1^2, 29^2, 41^2\} + \{0, 528\}$.
4. **$g(k) \ge 3k - 2$ for all $k \ge 7$:** If $|A| = k \ge 7$ and $|A+A| \le 3k - 3$, Freiman's $3k-4$ and $3k-3$ theorems (Freiman 1959; [Jin, arXiv:1308.0741](https://arxiv.org/abs/1308.0741)) force either:
   - $A = I_0 \cup I_1$ is a bi-arithmetic progression (impossible since $\max(|I_0|, |I_1|) \ge \lceil k/2 \rceil \ge 4$ gives a 4-AP of squares); or
   - $A$ lies in an AP of length $\le 2k - 1$. For $7 \le k \le 26$ ($2k - 1 \le 51$), `arXiv:1301.5122` directly gives $Q(2k-1) = Q(2k-1; 24, 1) < k$. For $N = 2k - 1 \ge 53$, write $N = 13m + r$ with $m \ge 4$ and $0 \le r \le 12$; using $Q(13) = 6$ and checking $Q(r)$ for every $0 \le r \le 12$ (including $Q(5) = 4$, attained by $\{7, 13, 17, 23\}^2$), $\max_{0 \le r \le 12}(2Q(r) - r - 1) = 2 < 4 \le m$, so $2Q(N) \le 12m + 2Q(r) \le 2k - 2 < 2k$, hence $Q(2k-1) < k$.

### Small-$k$ Frontier Table (Independently Verified)

| $k$ | Consecutive $\{1..k\}^2$ | [explore_squares.py](explore_squares.py) | Proven Bounds / Best Known | Verified Witness $\sqrt{A}$ | $\frac{\log \|A+A\|}{\log k}$ |
|---:|---:|---:|---|---|---:|
| 3 | 6 | 5 | **$g(3) = 5$ (exact)** | `{1, 5, 7}` | 1.4650 |
| 4 | 10 | 8 | **$g(4) = 8$ (exact)** | `{7, 13, 17, 23}` | 1.5000 |
| 5 | 15 | 12 | **$g(5) = 12$ (exact)** | `{1, 7, 11, 13, 17}` | 1.5440 |
| 6 | 21 | 16 | **$g(6) = 15$ (exact)** | `{1, 23, 29, 37, 41, 47}` | 1.5114 |
| 7 | 27 | 22 | **$19 \le g(7) \le 21$ (new record)** | `{1, 7, 11, 13, 17, 19, 23}` | 1.5646 |
| 8 | 34 | 27 | **$22 \le g(8) \le 26$ (new record)** | `{1, 23, 29, 37, 41, 47, 67, 73}` or `{1, 11, 23, 29, 31, 37, 41, 47}` | 1.5668 |

*Note:* Both $k=8$ records of $26$ beat the 3D Hilbert cube bound $3^3 = 27$ by using three parallel AP tracks of step $840$. Meanwhile, a non-trivial $3 \times 3$ GAP of squares is equivalent to a $3 \times 3$ magic square of squares ([arXiv:math/0608109](https://arxiv.org/abs/math/0608109), §8), a famous open problem.

### Workspace Audit
- [README.md](README.md) only mentions Chang's $\log^c$ bound and omits Schoen (2011), Sanders (2012/2013), Shkredov–Solymosi (2021), and the exact small-$k$ frontier.
- [explore_squares.py](explore_squares.py) advertises an exact search and Gaussian-integer construction in its docstring that are not yet implemented, defines an unused `additive_energy` helper, and misses the $k=6, 7, 8$ records (`15, 21, 26`).

---

## 6. Principal Proof Obstructions

1. **Hard $\exp(c\sqrt{\log |A|})$ Barrier for Freiman + 1D-AP Slicing:** Even assuming *both* full PFR over $\mathbb{Z}$ ($d = O(\log K)$) and Rudin's conjecture ($Q(L) = O(\sqrt{L})$), slicing a $d$-dimensional GAP along its longest side $L_1 \ge |P|^{1/d}$ only yields $\frac{1}{2d}\log |A| \le O(\log K) \implies K \ge \exp(c\sqrt{\log |A|})$. When $K = |A|^c$, $d = O(c\log |A|)$ allows constant side lengths $|P|^{1/d} = O_c(1)$, giving no growing 1D AP. Breaking this unconditionally requires either a dimension-independent multidimensional GAP bound $|P \cap \mathcal{S}| \le C^d |P|^{1 - c_0}$ or a method that bypasses Freiman's theorem.
2. **Necessity of Deep Diophantine Geometry:** Because $|A+A| \ge |A|^{1+c} \implies Q(N) \ll N^{\frac{1}{1+c}}$, any proof of Problem 60 must implicitly yield a power saving for squares in APs.
3. **Why Uniform Mordell–Lang Is Not Enough:** Uniform Mordell–Lang (Dimitrov–Gao–Habegger 2021; Kühne 2021) bounds $\#C(\mathbb{Q}) \le c(g)^{1 + \operatorname{rank}(J_C(\mathbb{Q}))}$. Making Cilleruelo–Granville or Shkredov–Solymosi unconditional requires removing the Jacobian-rank dependence for genus-2 families such as $y^2 = (x^2+\alpha)(x^2+\beta)(x^2+\gamma)$, which remains wide open.
4. **Failure of Convexity Methods:** Arbitrary subsets of squares are not convex sequences (e.g. $\{1^2, 10^2, 11^2\}$ has decreasing gaps $99, 21$; $\{1^2, 5^2, 7^2\}$ has equal gaps $24, 24$), disqualifying Elekes–Nathanson–Ruzsa convexity sumset bounds.
5. **Hilbert Cube & Sum-Product Bottlenecks:** Ruling out $d$-dimensional Hilbert cubes of squares for any fixed $d \ge 4$ is open, and Chang's energy route is strictly harder than the open Erdős–Szemerédi sum-product conjecture over $\mathbb{Z}$.

---

## 7. Unresolved Questions & Gaps

- **Asymptotic upper-bound optimality:** No construction beating Landau's $O(|A|^2 / \sqrt{\log |A|})$ (or $E(A) \gg |A|^2 (\log |A|)^{1+\delta}$) was found, nor a proof that consecutive squares $\{1^2, \dots, k^2\}$ are asymptotically extremal up to constants.
- **Best unconditional exponent for odd $k$-th powers ($Q_3(N)$):** The exact best unconditional bound for cubes in APs (and hence $|A+A|$ for cubes) beyond Darmon–Merel + Kelley–Meka/Bloom–Sisask was not exhaustively verified.
- **Exact $g(7)$ and $g(8)$:** Currently narrowed to $19 \le g(7) \le 21$ and $22 \le g(8) \le 26$; settling exact $g(7)$ requires ruling out $19$ and $20$ via Freiman $3k-2$/$3k-1$ structural classifications plus elliptic-curve constraints.
- **Post-2021 conditional improvements:** No post-2021 improvement to Shkredov–Solymosi's conditional $|A+A| \gg |A|^{4/3}\exp(\Omega(\log^\alpha |A|))$ was found on arXiv or open web indexes, though paywalled MathSciNet/zbMATH citation graphs could not be swept exhaustively.
