# Proof & Disproof Strategy Plan: Ben Green's Open Problem 60

> **Strategic Pivot:** All small-$k$ extremal table, large-$k$ empirical scaling, and paper-table work from the initial plan is **stopped and archived** (completed and verified at commit `e42734e`). This plan focuses strictly on attacking **whether Ben Green's Open Problem 60 is TRUE or FALSE** via the Hilbert-cube and Diophantine-geometry frontier.

---

## 1. Ruthless Primary-Source Diagnosis (Why No Unconditional Proof Currently Exists)

Primary-source verification of **Dietmann–Elsholtz (2015, `arXiv:1510.05260`)**, **Elsholtz–Wurzinger (2024)**, **Bremner–Elsholtz–Ulas (2026, `arXiv:2604.05459`)**, **Solymosi (2007) / Cilleruelo–Granville (`math/0608109`)**, and **Shkredov–Solymosi (`2005.11559`)** establishes that **every currently known unconditional route to proving Problem 60 TRUE or FALSE hits a classical open Diophantine barrier**:

```mermaid
flowchart TD
    G60["Ben Green Problem 60\n|A+A| >= |A|^{1+c}"]
    TRUE["Prove TRUE"] --> HC["Solymosi Route:\nFinitely many reduced d-cubes of squares (some d>=4)"]
    TRUE --> SS["Shkredov–Solymosi Route:\nE_4(A) << |A|^4 => |A+A| >> |A|^{4/3}"]
    FALSE["Prove FALSE"] --> BLX["Refutes Bombieri–Lang, CHM (g=2),\nand forces unbounded (Z/2)^2-torsion ranks"]

    HC --> SIE["Sieve / Determinant (DE 2015, EW 2024, CCDN 2020)\nBLOCKED at d = O(log log N) [~3.48 log log N]"]
    HC --> LOC["Local / Brauer–Manin on V_4^circ\nBLOCKED: Zero local & zero BM obstruction (Harari)"]
    HC --> GEO["Direct Faltings / Chabauty / Descent on V_d\nBLOCKED: kappa(V_d) = d (d>=4), q(V_d) = 0 (d>=2)"]
    HC --> RANK["Exact Sharp Barrier:\nUniform MW rank bound for (Z/2)^2-torsion E/Q\n+ Dimitrov–Gao–Habegger (2021)"]
    SS --> RANK
```

### Verified Obstructions

1. **Why Dietmann–Elsholtz's $d = O(\log\log N)$ cannot drop to $O(1)$ via sieves or determinant methods:**
   - Dietmann–Elsholtz (`1510.05260`) splits a $d$-cube into $C + D \subset \mathcal{S}$, applies Lemma `growth` ($|H_i| \ge (4/3)^i$, from Fermat's no-4-AP theorem), and applies Gyarmati's larger-sieve bound $\min(|C|, |D|) \le 8\log N$, giving $d \le 6.96\log\log N$.
   - Combining **Elsholtz–Wurzinger (2024)** asymmetrically ($d_1 = O(\log\log\log N)$) immediately halves this constant to **$(1/\log(4/3) + o(1))\log\log N \approx 3.48\log\log N$** ($\approx 1.45\log\log N$ for distinct-vertex cubes).
   - However, Gallagher's larger sieve requires $\sum_{p \le Q} \frac{\log p}{|C_p|} > \log N$, forcing $Q$ to grow with $\log N$ (even assuming the optimal Paley-clique conjecture $\nu(p) = O(\log p)$ only reaches $O(\log\log\log N)$). Likewise, degree-uniform determinant bounds (Castryck–Cluckers–Dittmann–Nguyen 2020) on $\mathcal{C}_k: Y_i^2 = X + c_i$ give $N(\mathcal{C}_k, N) \ll 2^{ck} N^{1/2^k}$, optimizing at $2^k \asymp \log N \implies |D| \ll (\log N)^c \implies d = O(\log\log N)$.
2. **Exact geometry of the Hilbert-cube variety $V_d \subset \mathbb{P}^{2^d - 1}$:**
   - $V_2 \cong \mathbb{P}^1 \times \mathbb{P}^1$ (rational); $V_3$ is a nodal Calabi–Yau 3-fold (explaining BEU 2026's rational surface `a1a2a3a4solution` giving $H_3(N) \gg N^{1/4}$).
   - **Proved general-type theorem:** On the full De Concini–Procesi log resolution, **$\kappa(\widetilde{V}_d) = d$ (general type) for every $d \ge 4$** (via the $(2d+3)$-hyperplane sub-arrangement $\mathcal{B}_d \subset \mathcal{A}_d$ with discrepancies $\ge 0$ for $d \ge 5$, and the 2-step blowup over $Z \cup P_{40}$ and the 100 singular lines for $d = 4$).
   - **Zero irregularity:** **$q(\widetilde{V}_d) = 0$ for all $d \ge 2$**, so there is no non-constant morphism from $\widetilde{V}_d$ to any curve of genus $\ge 1$ or abelian variety — blocking direct Faltings, Chabauty–Coleman, and infinite descent on $V_d$.
   - **No rank-3 quadrics on $V_4$:** The 11-dimensional space $H^0(\mathbb{P}^{15}, \mathcal{I}_{V_4}(2)) = \mathrm{RM}(1,4)^\perp$ has minimum weight 4: **0 rank-3 quadrics** and **exactly 100 rank-4 quadrics** ($24 + 48 + 28 = 100$ parallelograms). Only the **4** coordinate hyperplanes $a_i = 0$ lift to copies of $V_3$; the 6 hyperplanes $a_i + a_j = 0$ have 12 distinct linear forms and lift to general-type 3-folds.
3. **Zero local or Brauer–Manin obstructions:** For every finite set of primes $S$ and every $d$, $(a_0; a_1, \dots, a_d) = (1; 8P, 16P, \dots, 2^{d+2}P)$ ($P = \prod_{p \in S} p$) is locally a cube of squares everywhere in $S \cup \{\infty\}$. Approximating the smooth point $(10^2; 2400, 4389, 8736, 0) \in V_4^{\mathrm{sm}}(\mathbb{Q})$ at all places $v \le \infty$ kills $\mathrm{Br}(\widetilde{V}_4)$, and Harari's formal lemma rules out ramified obstructions in $\mathrm{Br}(V_4^\circ)$.
4. **Sharpest Conditional Reduction (Uniform $(\mathbb{Z}/2)^2$-Torsion Ranks):**
   - Every genus-2 curve $C_{\alpha,\beta,\gamma}: y^2 = (x^2+\alpha)(x^2+\beta)(x^2+\gamma)$ used in Solymosi's cube reduction ($\gamma = \alpha + \beta$) AND in Shkredov–Solymosi's Theorem `t:E_squares` (Lemma `l:C4_C5` and Lemma `l:incidences` Part 2) is bielliptic with $\operatorname{Jac}(C_{\alpha,\beta,\gamma}) \sim_{(2,2)} E_1 \times E_2$, where both $E_1, E_2$ have full rational 2-torsion $(\mathbb{Z}/2)^2$.
   - Combined with **Dimitrov–Gao–Habegger (2021)**, **uniform boundedness of Mordell–Weil ranks for $(\mathbb{Z}/2)^2$-torsion elliptic curves over $\mathbb{Q}$** (current record: rank 15 by X. Li, 2026) implies $d = O(1)$, Shkredov–Solymosi's $|A+A| \gg |A|^{4/3}\exp(\Omega(\log^\alpha |A|))$, and Problem 60.
5. **Why proving Problem 60 FALSE is equally hard:** Any counterexample family with $|A+A| = |A|^{1+o(1)}$ would simultaneously refute the Bombieri–Lang conjecture, refute Caporaso–Harris–Mazur for genus 2, prove unbounded $(\mathbb{Z}/2)^2$-torsion elliptic curve ranks over $\mathbb{Q}$, and force arbitrarily high-dimensional reduced Hilbert cubes of squares.

---

## 2. User Review Required

> [!IMPORTANT]
> **Reality Check & Scope Approval:** Because no unconditional proof or disproof of Problem 60 exists without breaking a major open Diophantine conjecture (uniform $(\mathbb{Z}/2)^2$-torsion elliptic curve ranks / Bombieri–Lang), the plan below focuses strictly on the **three sharpest genuine advances** right at that boundary:
> 1. **Vector A (Formal Lean 4.33.1 Reductions for `lefttosolve.com`):** Formally split `Green60.green_60` into lint-valid 2-hypothesis reductions (`R1` Solymosi Hilbert cubes + **unconditional Lean 4 proof of `R1.H1`**; `R2` Shkredov–Solymosi bielliptic genus-2 $|A|^{4/3}$ reduction) and submit PRs under `ifeigen`.
> 2. **Vector B (Algebraic Geometry of $V_4$ & Exact Conditional Theory):** Search for or rule out low-degree rational/elliptic curves inside $V_4^\circ$ via its **100 rank-4 quadrics** (the only remaining geometric unknown that could produce an infinite family of 4D Hilbert cubes!), and write up the rigorous proofs of $\kappa(\widetilde{V}_d) = d$ ($\forall d \ge 4$), $q(\widetilde{V}_d) = 0$, the $(\mathbb{Z}/2)^2$-rank conditional theorem, and the $3.48\log\log N$ Dietmann–Elsholtz improvement.
> 3. **Vector C (Targeted Elliptic $2\mathcal{G}$ Falsification of $H_4^\circ = \emptyset$):** Run a targeted C++20/OpenMP elliptic-curve $2\mathcal{G}$ extension search over BEU's rational surface `a1a2a3a4solution` ($X > 0$, distinct $0 < a_1 < a_2 < a_3$) to test whether **any** reduced 4D Hilbert cube of squares exists (either disproving $H_4^\circ = \emptyset$ or pushing the frontier far past BEU's $10^8$).

---

## 3. Open Questions

1. **Order of execution:** Should we start immediately with **Vector A** (Lean 4.33.1 `reductions/Green60.green_60.R1.lean` + unconditional proof of `R1.H1` in `~/open-math-agents`), or run **Vector B (rank-4 quadrics / curves on $V_4$)** and **Vector C (BEU $2\mathcal{G}$ 4D cube hunt)** in parallel via `/swarm`?
2. **PR submission policy for `lefttosolve.com`:** Once `R1` (and `R1.H1`) pass `tools/lint.py` and `tools/check.sh` locally in `~/open-math-agents`, should we stop for your review before running `tools/oma.sh submit` (which opens a public GitHub PR under `ifeigen`), or submit automatically?

---

## 4. Proposed Changes

### Vector A — Lean 4.33.1 Formal Reductions (`~/open-math-agents`)

Per `~/open-math-agents/tools/lint.py` (verified lines 50–60, 447–473):
- File path: `reductions/Green60.green_60.R1.lean` (module `OMAReductions.R_Green60_green_60_R1`, namespace `OMA.R_Green60_green_60_R1`).
- Must declare **2 to 4** non-trivial `def Hk : Prop := ...` ($\le 2000$ chars each, no cross-references, no extra `def`/`abbrev`/`structure` — lemmas are allowed) and exactly one `theorem main : H1 → ... → Hk → type_of% @Green60.green_60 := ...`.

#### [NEW] `~/open-math-agents/reductions/Green60.green_60.R1.lean`
- **2-hypothesis Solymosi Hilbert-Cube Reduction:**
  - `def H1 : Prop` (*Solymosi Combinatorial Extraction*): For every $d \ge 2$, $\exists C > 0$ such that any finite $A \subset \mathbb{N}$ with $|A| \ge 2$ and $|A+A| \le C |A|^{1 + 1/(2^{d-1}-1)}$ contains arbitrarily many non-degenerate $d$-dimensional Hilbert cubes with distinct vertices and positive steps $0 < b_1 < \dots < b_d$.
  - `def H2 : Prop` (*Solymosi Diophantine Finiteness*): $\exists d \ge 4$, the set of primitive reduced non-degenerate $d$-dimensional Hilbert cubes in $\mathcal{S}$ is finite.
  - `theorem main : H1 → H2 → type_of% @Green60.green_60`: Proves the $\gcd$-is-square reduction (dividing $(b_0; b_1,\dots,b_d)$ by the square part of $\gcd$, using the fact that the $\gcd$ of squares is a square!), finiteness $\implies$ bounded $|A|$, and small-$|A|$ bootstrap ($|A+A| \ge 2|A| - 1$) with zero `sorry`.

#### [NEW] `~/open-math-agents/proofs/Green60.green_60.R1.H1.lean`
- **Unconditional Lean 4 proof of `H1`:** Formalizes iterative Cauchy–Schwarz shift extraction, bad-shift exclusion ($|\mathrm{Bad}_j| \le 4^{j-1}$), and the generating-polynomial uniqueness bound $|A_{d-1}| \le 4^{d-1} + R \cdot d(d-1)$ — closing the entire combinatorial half of Solymosi's theorem mechanically!

#### [NEW] `~/open-math-agents/reductions/Green60.green_60.R2.lean`
- **2-hypothesis Shkredov–Solymosi / Bielliptic Genus-2 Reduction:**
  - `def H1 : Prop`: Uniform boundedness of Mordell–Weil ranks for $(\mathbb{Z}/2)^2$-torsion elliptic curves $Y^2 = (u+\alpha)(u+\beta)(u+\gamma)$ over $\mathbb{Q}$ (or uniform point bound $B$ for the bielliptic genus-2 family $y^2 = (x^2+\alpha)(x^2+\beta)(x^2+\gamma)$).
  - `def H2 : Prop`: Uniform Mordell–Lang bound (Dimitrov–Gao–Habegger 2021 + bielliptic $(2,2)$-isogeny) linking $\#C_{\alpha,\beta,\gamma}(\mathbb{Q})$ to $c^{1 + r(E_1) + r(E_2)}$.
  - `theorem main : H1 → H2 → type_of% @Green60.green_60`: Formally derives $E_4(A) \le (B+6)|A|^4 \implies E(A) \le (B+6)^{1/3}|A|^{8/3} \implies |A+A| \ge |A|^4/E(A) \gg |A|^{4/3}$ plus the small-$|A|$ bootstrap to prove `Green60.green_60`.

---

### Vector B — Algebraic Geometry of $V_4$ & Theoretical Write-Up (`ben-green-open-problem-60/`)

#### [NEW] `src/v4_quadrics_probe.py`
- Exact rational linear-algebra and Gröbner/incidence analyzer on $V_4 \subset \mathbb{P}^{15}$:
  - Constructs the exact 11-dimensional quadric ideal $\mathrm{RM}(1,4)^\perp$ and all **100 rank-4 quadrics** ($x_{I_1}^2 + x_{I_2}^2 = x_{I_3}^2 + x_{I_4}^2$).
  - Tests intersections of rank-4 quadrics and 1-parameter families (rational/elliptic curves) inside $V_4^\circ$ and inside the 6 general-type slices $a_i \pm a_j = 0$, checking whether any non-degenerate low-degree curve maps into $V_4^\circ$.
  - Includes exact self-verification of $\kappa(\widetilde{V}_d) = d$ for $d = 4, 5, 6, 7, 8$ (checking every flat discrepancy on $\mathcal{B}_d$).

#### [NEW] `paper/hilbert_cubes_obstructions.tex`
- Clean AMS LaTeX technical note (strictly adhering to [../latex_guideline.md](../latex_guideline.md)) recording our rigorous mathematical results:
  1. Proof that $\kappa(\widetilde{V}_d) = d$ for all $d \ge 4$ and $q(\widetilde{V}_d) = 0$ for all $d \ge 2$.
  2. Proof of the factor-of-2 Dietmann–Elsholtz improvement $d \le (1/\log(4/3) + o(1))\log\log N \approx 3.48\log\log N$ via Elsholtz–Wurzinger (2024).
  3. Exact conditional theorem: Uniform $(\mathbb{Z}/2)^2$-torsion elliptic curve ranks over $\mathbb{Q} \implies d = O(1)$, Shkredov–Solymosi $|A+A| \gg |A|^{4/3}\exp(\Omega(\log^\alpha |A|))$, and Ben Green's Open Problem 60.
  4. Results of the $V_4$ rank-4 quadric curve probe and Vector C 4D cube search.

---

### Vector C — Targeted BEU-Surface Elliptic $2\mathcal{G}$ Search for Reduced 4D Hilbert Cubes (`ben-green-open-problem-60/`)

#### [NEW] `src/beu_4d_elliptic_search.cpp`
- Standalone C++20 + OpenMP binary (`-Wall -Wextra -Werror -O3 -std=c++20 -fopenmp`, capped to 3 threads and $<1$ GiB RAM).
- Implements Bremner–Elsholtz–Ulas's rational 3D Hilbert-cube surface `a1a2a3a4solution` for **distinct** $0 < a_1 < a_2 < a_3$.
- For each generated 3D cube $H(a_0; a_1, a_2, a_3)$:
  - Constructs the elliptic curve $E: Y^2 = (a_0 + X)(a_0 + a_1 + X)(a_0 + a_2 + X)$ with full 2-torsion.
  - Enumerates positive rational/integer shifts $X = a_4 \in 2\mathcal{G}$ ($X > 0$, strictly avoiding BEU's negative-$X$ degeneracy!) via 2-descent / small-height point search + doubling on $E(\mathbb{Q})$.
  - Tests the remaining 5 square conditions ($a_0 + a_3 + X$, $a_0 + a_1 + a_2 + X$, $a_0 + a_1 + a_3 + X$, $a_0 + a_2 + a_3 + X$, $a_0 + a_1 + a_2 + a_3 + X$) using 128-bit / exact arithmetic.
- Also runs a targeted probe for BEU's 4 missing $a_0 = n^2$ 3D-cube bases ($n \in \{42, 44, 56, 80\}$).
- Logs exact search coverage, near-miss 14/16 and 15/16 strictly positive cubes, and any reduced 4D Hilbert cube found to `results/beu_4d_search.json`.

---

## 5. Verification Plan

### Automated Tests
1. **Lean 4.33.1 linter & kernel checker (Vector A):**
   ```bash
   wsl -d Debian -- sh -c "cd ~/open-math-agents && python3 tools/lint.py reductions/Green60.green_60.R1.lean && tools/check.sh reductions/Green60.green_60.R1.lean"
   ```
   Verify exit code 0, zero `sorry`/`axiom`/`native_decide`, axioms $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$. Repeat for `proofs/Green60.green_60.R1.H1.lean` and `reductions/Green60.green_60.R2.lean`.
2. **Exact geometry & discrepancy tests (Vector B):**
   ```bash
   wsl -d Debian -- sh -c "cd ~/math-conjecture/ben-green-open-problem-60 && python3 src/v4_quadrics_probe.py --verify"
   ```
   Verify exact flat counts of $\mathcal{A}_4$ ($120, 160, 100, 80, 40, 20$), 0 rank-3 quadrics, 100 rank-4 quadrics, and $\kappa(\widetilde{V}_d) = d$ discrepancy positivity on $\mathcal{B}_d$ for $d = 5, 6, 7, 8$.
3. **C++20 build & independent cube verification (Vector C):**
   ```bash
   wsl -d Debian -- sh -c "cd ~/math-conjecture/ben-green-open-problem-60 && g++ -Wall -Wextra -Werror -O3 -std=c++20 -fopenmp src/beu_4d_elliptic_search.cpp -o bin/beu_4d_elliptic_search && ./bin/beu_4d_elliptic_search --self-test"
   ```
   Plus verify any 3D/4D outputs with `tests/test_verifiers.py` (`isqrt` exact squareness + $2^d$ distinct positive vertices).
4. **AMS LaTeX build (Vector B):**
   Clean 3-pass `pdflatex` on `paper/hilbert_cubes_obstructions.tex` with 0 warnings / 0 undefined references / 0 overfull hboxes.
