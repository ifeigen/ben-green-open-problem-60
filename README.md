# Ben Green's Open Problem 60: Sumsets of Squares

## Problem Statement

> **Conjecture (Ben Green, *100 Open Problems*, Problem 60):**
> Does there exist an absolute constant $c > 0$ such that for every finite set of squares $A \subseteq \{n^2 : n \in \mathbb{N}\}$ with $|A| \ge 2$,
> $$|A + A| \ge |A|^{1 + c}?$$

## Mathematical Context

- **Trivial / Elementary Bounds:** For any finite set $A \subset \mathbb{Z}$, $|A + A| \ge 2|A| - 1$. Because no four distinct squares can form an arithmetic progression (Euler / Fermat), $A$ cannot have $|A + A| = 2|A| - 1$ for $|A| \ge 4$.
- **Known Lower Bounds:** Using Freiman's theorem and bounds on squares in arithmetic progressions (e.g., Bombieri–Zannier / Rudin's conjecture), Mei-Chu Chang proved a superlinear lower bound of the form $|A + A| \gg |A| (\log |A|)^{c'}$. Achieving a polynomial saving $|A|^{1+c}$ remains open.
- **Additive Quadruples & Gaussian Integers:** Minimizing $|A + A|$ is closely tied to maximizing the additive energy $E(A) = |\{(a,b,c,d) \in A^4 : a + b = c + d\}|$. Since $A$ consists of squares, nontrivial collisions $x^2 + y^2 = u^2 + v^2$ correspond to integers with multiple representations as a sum of two squares—governed by factorizations in $\mathbb{Z}[i]$ (primes $p \equiv 1 \pmod 4$).
- **Consecutive Squares Baseline:** For $A_k = \{1^2, 2^2, \dots, k^2\}$, Landau's theorem gives $|A_k + A_k| \asymp \frac{k^2}{\sqrt{\log k}}$, so the exponent $\frac{\log |A_k + A_k|}{\log k} \to 2$.

## Workspace Structure

- `explore_squares.py` — Computational experiments searching for sets of squares $A$ with minimal $|A + A|$ (exact small-$k$ search, Gaussian-integer constructions, and simulated annealing / local search).

## Goals & Next Steps

1. **Exact small-$k$ frontier:** Compute $g(k) = \min_{|A|=k} |A + A|$ for small $k$ and catalog the extremal sets.
2. **Algebraic constructions:** Test sets of squares derived from norms of Gaussian integers (products of primes $\equiv 1 \pmod 4$) and 3-term arithmetic progressions of squares (e.g. $1^2, 5^2, 7^2$).
3. **Scaling behavior:** Track the minimum achievable exponent $\alpha(k) = \frac{\log |A+A|}{\log k}$ as $k$ grows.
