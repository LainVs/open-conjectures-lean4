# Ryser's Conjecture on Latin Squares (OPEN, 1967): Hall–Paige Odd Abelian Groups, Euler Parity Obstruction & Universal Greedy Bound (`RyserLatinSquares.lean`)

**Module**: [`lean_project/FrontierMath/RyserLatinSquares.lean`](../lean_project/FrontierMath/RyserLatinSquares.lean)  
**Toolchain**: Pure Lean 4 (`v4.36.0`), zero Mathlib, zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).  
**Conjecture Status**: **OPEN** (posed by H. J. Ryser in 1967; Brualdi–Stein `(n-1)` conjecture also OPEN).

---

## 1. Problem Statement

A **Latin square** of order $n$ is an $n \times n$ array over $\{0, \dots, n-1\}$ in which every symbol appears once in each row and once in each column. A **transversal** is a selection of $n$ cells with distinct rows, distinct columns, and distinct symbols.

- **Ryser's Conjecture (1967)**: Every Latin square of **odd** order $n$ has at least one transversal.
- **Brualdi–Stein Conjecture (1975)**: Every Latin square of order $n$ (even or odd) has a partial transversal of size at least $n - 1$.

---

## 2. Main Audited Theorems (9 Theorems)

| Theorem | Statement Summary | Key Technique |
| :--- | :--- | :--- |
| `cyclic_latin_odd_transversal` | Cyclic Latin square `(r + c) mod n` of odd order $n \ge 1$ has a transversal | Main diagonal $\sigma(r) = r$ |
| `cyclic_latin_even_no_transversal` | **Euler's Parity Obstruction**: cyclic Latin square of even order $n \ge 2$ has NO transversal | Sum mod $n$: $0 \equiv m \pmod{2m}$ contradiction |
| `cyclic_latin_even_partial_transversal` | Brualdi–Stein $(2m - 1)$ explicit partial transversal for `cyclicLatin (2 * m)` | Even symbols $2i$ ($i < m$) + odd symbols $2i + 1$ ($i < m - 1$) |
| `latin_isotopy_invariance` | Latin property and transversal existence are invariant under isotopy $(\alpha, \beta, \gamma)$ | Explicit `Fin n` inverse bijections |
| `latin_product_transversal` | Direct/Kronecker product of Latin squares with transversals has a transversal | Quotient/remainder encoding $(i, j) \leftrightarrow i n_2 + j$ |
| `ryser_order_1` | Every Latin square of order $1$ has a transversal | Trivial diagonal |
| `ryser_order_3` | **Every** Latin square of order $3$ has a transversal | Row-0 isotopy normalization + diagonal / anti-diagonal |
| `abelian_group_odd_transversal` | **Hall–Paige (1955) for Odd Abelian Groups**: Cayley table of any odd Abelian group has a transversal | Cross-domain transfer via `FiniteFieldChar.even_length_of_involution` |
| `latin_greedy_partial_transversal` | **Universal Greedy Bound**: every Latin square of order $n \ge 1$ has a partial transversal of size $\ge \lfloor(n+1)/2\rfloor$ | Pigeonhole over unused columns and row-$r$ symbols |

---

## 3. Verification

- **Build**: `lake build FrontierMath.RyserLatinSquares` and full `lake build` both exited with code `0` (`Build completed successfully (68 jobs).`).
- **Axiom Audit** (`FrontierMath/Audit.lean`): All 9 theorems depend solely on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`, and zero custom axioms.
