# Polynomial Method over Finite Fields: Chevalley–Warning, Ternary Quadratic Forms & Olson's Theorem (`ChevalleyWarning.lean`)

**Module**: [`lean_project/FrontierMath/ChevalleyWarning.lean`](../lean_project/FrontierMath/ChevalleyWarning.lean)  
**Toolchain**: Pure Lean 4 (`v4.36.0`), zero Mathlib, zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Overview & Motivation

The **Polynomial Method over Finite Fields** (pioneered by Chevalley 1935, Warning 1935, and Olson 1969) translates combinatorial and number-theoretic existence problems into vanishing of polynomial sums over $\mathbb{F}_p^m$.

In this module, we build a complete univariate and multivariate polynomial engine over $\mathbb{F}_p$ from scratch (without Mathlib) and prove **Fermat's Little Theorem**, the **Univariate Root Bound**, the **Chevalley–Warning System Theorem**, **Ternary Quadratic Form Solvability**, **Olson's Zero-Sum Theorem (1969)**, and **explicit sharpness constructions** for both Chevalley–Warning and Olson's Theorem.

---

## 2. Main Audited Theorems (10 Theorems)

| Theorem | Statement Summary | Key Technique |
| :--- | :--- | :--- |
| `fermat_little` | For prime $p$ and $a \not\equiv 0 \pmod p$ , $a^{p-1} \equiv 1 \pmod p$ | Bijection $x \mapsto ax \bmod p$ on $\mathbb{F}_p^\times$ |
| `poly_roots_le_deg` | A nonzero univariate polynomial of degree $d$ over $\mathbb{F}_p$ has at most $d$ roots in $\mathbb{F}_p$ | Exact Horner division identity in $\mathbb{Z}$ + induction on degree |
| `sum_pow_mod_p` | For prime $p$ and $k < p - 1$ , $\sum_{x=0}^{p-1} x^k \equiv 0 \pmod p$ | Existence of $a \in \mathbb{F}_p^\times$ with $a^k \not\equiv 1 \pmod p$ via `poly_roots_le_deg` |
| `sum_monomial_mod_p` | If $\deg(e) < m(p - 1)$ , then $\sum_{x \in \mathbb{F}_p^m} x^e \equiv 0 \pmod p$ | Factorization into 1D sums + pigeonhole $\exists i,\quad  e_i < p - 1$ |
| `chevalley_warning_system` | **Chevalley–Warning Theorem**: if $\sum_{j=1}^r \deg(F_j) < m$ , then $p \mid \lvert Z(F_1,\dots,F_r)\rvert$ | Indicator polynomial $\prod_j (1 + (p - 1) F_j^{p-1})$ |
| `chevalley_nontrivial_zero` | If $0$ is a common zero and $\sum \deg(F_j) < m$ , a nonzero common zero exists in $\mathbb{F}_p^m$ | $p \mid \lvert Z \rvert$ and $\lvert Z \rvert \ge 1 \implies \lvert Z \rvert \ge p \ge 2$ |
| `quadratic_form_three_vars` | Every ternary quadratic form $ax^2 + by^2 + cz^2 \equiv 0 \pmod p$ has a nontrivial solution | Direct application with $m = 3,\quad  d = 2 < 3$ |
| `chevalley_warning_sharp` | For every odd prime $p$ , there exists $r < p$ such that $x^2 + (p - r)y^2 \equiv 0 \pmod p$ has only $(0, 0)$ | Quadratic non-residue $r$ from `FiniteFieldChar.card_qnr_eq` |
| `olson_zero_sum` | **Olson's Theorem (1969)**: any $d(p - 1) + 1$ vectors in $\mathbb{F}_p^d$ have a nonempty zero-sum subset | System $F_i(x) = \sum_j V_{j,i} x_j^{p-1}$ ($\sum \deg = d(p-1) < d(p-1)+1$) |
| `olson_sharp` | Explicit sharpness: $d(p - 1)$ vectors with no nonempty zero-sum subset | $p - 1$ copies of each standard basis vector $e_0,\dots,e_{d-1}$ |

---

## 3. Verification

- **Build**: `lake build FrontierMath.ChevalleyWarning` and full `lake build` both exited with code `0` (`Build completed successfully (62 jobs).`).
- **Axiom Audit** (`FrontierMath/Audit.lean`): All 10 theorems depend solely on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`, and zero custom axioms.
