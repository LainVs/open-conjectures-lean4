# Giuga's Conjecture (OPEN, 1950): Structural Reductions, 9-Prime-Factor Obstruction & 3.2-Billion Lower Bound (`GiugaConjecture.lean`)

**Module**: [`lean_project/FrontierMath/GiugaConjecture.lean`](../lean_project/FrontierMath/GiugaConjecture.lean)  
**Toolchain**: Pure Lean 4 (`v4.36.0`), zero Mathlib, zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).  
**Conjecture Status**: **OPEN** (posed by Giuseppe Giuga in 1950; no composite counterexample is known).

---

## 1. Problem Statement

Giuga's Conjecture (1950) asserts that an integer $n \ge 2$ is prime if and only if:
$$1 + \sum_{k=1}^{n-1} k^{n-1} \equiv 0 \pmod n.$$
While every prime $p$ satisfies this congruence by Fermat's Little Theorem, proving that no composite integer $n$ can satisfy it remains a famous open problem in elementary and analytic number theory.

---

## 2. Main Audited Theorems (9 Theorems)

| Theorem | Statement Summary | Key Technique |
| :--- | :--- | :--- |
| `giuga_prime_forward` | Every prime $p$ satisfies `GiugaProp p` | `ChevalleyWarning.fermat_little` |
| `giuga_counterexample_squarefree` | Any counterexample $n \ge 2$ is squarefree: $p \mid n \implies \neg(p^2 \mid n)$ | Block-sum reduction mod $p$ |
| `giuga_counterexample_p_sub_one_dvd` | Korselt / Carmichael condition: $(p - 1) \mid (n - 1)$ for all prime $p \mid n$ | Cross-domain transfer via `ChevalleyWarning.sum_pow_mod_p` |
| `giuga_counterexample_p_dvd_quot_sub_one` | Giuga condition: $p \mid (n / p - 1)$ for all prime $p \mid n$ | Block reduction $(1 + (n/p)(p-1)) \equiv 0 \pmod p$ |
| `giuga_counterexample_odd` | Any composite counterexample $n$ must be odd ($n \bmod 2 = 1$) | Squarefreeness + odd prime factor $q \mid n$ |
| `giuga_composite_iff_giuga_carmichael` | Complete equivalence: `GiugaProp n` $\iff$ squarefree + Carmichael + Giuga | Sorted prime factorization + CRT combination |
| `giuga_reciprocal_sum_gt_one` | Reciprocal sum obstruction: $\sum_{p \mid n} (n / p) \ge n + 1$ ($\sum_{p \mid n} 1/p > 1$) | $n \mid (\sum_{p \mid n} (n / p) - 1)$ |
| `giuga_min_nine_prime_factors` | Any composite counterexample has at least $9$ distinct prime factors | Clearing denominators by $M = 223092870$ |
| `giuga_counterexample_gt_3billion` | Explicit lower bound: any composite counterexample satisfies $n \ge 3234846615$ | Product of first 9 odd primes $3 \cdot 5 \cdots 29$ |

---

## 3. Cross-Domain Transfer & Proof Highlights

1. **Cross-Domain Transfer from `ChevalleyWarning`**: In `giuga_counterexample_p_sub_one_dvd`, if $(p - 1) \nmid (n - 1)$, then the remainder $r = (n - 1) \bmod (p - 1)$ satisfies $1 \le r < p - 1$, so `ChevalleyWarning.sum_pow_mod_p` immediately forces $\sum_{k=0}^{p-1} k^{n-1} \equiv \sum_{k=0}^{p-1} k^r \equiv 0 \pmod p$, contradicting $1 + \sum \equiv 0 \pmod p$.
2. **Reciprocal Sum Clearing Denominators**: Combining `giuga_counterexample_p_dvd_quot_sub_one` across all prime factors $p \mid n$ shows $n \mid (\sum_{p \mid n} \frac{n}{p} - 1)$, hence $\sum_{p \mid n} \frac{n}{p} \ge n + 1$. Multiplying by $M = 3 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 \cdot 19 \cdot 23 = 223092870$ yields a contradiction whenever $n$ has $\le 8$ odd prime factors (since $222866899 < 223092870$).

---

## 4. Verification

- **Build**: `lake build FrontierMath.GiugaConjecture` and full `lake build` both exited with code `0` (`Build completed successfully (65 jobs).`).
- **Axiom Audit** (`FrontierMath/Audit.lean`): All 9 theorems depend solely on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`, and zero custom axioms.
