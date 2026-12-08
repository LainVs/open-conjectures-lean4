# Odd Perfect Numbers Conjecture (OPEN, Antiquity) — 纯 Lean 4 形式化研究报告

> **状态**：**OPEN（古典数论最古老的未解猜想之一）**  
> **Lean 4 模块**：[`OddPerfect.lean`](../lean_project/FrontierMath/OddPerfect.lean)  
> **公理审计**：[`Audit.lean`](../lean_project/FrontierMath/Audit.lean)（零 `sorry`、零 `admit`、零自定义 `axiom`，仅依赖标准公理 `propext` / `Classical.choice` / `Quot.sound`）

---

## 1. 公开猜想背景 (Open Problem Statement)

设 $\sigma(n) = \sum_{d \mid n} d$ 为正整数 $n$ 的约数和函数。若 $\sigma(n) = 2n$ ，则称 $n$ 为**完全数 (perfect number)**。

> **奇完全数猜想 (Odd Perfect Numbers Conjecture, Antiquity)**  
> 是否存在任意奇数 $n \in \mathbb{N}$ 满足 $\sigma(n) = 2n$ ？

自古希腊欧几里得时代以来，人类已知道所有形如 $2^{p-1}(2^p - 1)$ （其中 $2^p - 1$ 为梅森素数）的偶完全数，且 Euler 证明所有偶完全数必具此形。但**奇完全数是否存在**至今仍处于 **OPEN** 状态（目前已知任意奇完全数必满足 $n > 10^{1500}$ 且 $\omega(n) \ge 10$ 等强障碍）。

本模块在**零 Mathlib、纯 Lean 4.36.0 核心库**中，从零构建约数和函数 $\sigma(n)$ 的乘性理论、正整数素幂分解及其 $\sigma$ 乘积公式，进而完整机械证明 Euler 奇完全数结构定理、模 $4$ 同余定理、$105 \nmid n$ 丰度障碍定理，以及 Sylvester 素因子个数下界 $\omega(n) \ge 4$ （无条件，含彻底排除 $3^a 5^b 11^c$ 与 $3^a 5^b 13^c$ ）与 $\omega(n) \ge 7$ （当 $3 \nmid n$ 时）。

---

## 2. 本模块形式化的核心定理 (9 项审计定理)

1. **`sigma_prime_pow`**：对任意素数 $p$ 与 $k \in \mathbb{N}$ ，
   $$(p - 1)\sigma(p^k) = p^{k+1} - 1.$$
2. **`sigma_mul_coprime`**：对任意互素正整数 $\gcd(a, b) = 1$ ， $\sigma(ab) = \sigma(a)\sigma(b)$ 。通过构造 `divisors a × divisors b` 与 `divisors (a * b)` 之间的显式双射 $(d_1, d_2) \mapsto d_1 d_2$ 与逆映射 $d \mapsto (\gcd(d,a), \gcd(d,b))$ 证明。
3. **`euclid_even_perfect`**：**欧几里得偶完全数定理**——若 $p \ge 2$ 且 $2^p - 1$ 为素数，则 $2^{p-1}(2^p - 1)$ 必为完全数。
4. **`euler_odd_perfect_form`**：**Euler 奇完全数结构定理**——任意奇完全数 $n$ 必可写为
   $$n = p^\alpha m^2, \qquad p \text{ 为素数},\quad p \equiv 1 \pmod 4,\quad \alpha \equiv 1 \pmod 4,\quad p \nmid m.$$
   *证明思路*：由 $\sigma(n) = 2n$ 且 $n$ 为奇数知 $2 \mid \sigma(n)$ 但 $4 \nmid \sigma(n)$ 。结合素幂分解 $\sigma(n) = \prod \sigma(q_i^{e_i})$ ，恰有一个奇素因子对应的 $\sigma(p^\alpha)$ 被 $2$ 整除且不被 $4$ 整除（迫使 $p \equiv 1 \pmod 4$ 且 $\alpha \equiv 1 \pmod 4$ ），其余所有素因子指数均为偶数。
5. **`odd_perfect_mod_four`**：任意奇完全数均满足 $n \equiv 1 \pmod 4$ 。
6. **`odd_perfect_not_div_105`**：**Euler–Sylvester 丰度障碍**——任意奇完全数均不被 $105 = 3 \cdot 5 \cdot 7$ 整除（ $105 \nmid n$ ）。
   *证明思路*：若 $105 \mid n$ ，由 Euler 定理知 $3, 7 \equiv 3 \pmod 4$ 均不能成为特殊素数 $p$ ，从而指数 $a, c \ge 2$ ；于是 $\frac{\sigma(n)}{n} \ge \frac{13}{9}\cdot\frac{6}{5}\cdot\frac{57}{49} = \frac{4446}{2205} > 2$ ，矛盾！
7. **`odd_perfect_min_three_prime_factors`**：任意奇完全数至少有 $3$ 个不同素因子（ $\omega(n) \ge 3$ ）。
8. **`odd_perfect_min_four_prime_factors`**：**无条件 $\omega(n) \ge 4$ 下界定理**（Sylvester 1888）——利用 $2 \prod (p_i - 1) < \prod p_i$ 排除其他所有 $\le 3$ 个素因子组合后，借助 $\sigma(5^b) \equiv 0 \pmod 9 \implies 6 \mid (b + 1) \implies 7 \mid 3906 = \sigma(5^5) \mid \sigma(n)$ 彻底否决仅剩的两族特殊候选 $3^a 5^b 11^c$ 与 $3^a 5^b 13^c$ 。
9. **`odd_perfect_min_seven_prime_factors_of_not_dvd_3`**：**$3 \nmid n$ 情形 $\omega(n) \ge 7$ 下界定理**——若 $3 \nmid n$ ，由 $\frac{5}{4}\cdot\frac{7}{6}\cdot\frac{11}{10}\cdot\frac{13}{12}\cdot\frac{17}{16}\cdot\frac{19}{18} < 2$ 及其单调性证明 $\omega(n) \ge 7$ 。
