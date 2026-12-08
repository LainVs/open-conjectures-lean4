# Lehmer's Totient Problem (OPEN, 1932) — 纯 Lean 4 形式化研究报告

> **状态**：**OPEN（自 1932 年提出至今未解决）**  
> **Lean 4 模块**：[`LehmerTotient.lean`](../lean_project/FrontierMath/LehmerTotient.lean)  
> **公理审计**：[`Audit.lean`](../lean_project/FrontierMath/Audit.lean)（零 `sorry`、零 `admit`、零自定义 `axiom`，仅依赖标准公理 `propext` / `Classical.choice` / `Quot.sound`）

---

## 1. 公开猜想背景 (Open Problem Statement)

1932 年，D. H. Lehmer 在 *Bulletin of the American Mathematical Society* 提出了数论史上著名的开放猜想：

> **Lehmer 总计函数猜想 (Lehmer's Totient Problem, 1932)**  
> 设合数 $n \in \mathbb{N}$ 满足欧拉函数整除条件
> $$\varphi(n) \mid (n - 1).$$
> 是否不存在这样的合数 $n$ ？换言之，对任意 $n \ge 2$ ，是否恒有
> $$\varphi(n) \mid (n - 1) \iff n \text{ 为素数？}$$

迄今为止，该问题仍处于 **OPEN** 状态。已知经典障碍推进包括：
- **Lehmer (1932)**：任意反例 $n$ 必为**奇数、无平方因子数 (squarefree)**，且对任意素因子 $p \mid n$ ，其他素因子 $q \mid n$ 必不满足 $q \equiv 1 \pmod p$ ；从而证明 $\omega(n) \ge 7$ 。
- **Cohen–Hagis (1980)**：将素因子个数下界推进至 $\omega(n) \ge 14$ （且若 $3 \nmid n$ 则需更多素因子），结合数值搜索排除 $n < 10^{20}$ （Pinch 等后续将下界进一步推进至 $10^{30}$ ）。

本模块在**零 Mathlib、纯 Lean 4.36.0 核心库**中，从零构建了 Euler $\varphi$ 函数的乘性理论（含扩展欧几里得算法与中国剩余定理 CRT 双射）、Lehmer 反例的完整结构障碍，并彻底形式化证明了 $\omega(n) \ge 4$ （无条件）与 $\omega(n) \ge 7$ （当 $3 \nmid n$ 时）。

---

## 2. 本模块形式化的核心定理 (9 项审计定理)

1. **`totient_prime`**：对任意素数 $p$ ， $\varphi(p) = p - 1$ 。
2. **`totient_prime_pow`**：对任意素数 $p$ 与正整数 $k \ge 1$ ， $\varphi(p^k) = p^{k-1}(p - 1)$ （通过将 $[0, p^k)$ 中被 $p$ 整除的数双射到 $[0, p^{k-1})$ 构造性证明）。
3. **`totient_mul_coprime`**：对任意互素正整数 $\gcd(a, b) = 1$ ， $\varphi(ab) = \varphi(a)\varphi(b)$ 。证明通过形式化整数扩展欧几里得算法 `extGcd` 给出显式 Bézout 系数 $as + bt = 1$ ，进而构造 $[0, ab)$ 与 $[0, a) \times [0, b)$ 之间互素剩余类的双射。
4. **`lehmer_counterexample_squarefree`**：若合数 $n$ 满足 $\varphi(n) \mid (n - 1)$ ，则 $n$ 无平方因子（即对任意素数 $p$ ， $p^2 \nmid n$ ）。
   - *证明思路*：若 $n = p^2 m$ （或写为 $p^k m$ ，其中 $k \ge 2$ 且 $p \nmid m$ ），则 $p \mid p^{k-1}(p-1) = \varphi(p^k) \mid \varphi(n) \mid (n - 1)$ ；又 $p \mid n$ ，矛盾！
5. **`lehmer_counterexample_odd`**：若合数 $n$ 满足 $\varphi(n) \mid (n - 1)$ ，则 $n$ 必为奇数（ $2 \nmid n$ ）。
   - *证明思路*：若 $2 \mid n$ ，由无平方因子性 $n = 2m$ 且 $m > 1$ 为奇数。对 $m$ 的任意奇素因子 $p$ ， $2 \mid (p - 1) \mid \varphi(m) = \varphi(n) \mid (n - 1)$ ，与 $n - 1$ 为奇数矛盾！
6. **`lehmer_counterexample_carmichael`**：**Korselt 跨领域等价定理**——任意 Lehmer 反例 $n$ 必为 **Carmichael 数**（对所有素因子 $p \mid n$ ，均有 $(p - 1) \mid (n - 1)$ ），且因此也是偶奇性意义下的强伪素数。
7. **`lehmer_no_congruent_one_mod_p`**：**Lehmer 互素同余障碍**——若 $p, q$ 为 Lehmer 反例 $n$ 的不同素因子，则 $q \not\equiv 1 \pmod p$ （即 $p \nmid (q - 1)$ ）。
   - *证明思路*：若 $p \mid (q - 1)$ ，则 $p \mid \varphi(q) \mid \varphi(n) \mid (n - 1)$ ，与 $p \mid n$ 矛盾。
8. **`lehmer_min_four_prime_factors`**：**无条件 $\omega(n) \ge 4$ 下界定理**——任意合数 Lehmer 反例至少有 $4$ 个不同素因子。
   - *证明思路*：结合奇无平方因子分解 $n = \prod_{i=1}^r p_i$ 与 $\varphi(n) \mid (n - 1)$ （由于 $n$ 为合数，必有 $n - 1 \ge 2\varphi(n)$ ，即 $k \ge 2$ ），对 $r = 1, 2, 3$ 逐一否定：
     - $r = 1$ ： $n = p_1$ 为素数，矛盾；
     - $r = 2$ ： $p_1 p_2 > 2(p_1 - 1)(p_2 - 1)$ 仅对小素数成立，结合 $p_1, p_2 \ge 3$ 推出矛盾；
     - $r = 3$ ：若 $3 \nmid n$ ，则 $p_i \ge 5$ ， $(p_1 - 1)(p_2 - 1)(p_3 - 1)$ 与 $p_1 p_2 p_3$ 的乘积比严格 $< 2$ 矛盾；若 $p_1 = 3$ ，由 `lehmer_no_congruent_one_mod_p` 知 $p_2, p_3 \equiv 2 \pmod 3$ ，进而将候选锁定至 $(3, 5, 11)$ 即 $n = 165$ ，并直接验证 $\varphi(165) = 80 \nmid 164$ 。
9. **`lehmer_min_seven_prime_factors_of_not_dvd_3`**：**$3 \nmid n$ 情形 $\omega(n) \ge 7$ 下界定理**——若合数 Lehmer 反例不被 $3$ 整除，则 $n$ 至少有 $7$ 个不同素因子。
   - *证明思路*：利用连续素数乘积倒数和 / 乘积比不等式 $\prod_{i=1}^r \frac{p_i}{p_i - 1} \le \frac{5}{4}\cdot\frac{7}{6}\cdot\frac{11}{10}\cdot\frac{13}{12}\cdot\frac{17}{16}\cdot\frac{19}{18} < 2$ （整数形式为 $\prod_{i=1}^6 p_i < 2 \prod_{i=1}^6 (p_i - 1)$ ），通过无平方因子奇素数列表单调性引理直接否决 $r \le 6$ 的全部情形。

---

## 3. 跨领域迁移与技术亮点

- **自包含 CRT 与 Bézout 基础设施**：不依赖任何第三方代数库，直接在纯 `Lean 4.36.0` 核心库上完成 `extGcd` 正确性归约及 $\varphi(ab) = \varphi(a)\varphi(b)$ 双射证明，可复用于后续一切初等/解析数论形式化课题。
- **Korselt 桥梁**：与 [Giuga 猜想 (`GiugaConjecture.lean`)](GIUGA_CONJECTURE_REPORT.md) 形成对称呼应——Giuga 反例与 Lehmer 反例均被机械证明落在 **奇无平方因子 Carmichael 数** 的同一高约束集合中。
