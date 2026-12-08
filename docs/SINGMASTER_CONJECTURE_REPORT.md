# Singmaster's Conjecture（Singmaster 猜想）：Lean 4 全公理审计报告

## 1. 猜想背景与历史状态

**Singmaster 猜想（Singmaster's Conjecture）**由 David Singmaster 于 1971 年在 *American Mathematical Monthly* 中提出，是二项式系数分布与组合数论领域最著名的开放问题之一。

- **数学表述**：对任意整数 $t \ge 2$，记 $N(t)$ 为 $t$ 在杨辉三角（Pascal 三角形）中出现的次数，即满足 $0 \le k \le n$ 且 $\binom{n}{k} = t$ 的整数对 $(n, k)$ 的个数。猜想断言：**$N(t)$ 被一个绝对常数一致上界所限制**（目前已知最大出现次数为 $N(3003) = 8$，Singmaster 本人猜测上界可能是 $10$ 或 $12$）。
- **研究现状（GENUINELY OPEN）**：
  - Singmaster（1971）证明了 $N(t) = O(\log t)$；
  - Abbott–Erdős–Hanson（1974）将上界改进为 $O(\frac{\log t}{\log\log t})$；Kane（2007）进一步改进为 $O(\frac{\log t \cdot \log\log\log t}{(\log\log t)^3})$；
  - Singmaster（1975）利用 Fibonacci 数列证明了存在**无穷多个**满足 $N(t) \ge 6$ 的整数 $t$；
  - **然而至今仍不知道 $N(t)$ 是否真正存在常数上界（哪怕对 $N(t) \le 100$ ），甚至不知道 $N(t) \ge 8$ 是否还有除 $3003$ 之外的第二个例子，猜想仍完全处于 OPEN 状态。**

本模块 [SingmasterConjecture.lean](file:///c:/Users/Lenovo/Desktop/uni_project/lean_project/FrontierMath/SingmasterConjecture.lean) 在 **纯 Lean 4.36.0 内核（零 Mathlib、零 `sorry`、仅标准公理）** 中，形式化并证明了 9 项核心定理，完整涵盖 Singmaster 1971 对数上界与 Singmaster 1975 无穷 6 重家族。

---

## 2. 已证明定理汇总（9 项全公理审计定理）

| 定理名称 | 数学内容 | 证明技术与核心推导 |
| :--- | :--- | :--- |
| `choose_symm` | Pascal 对称性：对 $k \le n$， $\binom{n}{n-k} = \binom{n}{k}$ | 基于二项式递归的直接归纳证明 |
| `choose_strict_mono_n` | 行严格单调性：对 $1 \le k \le n_1 < n_2$， $\binom{n_1}{k} < \binom{n_2}{k}$ | 证明 $k \le n \implies \binom{n}{k} > 0$ 后沿行归纳 |
| `choose_central_ge_two_pow` | 中心二项式指数下界： $2^k \le \binom{2k}{k}$ | 展开两步 Pascal 递推得 $\binom{2k+2}{k+1} \ge 2\binom{2k}{k}$ |
| `singmaster_trivial_two_appearances` | 平凡 2 重下界：对任意 $t \ge 3$，至少出现 2 次 | 显式构造 $(t, 1)$ 与 $(t, t-1)$ |
| `singmaster_triangular_four_appearances` | 三角数 4 重构造：对 $m \ge 5$， $\binom{m}{2}$ 至少出现 4 次 | 显式构造 $(t,1),(t,t-1),(m,2),(m,m-2)$ |
| `singmaster_3003_eight_appearances` | **历史纪录 $N(3003) \ge 8$**：显式验证 8 个两两不同的 Pascal 位置 | 结合 `choose_two`、对称性与精确可判定验证，给出 $(3003,1),(3003,3002),(78,2),(78,76),(15,5),(15,10),(14,6),(14,8)$ |
| `singmaster_log_upper_bound` | **Singmaster 对数上界（1971）**：若 $2 \le t < 2^B$，任意无重复解列表长度 $\le 2(B-1)$ | 将解 $(n,k)$ 依左右半区与 $k_{\min} = \min(k, n-k)$ 单射编码入 $\{0,1\} \times \{1,\dots,B-1\}$，由行单调性与中心二项式下界证明单射性与 $k_{\min} < B$ |
| `lind_singmaster_identity` | **Lind (1968) / Singmaster (1975) 恒等式**： $\binom{F_{2i+2}F_{2i+3}-1}{F_{2i}F_{2i+3}+1} = \binom{F_{2i+2}F_{2i+3}}{F_{2i}F_{2i+3}}$ | 先证统一 Cassini 恒等式 $F_{2i+1}^2 = F_{2i+2}F_{2i} + 1$，再结合二项式比值恒等式 $(n+1)(k+1)\binom{n}{k+1} = (n+1-k)(n-k)\binom{n+1}{k}$ 消去正因子 |
| `singmaster_infinitely_many_six` | **Singmaster 无穷 6 重定理（1975）**：对任意 $N$，存在 $t \ge N$ 在杨辉三角中至少出现 6 次 | 取 $i = N+1$ 与 $t = \binom{F_{2i+2}F_{2i+3}-1}{F_{2i}F_{2i+3}+1}$，证明 $n+1 < t$ 后显式给出 6 个两两不同位置 |

---

## 3. 全公理审计结果

在 `FrontierMath/Audit.lean` 中对上述 9 条公开定理执行 `#print axioms` 审计，全部仅依赖 Lean 4 标准核心公理（`propext`、`Classical.choice`、`Quot.sound`），零 `sorry`、零 `admit`、零自定义 `axiom`。
