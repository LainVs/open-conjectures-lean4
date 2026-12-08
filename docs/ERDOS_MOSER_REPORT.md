# The Erdős–Moser Conjecture（Erdős–Moser 猜想）：Lean 4 全公理审计报告

## 1. 猜想背景与历史状态

**Erdős–Moser 猜想（Erdős–Moser Conjecture）**由 Paul Erdős 与 Leo Moser 于 1953 年提出，是丢番图方程与数论幂和领域最著名的开放问题之一。

- **数学表述**：考虑连续正整数幂和方程
  $$1^k + 2^k + \dots + (m - 1)^k = m^k \quad (m, k \in \mathbb{Z}_{\ge 1}).$$
  猜想断言：该方程**仅存在唯一正整数解** $(m, k) = (3, 1)$（即 $1 + 2 = 3$）；对于一切 $k \ge 2$，不存在任何正整数解。
- **研究现状（GENUINELY OPEN）**：
  - Leo Moser（1953）率先证明了：若存在非平凡解（ $k \ge 2$ ），则必有 $m > 10^{10^6}$ 且满足一系列极强的素因子与同余条件；
  - 后续由 Butske–Jaje–Mayernik（2000）与 Gallot–Moree–Zudilin（2011）利用连分数与并行素数筛将下界推进至 $m > 10^{10^9}$ 甚至 $m > 10^{10^6}$ 量级；
  - **然而至今仍未能在一般意义上完全排除非平凡解的存在，猜想仍处于 OPEN 状态。**

本模块 [ErdosMoser.lean](file:///c:/Users/Lenovo/Desktop/uni_project/lean_project/FrontierMath/ErdosMoser.lean) 在 **纯 Lean 4.36.0 内核（零 Mathlib、零 `sorry`、仅标准公理）** 中，复用 [ChevalleyWarning.lean](file:///c:/Users/Lenovo/Desktop/uni_project/lean_project/FrontierMath/ChevalleyWarning.lean) 中的 Fermat 小定理与有限域幂和定理 `sum_pow_mod_p`，完整证明了该猜想的 10 条核心结构与障碍定理。

---

## 2. 已证明定理汇总（10 项全公理审计定理）

| 定理名称 | 数学内容 | 证明技术与跨领域迁移 |
| :--- | :--- | :--- |
| `erdos_moser_k1_unique` | $k = 1$ 唯一性：若 `IsErdosMoser m 1`，则 $m = 3$ | 归纳证明封闭公式 $2 \sum_{j=0}^{m-1} j = (m - 1)m$ |
| `erdos_moser_k2_no_sol` | $k = 2$ 无解：不存在 `IsErdosMoser m 2` | 归纳证明平方和公式 $6 \sum_{j=0}^{m-1} j^2 = (m - 1)m(2m - 1)$ 并消去正因子 $m$ |
| `erdos_moser_k3_no_sol` | $k = 3$ 无解：不存在 `IsErdosMoser m 3` | 归纳证明立方和公式 $4 \sum_{j=0}^{m-1} j^3 = ((m - 1)m)^2$ 并消去 $m^2$ |
| `erdos_moser_odd_k_iff` | **奇指数全排除**：对任意奇数 $k$，`IsErdosMoser m k ↔ m = 3 ∧ k = 1` | 证明 $(a+b) \mid (a^{2t+1} + b^{2t+1})$，对称配对得 $(m+1) \mid 4 m^k$，结合 $\gcd(m+1, m)=1$ 推出 $(m+1)\mid 4$ |
| `erdos_moser_lower_bound_m` | **Moser 尺度下界**：任意解均满足 $k + 2 \le m$ | 归纳证明 $(j+1)^{k+1} \ge j^{k+1} + (k+1)j^k + 1$，望远镜求和得 $(k+1)m^k + m \le m^{k+1}$ |
| `erdos_moser_upper_bound_poly` | **多项式上界**：任意解均满足 $(m - 1)^{k+1} \le (k+1) m^k$ | 归纳证明 $j^{k+1} \le (j-1)^{k+1} + (k+1)j^k$ 后望远镜求和 |
| `erdos_moser_mod_sixteen` | **模 16 障碍**：对 $k \ge 2$，$m \equiv 0$ 或 $3 \pmod{16}$ | 由 $2 \mid k$ 与 $k \ge 4$ 计算 $\sum j^k \equiv \lfloor m/2\rfloor \pmod 8$ 并与 $m^k \bmod 8$ 比对 |
| `erdos_moser_mod_nine` | **模 9 障碍**：对 $k \ge 2$，$m \equiv 0, 2$ 或 $7 \pmod 9$ | 由 $2 \mid k$ 统计非 $3$ 倍数项数模 $3$ 余数并与 $m^k \bmod 3$ 比对 |
| `moser_prime_dvd_m_sub_one` | **$m-1$ 素因子强障碍**：若素数 $p \mid (m - 1)$，则 $(p - 1) \mid k$ 且 $p^2 \mid (m - 1 + p)$ | **跨领域迁移**：复用 `ChevalleyWarning.fermat_little` 与 `sum_pow_mod_p` 证明任意长为 $p$ 的幂和块模 $p$ 为 $p-1$（当 $(p-1)\mid k$ ）或 $0$（否则），从而迫使 $(p-1)\mid k$ 且 $t \equiv -1 \pmod p$ |
| `moser_prime_dvd_m_add_one` | **$m+1$ 素因子强障碍**：若奇素数 $p \mid (m + 1)$ 且 $k \ge 2$，则 $(p - 1) \mid k$ 且 $p^2 \mid (m + 1 + 2p)$ | 同上块求和技巧应用于 `powSum (m + 1) k = 2 m^k`，利用偶数 $k$ 给出 $m^k \equiv 1 \pmod p$ 与 $2 \not\equiv 0 \pmod p$，推出 $(p-1)\mid k$ 且 $t \equiv -2 \pmod p$ |

---

## 3. 全公理审计结果

在 `FrontierMath/Audit.lean` 中对上述 10 条公开定理执行 `#print axioms` 审计，全部仅依赖 Lean 4 标准核心公理（`propext`、`Classical.choice`、`Quot.sound`），零 `sorry`、零 `admit`、零自定义 `axiom`。
