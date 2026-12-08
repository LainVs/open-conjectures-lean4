# Grimm's Conjecture (OPEN, 1969) — Lean 4 形式化证明报告

**模块**: `FrontierMath.GrimmConjecture` ([GrimmConjecture.lean](file:///c:/Users/Lenovo/Desktop/uni_project/lean_project/FrontierMath/GrimmConjecture.lean))
**状态**: **OPEN（未解决猜想）** — Carl A. Grimm (1969) 提出；本模块在纯 Lean 4.36.0 内核（零 Mathlib、零 `sorry`、仅标准公理）下完成了 $k \le 4$ 小窗口完全证明、Catalan 型 $2^a + 2 = 2^b$ 与 $2^{a-1} \pm 1 = 3^b$ 障碍消去，以及 Hall 婚姻必要条件形式化（共 9 条公理审计定理）。

---

## 1. 猜想背景与意义

**Grimm 猜想 (1969)**：若连续 $k$ 个整数 $n + 1, n + 2, \dots, n + k$ 均为合数，则存在 $k$ 个**两两互异的素数** $p_1, p_2, \dots, p_k$，使得对所有 $1 \le i \le k$ 均有 $p_i \mid (n + i)$。

该猜想至今仍**完全开放**（仅对 $k \le 13$ 等小范围或条件性结果有进展）。其核心重要性在于：**Grimm 猜想蕴含强素数间隙上界**（若区间 $[n+1, n+k]$ 全为合数，则至少需要 $k$ 个互异素因子，且所有共享素因子必小于 $k$，从而迫使相邻素数间隙受控）。

---

## 2. 本模块已证明的 9 条定理

| 编号 | 定理名称 | 数学陈述 | 核心证明思路 |
| :--- | :--- | :--- | :--- |
| 1 | `grimm_k1` | $k = 1$ 时 Grimm 猜想成立 | 任取合数 $n+1 \ge 4$ 的一个素因子 $p_1$ 即可 |
| 2 | `grimm_k2` | $k = 2$ 时 Grimm 猜想成立 | 相邻整数 $\gcd(n+1, n+2) = 1$，任取素因子必互异 |
| 3 | `grimm_pow2_diff_two` | $2^a + 2 = 2^b \iff a = 1 \land b = 2$ | 对 $a = 0, 1$ 分类，$a \ge 2$ 时模 4 矛盾 ($2 \equiv 0 \pmod 4$) |
| 4 | `grimm_k3` | **$k = 3$ 时 Grimm 猜想成立** | 按 $n+1$ 奇偶性分类；偶数端剔除 $2$ 的幂次或利用 $p \mid (n+1), p \mid (n+3) \implies p = 2$ |
| 5 | `grimm_k4` | **$k = 4$ 时 Grimm 猜想成立** | 偶数对 $(n+1, n+3)$ 或 $(n+2, n+4)$ 中至多一个为 $2^a$；若另一侧含 $2^{a-1} \pm 1$，通过模 8 与 $3^{2c} - 1 = 2^k \implies 2^u + 2 = 2^v$ 排除 $3^b$ 情形，必有 $\ge 5$ 奇素因子 |
| 6 | `grimm_shared_prime_lt_k` | 若 $p \mid (n+i)$ 且 $p \mid (n+j)$ ($1 \le i < j \le k$)，则 $p < k$ | 由 $p \mid (j - i)$ 且 $1 \le j - i < k$ 直接得 $p \le j - i < k$ |
| 7 | `grimm_composite_prime_le_half` | 若 $m$ 为合数且素数 $p \mid m$，则 $2p \le m$ | 因 $m = p \cdot c$ 且 $m$ 非素数，必有 $c \ge 2$ |
| 8 | `grimm_distinct_primes_lower_bound` | 任何有效的 $(n, k)$ Grimm 指派给出 $k$ 个整除 $\{n+1, \dots, n+k\}$ 的互异素数 | 利用单射 `f` 在 `{1..k}` 上的像构造长度 $k$ 的 `Nodup` 素数列表 |
| 9 | `grimm_hall_necessary` | **Hall 婚姻必要条件**：对任意 `Nodup` 子集 $S \subseteq \{1, \dots, k\}$，存在 $\lvert S \rvert$ 个整除 $\{n+i : i \in S\}$ 的互异素数 | 将单射 `f` 限制到子集 $S$ 并由 `nodup_map_of_inj` 导出 |

---

## 3. 关键技术突破：Catalan 障碍消去 (`k = 4`)

在证明 $k = 4$（`grimm_k4`）时，最棘手的瓶颈在于：当两个偶数之一恰好是 $2$ 的纯幂次（例如 $n + 3 = 2^a$ 或 $n + 2 = 2^a$）时，需要保证另一个偶数 $2(2^{a-1} \mp 1)$ 不仅有奇素因子，而且**不能只是 $3$ 的幂次**（否则可能与相邻奇数所选的素因子 $3$ 冲突！）。

我们从零证明了两条 Catalan 型指数丢番图障碍引理：
1. **`pow2_sub_one_not_pow3`**: 对 $k \ge 3$，$2^k - 1 \ne 3^b$（通过模 8 余数分析即可排除）。
2. **`pow2_add_one_not_pow3`**: 对 $k \ge 4$，$2^k + 1 \ne 3^b$：
   - 若 $b$ 为奇数，则 $3^b \equiv 3 \pmod 8$，与 $2^k + 1 \equiv 1 \pmod 8$ 矛盾；
   - 若 $b = 2c$ 为偶数，则 $(3^c - 1)(3^c + 1) = 2^k$，由因子分解均为 $2$ 的幂次导出 $2^u + 2 = 2^v$，结合 `grimm_pow2_diff_two` 得 $3^c = 3 \implies 2^k = 8$，与 $k \ge 4$ 矛盾。

由此确保必存在 $\ge 5$ 的素因子 $p \mid (2^{a-1} \pm 1)$，由于间隔至多为 $3$，该素数与其余奇数位置所选奇素数自动互异！

---

## 4. 公理与构建验证

- **构建命令**: `lake build FrontierMath.GrimmConjecture` 及全量 `lake build`
- **公理审计**: `Audit.lean` 对全部 9 条公开定理执行 `#print axioms`，仅依赖 Lean 4 标准公理（`propext`, `Classical.choice`, `Quot.sound`），零 `sorry`、零 `admit`、零自定义 `axiom`。
