# The Lonely Runner Conjecture（孤独跑者猜想）：Lean 4 全公理审计报告

## 1. 猜想背景与历史状态

**孤独跑者猜想（The Lonely Runner Conjecture）**由 Jörg M. Wills 于 1967 年在丢番图逼近（View-Obstruction / Diophantine Approximation）研究中首次提出，并由 T. W. Cusick（1973）独立重述，"Lonely Runner"这一经典命名则来自 L. Goddyn（1998）。

- **经典几何/运动学表述**：在周长为 1 的圆形跑道上，有 $k+1$ 名跑者于 $t=0$ 时刻从同一点出发，各自以两两不同的正整数（或正实数）速度 $v_0, v_1, \dots, v_k$ 匀速奔跑。通过切换到 0 号跑者的参考系，等价于跑者 0 静止在原点，其余 $k$ 名跑者的相对速度为正整数 $v_1, \dots, v_k$。猜想断言：对任意 $k \ge 1$，存在某个时刻 $t > 0$，使得所有 $k$ 名跑者到原点的圆周距离均满足
  $$\|t v_i\|_{\mathbb{R}/\mathbb{Z}} \ge \frac{1}{k+1} \quad (\forall i = 1, \dots, k).$$
- **研究现状（GENUINELY OPEN）**：
  - 已知成立范围：$k \le 6$（即总计最多 7 名跑者，先后由 Cusick–Pomerance、Bohman–Holzman–Kleitman、Renault、Barajas–Serra 与 Tao 完成证明，其中 $k=6$ 于 2008 年由 Barajas 和 Serra 解决）。
  - **对于一般 $k \ge 7$（即 $\ge 8$ 名跑者），该猜想至今仍完全未解决（OPEN）**，也是组合数论与丢番图逼近领域最著名的开放问题之一。
  - Terence Tao（2018）将其推进到"有限可检验化简"与若干渐近/间隙结构结果；同时在无间隙限制下，**万有上界 $\frac{1}{2k}$**（由 Kronecker / Dirichlet 鸽巢或素数筛构造给出）以及 **$\frac{1}{k+1}$ 不可改进的紧性（Sharpness）**（例如取速度 $1, 2, \dots, k$）构成了研究该猜想的核心骨架。

本模块 [LonelyRunner.lean](file:///c:/Users/Lenovo/Desktop/uni_project/lean_project/FrontierMath/LonelyRunner.lean) 在 **纯 Lean 4.36.0 内核（零 Mathlib、零 `sorry`、仅标准公理）** 中，以精确的有理时刻 $t = a / q$ 与整数不等式 `IsLonelyAt (k+1) q a v` 形式化并证明了该猜想的 9 条核心结构定理与已知无条件结果。

---

## 2. 核心定义与算术化建模

为避免实数取模带来的非构造性误差，我们将圆周距离下界 $\frac{1}{D}$（其中 $D = k+1$ 或 $D = 2k$）完全等价地算术化为整数取模条件：

- **`IsLonelyAt D q a v`**：给定整数时刻分子 $a$、分母 $q > 0$ 与速度 $v$，跑者 $v$ 在 $t = a / q$ 处满足 $\|t v\| \ge 1/D$，定义为
  $$q \le D \cdot ((a v) \bmod q) \quad \text{且} \quad D \cdot ((a v) \bmod q) \le (D - 1) q.$$
- **`AllLonelyAt D q a V`**：列表 $V$ 中所有正速度均满足 `IsLonelyAt D q a v`。
- **`IsLacunary k V`**：强间隙（Lacunary）序列谓词，要求相邻速度满足 $2 k u \le (k - 1) v$，对应当比值至少为 $3$（当 $k \ge 3$）时的指数型稀疏速度序列。

---

## 3. 已证明定理与无条件边界汇总

| 定理名称 | 数学内容 | 证明方法与技术核心 |
| :--- | :--- | :--- |
| `lonely_scaling_invariance` | 伸缩不变性：若 $V$ 在 $a/q$ 处以阈值 $1/D$ 孤独，则对任意 $c > 0$，速度组 $c \cdot V$ 在 $a / (c q)$ 处同样孤独 | 有理分母吸收公共速度因子 `c`，算术模运算同构不变 |
| `lonely_runner_k1` | $k=1$（2 名跑者）完整定理：对任意正速度 $v$，在 $t = 1/(2v)$ 处距离 $\ge 1/2$ | 显式构造 $q = 2v, a = 1$ |
| `lonely_runner_k2` | $k=2$（3 名跑者）完整定理：对任意正整数速度 $v_1 < v_2$，存在 $t = a/q$ 使两者距离均 $\ge 1/3$ | 按 $v_2 \bmod v_1$ 与 $2 v_1$ 的大小分情况，显式构造分母 $q = 3 v_2$ 与分子 $3m+1$ 或 $3m+4$ |
| `lonely_runner_not_dvd_k_add_one` | $(k+1) \nmid v$ 充分性：若所有速度均不被 $k+1$ 整除，则时刻 $t = 1/(k+1)$ 直接使全体跑者孤独 | 当 $(k+1) \nmid v$ 时，$v \bmod (k+1) \in \{1, \dots, k\}$，故距离至少 $\frac{1}{k+1}$ |
| `lonely_runner_arith_prog` | 等差数列型速度 $1, 2, \dots, k$ 存在性：在 $t = 1/(k+1)$ 处全体达到 $\frac{1}{k+1}$ | 作为 `lonely_runner_not_dvd_k_add_one` 的直接推论 |
| `lonely_runner_lacunary` | **一般 $k \ge 2$ 的稀疏/间隙全定理**：若严格递增正速度列满足 $2 k v_i \le (k-1) v_{i+1}$，则孤独跑者猜想（阈值 $\frac{1}{k+1}$）对任意人数 $k$ 成立 | 从最大速度向下归纳维护 Nested Interval 嵌套区间，利用 $(k+1) u$ 步长与 $2k u \le (k-1)v$ 保证每步区间内必有合法有理点 |
| `lonely_runner_lacunary_factor_three` | 比值 $\ge 3$ 稀疏速度推论：当 $k \ge 3$ 且 $3 v_i \le v_{i+1}$ 时，猜想成立 | 证明 $2k \le 3(k-1)$ 后归约为 `lonely_runner_lacunary` |
| `lonely_runner_universal_half_bound` | **任意速度列的万有下界 $\frac{1}{2k}$**：对任意 $k \ge 1$ 及任意两两不同的正速度列 $V$（无需任何间隙或大小限制），存在 $t = a/P$ 使全体跑者同时满足 $\lVert t v\rVert \ge \frac{1}{2k}$ | 先借阶乘构造素数 $P > \max V$ 且 $P \not\equiv 1 \pmod{2k}$；在 $\mathbb{F}_P^\times$ 中用单射计数排除所有落在 $[0, \frac{1}{2k}) \cup (1-\frac{1}{2k}, 1)$ 的 $P-1$ 个坏余数，坏位置总数至多 $2k \cdot \lfloor (P-1)/(2k) \rfloor < P-1$，从而抽屉原理保证好乘子 $a \in \{1, \dots, P-1\}$ 存在 |
| `lonely_runner_sharpness` | **$\frac{1}{k+1}$ 紧性（Sharpness）**：对于极值速度组 $1, 2, \dots, k$，任何有理时刻 $a/q$ 都不可能使所有跑者同时严格超过 $\frac{1}{k+1}$ | 反证法：若全严格大于 $\frac{1}{k+1}$，将 $(k+1)(a i \bmod q)/q$ 映入仅含 $k-1$ 个整数箱 $\{1, \dots, k-1\}$ 的鸽巢中，由 `filter_length_le_of_inj` 的鸽巢反证得到 $i < j$ 同箱，作差 $d = j - i \in \{1, \dots, k\}$ 推出 $\lVert t d\rVert < \frac{1}{k+1}$，矛盾 |

---

## 4. 全公理审计结果

在 `FrontierMath/Audit.lean` 中对上述 9 条公开定理执行 `#print axioms` 审计，全部仅依赖 Lean 4 标准核心公理（`propext`、`Classical.choice`、`Quot.sound`），零 `sorry`、零 `admit`、零自定义 `axiom`。
