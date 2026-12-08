# The Graceful Tree Conjecture（优美树猜想）：Lean 4 全公理审计报告

## 1. 猜想背景与历史状态

**优美树猜想（The Graceful Tree Conjecture）**由 Gerhard Ringel 与 Anton Kotzig（1964）及 Alexander Rosa（1967）在图分解研究中提出，并由 Solomon W. Golomb（1972）正式命名为 "Graceful Labeling"。

- **数学表述**：对任意有 $m$ 条边的有限无向简单图 $G = (V, E)$，若存在单射 $f : V \to \{0, 1, \dots, m\}$，使得诱导出的边差值 $\{\lvert f(u) - f(v)\rvert : \{u, v\} \in E\}$ 恰好构成 $\{1, 2, \dots, m\}$ 的一个双射，则称 $G$ 是**优美的（Graceful）**。猜想断言：**每一棵有限树都是优美的。**
- **研究现状（GENUINELY OPEN）**：
  - 已知对毛毛虫树（Caterpillars，Rosa 1967）、龙虾树（部分情形）、对称树及顶点数 $n \le 35$ 的所有树（Fang 2010）均成立；
  - **对于一般有限树，优美树猜想至今仍完全未解决（OPEN）**，是图论与组合标号领域最具代表性的开放问题之一。

本模块 [GracefulTrees.lean](file:///c:/Users/Lenovo/Desktop/uni_project/lean_project/FrontierMath/GracefulTrees.lean) 在 **纯 Lean 4.36.0 内核（零 Mathlib、零 `sorry`、仅标准公理）** 中，形式化并证明了优美标号的 9 项核心理论、构造与障碍定理。

---

## 2. 已证明定理汇总（9 项全公理审计定理）

| 定理名称 | 数学内容 | 证明方法与结构洞察 |
| :--- | :--- | :--- |
| `graceful_complement_symmetry` | **互补对称性**：若 $f$ 为简单图 $(n, E)$ 的优美标号，则 $v \mapsto \lvert E\rvert - f(v)$ 亦为优美标号 | 验证 $\lvert(m - a) - (m - b)\rvert = \lvert a - b\rvert$ |
| `rosa_eulerian_parity_obstruction` | **Rosa 奇偶障碍定理（1967）**：任意优美 Euler 图必满足 $\lvert E\rvert \equiv 0$ 或 $3 \pmod 4$ | 证明边差之和一方面等于 $\frac{m(m+1)}{2}$，另一方面模 $2$ 等于 $\sum_{v} \deg(v) f(v) \equiv 0 \pmod 2$，故 $4 \mid m(m+1)$ |
| `cycle_not_graceful_mod4` | **圈图障碍**：当 $n \equiv 1$ 或 $2 \pmod 4$ 时，圈图 $C_n$ 不可优美标号 | 验证 $C_n$ 为 $2$-正则 Euler 图且 $\lvert E(C_n)\rvert = n$，直接由 Rosa 障碍推出 |
| `path_graceful` | **路图 $P_n$ 全定理**：对任意 $n \ge 1$，路图 $P_n$ 均优美 | 显式构造 Zigzag 交错标号 $f(2k)=k,\; f(2k+1)=n-1-k$ |
| `star_graceful` | **星图 $K_{1,k}$ 全定理**：任意星图均优美 | 恒等标号 $f(v) = v$ |
| `caterpillar_graceful` | **Rosa 毛毛虫树定理（1967）**：任意毛毛虫树（任意脊柱长度与任意叶子分布 `ds ≠ []` ）均优美 | 区间翻转归纳构造 `catLabelAux`：交替在区间两端放置脊柱顶点与叶簇，实现精确双射覆盖 |
| `complete_graph_graceful_le_4` | **小完全图构造**：当 $1 \le n \le 4$ 时，$K_n$ 均优美 | 显式给出标号 $\{0\}$、$\{0,1\}$、$\{0,1,3\}$、$\{0,1,4,6\}$ |
| `complete_graph_not_graceful_ge_5` | **Golomb 完全图障碍定理（1972）**：对任意 $n \ge 5$，$K_n$ **不可**优美标号 | 由鸽巢边单射 `graceful_edge_labels_inj` 与互补对称性 WLOG 锁定 $0, m, 1$ 出现，逐步排除 $m-1, 2, 3, m-3, m-4$ 迫使 $m-2, 4$ 出现；在 $n=5$ ($m=10$) 导出 $8-4=4-0$ 重复边差，在 $n\ge 6$ 导出 $m-5$ 无任何顶点对可实现 |
| `complete_graph_graceful_iff` | **完全图优美性充要刻画**：对 $n \ge 1$，$K_n$ 优美当且仅当 $n \le 4$ | 合并定理 7 与定理 8 |

---

## 3. 全公理审计结果

在 `FrontierMath/Audit.lean` 中对上述 9 条公开定理执行 `#print axioms` 审计，全部仅依赖 Lean 4 标准核心公理（`propext`、`Classical.choice`、`Quot.sound`），零 `sorry`、零 `admit`、零自定义 `axiom`。
