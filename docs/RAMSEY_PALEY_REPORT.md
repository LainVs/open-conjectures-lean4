# 跨领域迁移研究报告：Wilson 定理、Paley 强正则图与精确 Ramsey 定理 $R(3,3)=6,\quad  R(4,4)=18$

> **Lean 4 源码**：[`FiniteFieldChar.lean`](../lean_project/FrontierMath/FiniteFieldChar.lean) · [`RamseyPaley.lean`](../lean_project/FrontierMath/RamseyPaley.lean)  
> **审计模块**：[`Audit.lean`](../lean_project/FrontierMath/Audit.lean)  
> **跨领域迁移路径**：有限域 $\mathbb{F}_p$ 数论（Wilson 定理、二次互反律第一补充、Jacobsthal 特征和） $\longrightarrow$ 强正则图代数结构（Paley 图 $P(p)$ ） $\longrightarrow$ 极值图论精确 Ramsey 数（ $R(3,3)=6$ 与 $R(4,4)=18$ ）

---

## 1. 跨领域迁移思路与科学意义

在组合数学与理论计算机科学中，经典对角 Ramsey 数 $R(k, k)$ 的精确值极具挑战性（至今 $R(5, 5)$ 仍为全球核心 OPEN 问题）。本模块展示了一次完整的**跨领域理论迁移**：
1. **数论引擎**（[`FiniteFieldChar.lean`](../lean_project/FrontierMath/FiniteFieldChar.lean)）：在纯 Lean 4 核心库中证明 **Wilson 定理** $(p-1)! \equiv -1 \pmod p$ ，并由此导出**二次互反律第一补充**：对任意素数 $p \equiv 1 \pmod 4$ ， $\chi(-1) = +1$ ；
2. **代数图论桥梁**（[`RamseyPaley.lean`](../lean_project/FrontierMath/RamseyPaley.lean)）：利用 $\chi(-1)=1$ 证明 Paley 图 $P(p)$ 的无向对称性，并直接复用 `HadamardConjecture` 阶段证明的 **Jacobsthal 特征和** $\sum_{x} \chi(x)\chi(x+c) = -1$ ，证明对**所有素数 $p \equiv 1 \pmod 4$**， $P(p)$ 均构成参数为 $(p, \frac{p-1}{2}, \frac{p-5}{4}, \frac{p-1}{4})$ 的**自补强正则图**；
3. **Ramsey 精确闭环**：证明一般图上的 **握手引理奇偶定理**、**Erdős–Szekeres 递推** 与 **奇偶收紧定理**（导出 $R(3,4) \le 9$ 与 $R(4,4) \le 18$ ），再利用 $P(5)$ 与 $P(17)$ 的顶点传递性与自补性，最终在 Lean 4 内核中完整证毕经典精确 Ramsey 定理 **$R(3, 3) = 6$** 与 **$R(4, 4) = 18$**。

---

## 2. 本轮新增形式化定理总览（零 `sorry`）

| 模块 | 定理名称 | 数学内容 | 核心证明思路 |
| :--- | :--- | :--- | :--- |
| `FiniteFieldChar` | `wilson_theorem` | **Wilson 定理**： $(p-1)! \equiv p-1 \pmod p$ | 对 $\{2, \dots, p-2\}$ 建立无不动点逆元对合 $x \mapsto x^{-1} \bmod p$ ，乘积模 $p$ 为 $1$ |
| `FiniteFieldChar` | `chi_neg_one_of_mod4_eq1` | **二次互反律第一补充**： $p \equiv 1 \pmod 4 \implies \chi(-1) = 1$ | 将 $\{1,\dots,p-1\}$ 配对 $(x, p-x)$ 化为 $((p-1)/2)!^2 \cdot (-1)^{(p-1)/2}$ ，结合 `wilson_theorem` 与 $2 \mid \frac{p-1}{2}$ |
| `RamseyPaley` | `paleyGraph_regular` | 对任意 $p \equiv 1 \pmod 4$ ， $P(p)$ 为 $\frac{p-1}{2}$-正则图 | 构造 $N(v) \to QR_p$ 的平移双射 $u \mapsto (u - v) \bmod p$ |
| `RamseyPaley` | `paleyGraph_self_complementary` | $P(p)$ 自补： $\text{HasClique}(P(p), k) \iff \text{HasIndep}(P(p), k)$ | 任取非二次剩余 $g \in QNR_p$ ，乘子映射 $u \mapsto gu \bmod p$ 翻转全部邻接关系 |
| `RamseyPaley` | `paleyGraph_srg_common_neighbors` | **Paley 强正则图参数定理**： $4\lambda = p-5$ ， $4\mu = p-1$ | 展开特征和 $\sum_w (1+\chi(w-u))(1+\chi(w-v))$ 并调用 `sum_chi_zero` 与 `jacobsthal_sum` |
| `RamseyPaley` | `handshaking_even` | **握手引理奇偶性**： $2 \mid \sum_v \deg(v)$ | 对无重复顶点列表长度归纳，利用邻接对称性配对 |
| `RamseyPaley` | `ramsey_erdos_szekeres` | **Erdős–Szekeres 递推**： $R(s,t) \le n_1 + n_2$ | 构造邻域/非邻域诱导子图 `inducedGraph` 嵌入并提升团/独立集 |
| `RamseyPaley` | `ramsey_parity_bound` | **握手奇偶收紧**：偶 $n_1, n_2$ 给出 $R(s,t) \le n_1 + n_2 - 1$ | 若所有顶点度数均为奇数 $n_1 - 1$ ，则奇数个顶点的度数和为奇数，与 `handshaking_even` 矛盾 |
| `RamseyPaley` | `ramsey_3_3_exact` | **精确 Ramsey 定理 $R(3,3)=6$** | 上界 `ramsey_3_3_upper` + 下界 $P(5)$ 无 $K_3$ （`paley5_no_K3`）及自补性 |
| `RamseyPaley` | `ramsey_4_4_exact` | **精确 Ramsey 定理 $R(4,4)=18$** | 上界 `ramsey_4_4_upper`（经 $R(3,4) \le 9$ ）+ 下界 $P(17)$ 无 $K_4$ （`paley17_no_K4`）及自补性 |

---

## 3. Lean 4 公理审计日志

`lake build` 实测全部 10 项定理仅依赖 Lean 4 标准公理：
```text
'FiniteFieldChar.wilson_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiniteFieldChar.chi_neg_one_of_mod4_eq1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyPaley.paleyGraph_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyPaley.paleyGraph_self_complementary' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyPaley.paleyGraph_srg_common_neighbors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyPaley.handshaking_even' depends on axioms: [propext, Quot.sound]
'RamseyPaley.ramsey_erdos_szekeres' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyPaley.ramsey_parity_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyPaley.ramsey_3_3_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyPaley.ramsey_4_4_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```
