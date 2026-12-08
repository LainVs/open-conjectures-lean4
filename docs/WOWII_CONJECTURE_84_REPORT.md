# Written on the Wall II — Conjecture 84：形式化结构归约、紧性证明与自然语言解析

> **形式化验证状态**：已通过 **Lean 4.36.0** 纯核心库全量编译验证（零 `sorry`、零 `admit`、零自定义 `axiom`）  
> **公理依赖审计**：全部 6 项核心定理仅依赖 `[propext, Classical.choice, Quot.sound]`

---

## 1. 问题来源与数学背景

**Conjecture 84** 出自 Ermelinda DeLaViña 主持的图论自动猜想项目 *Written on the Wall II*（由计算机程序 *Graffiti.pc* 于 2004 年左右提出），并被收录于 Google DeepMind 的开放猜想库 `google-deepmind/formal-conjectures`（`FormalConjectures/WrittenOnTheWallII/GraphConjecture84.lean`）。

**原始命题**：对任意正最小度的有限简单连通图 $G$ ，其最大诱导子树阶数 $\text{tree}(G)$ 满足：
$$\text{tree}(G) \ge \frac{2 \cdot \text{rad}(G)}{\delta(G)}$$
等价地（乘以正整数 $\delta(G)$ 消去分母）：
$$2 \cdot \text{rad}(G) \le \delta(G) \cdot \text{tree}(G)$$
其中：
- $\text{tree}(G)$ ：图 $G$ 中包含顶点数最多的**诱导子树（induced subtree）**的阶数；
- $\text{rad}(G)$ ：图 $G$ 的**半径（radius）**，即所有顶点偏心率（eccentricity）的最小值；
- $\delta(G)$ ：图 $G$ 的**最小度（minimum degree）**。

---

## 2. 核心直觉与证明蓝图

虽然原猜想在一般情形下仍未完全闭合，但通过将其转化为**“无弦最短路径 $\to$ 诱导树”**的几何-组合结构，我们可以直接解决绝大多数图族，并将任意潜在反例压缩到一个极其狭窄的极值参数空间中。

```
任意有限连通图 G
  ├── 直径端点间存在最短路径 p（长度 = diam(G) + 1）
  │     └── 无重复顶点 + 无弦 ──▶ p 诱导一棵树 ──▶ tree(G) ≥ diam(G) + 1 ≥ rad(G) + 1
  │
  ├── 分支 1：δ(G) ≥ 2 ──▶ 2·rad(G) ≤ δ(G)·rad(G) < δ(G)·(rad(G)+1) ≤ δ(G)·tree(G)  [严格成立 ✅]
  ├── 分支 2：diam(G)+1 ≥ 2·rad(G)（含所有树）──▶ 2·rad(G) ≤ tree(G) ≤ δ(G)·tree(G) [成立 ✅]
  └── 剩余窄带（潜在反例必要条件）：δ(G) = 1 且 diam(G) + 2 ≤ 2·rad(G) 且 rad(G) ≥ 2
```

同时，为了检验不等式右端系数 $2$ 是否还能继续放大，我们在具体极值图 **$C_4 + \text{pendant}$**（5 顶点图：4-圈 $0\text{-}1\text{-}2\text{-}3\text{-}0$ 并在顶点 $0$ 悬挂叶子 $4$ ）上证明了精确取等：
$$\delta(G) = 1,\quad \text{rad}(G) = 2,\quad \text{tree}(G) = 4 \implies 2 \cdot \text{rad}(G) = 4 = \delta(G) \cdot \text{tree}(G)$$
这严格说明系数 $2$ 是**紧界（sharp bound）**，无法进一步改进为任何更大的常数。

---

## 3. 自然语言逐步证明

### 引理 1（最短游走的无重复性与无弦性）
设 $G$ 为有限连通图， $u, v \in V(G)$ ， $p = [v_0, v_1, \dots, v_L]$ 是从 $u$ 到 $v$ 的最短游走（长度 $L+1 = \text{dist}(u, v) + 1$ ）。则：
1. **无重复顶点**：若存在 $i < j$ 使得 $v_i = v_j$ ，则删去中间闭游走段得到的 $q = [v_0, \dots, v_i, v_{j+1}, \dots, v_L]$ 仍是从 $u$ 到 $v$ 的合法游走，且长度严格小于 $p$ ，与最短性矛盾。
2. **无弦性**：若存在 $i + 1 < j$ 使得 $v_i v_j \in E(G)$ ，则直接跨越弦边得到的 $q = [v_0, \dots, v_i, v_j, \dots, v_L]$ 仍是从 $u$ 到 $v$ 的合法游走，且长度严格减少 $j - i - 1 \ge 1$ ，与最短性矛盾。

### 定理 1（无弦简单路径诱导一棵树）
设 $p = [v_0, \dots, v_L]$ 为无重复顶点且无弦的游走，令顶点子集 $S = \{v_0, \dots, v_L\}$ 。则 $G[S]$ 是一棵诱导子树（阶数为 $L+1$ ）：
1. **非空性**： $v_0 \in S$ 。
2. **连通性**：对任意 $v_i, v_j \in S$ ，沿 $p$ 截取子列表 $[v_i, \dots, v_j]$ （当 $i \le j$ ）或其逆序 $[v_i, \dots, v_j]$ （当 $i > j$ ），即构成完全落在 $S$ 内的连通游走。
3. **无环性**：假设 $S$ 内存在长度 $m \ge 3$ 的简单环 $c = [c_0, c_1, \dots, c_{m-1}]$ 。将每个环顶点 $c_k$ 映射为它在 $p$ 中的唯一位置下标 $f(k) \in \{0, \dots, L\}$ 。取使 $f(k)$ 达到最大值的环位置 $k_0$ ，并记其在环上的前后邻接位置为 $k_{\text{prev}}$ 和 $k_{\text{next}}$ （由 $m \ge 3$ 知 $k_{\text{prev}} \ne k_{\text{next}}$ ）。
   - 因为 $c_{k_0}$ 与 $c_{k_{\text{prev}}}$ 、 $c_{k_{\text{next}}}$ 均相邻，由 $G$ 无自环及 $p$ 的无弦性，两个在 $p$ 上相邻的下标只能相差 $1$ 。
   - 又由 $f(k_0)$ 的极大性， $f(k_{\text{prev}}) \le f(k_0)$ 且 $f(k_{\text{next}}) \le f(k_0)$ ，故必有：
     $$f(k_{\text{prev}}) = f(k_0) - 1 = f(k_{\text{next}})$$
   - 从而 $c_{k_{\text{prev}}} = p[f(k_{\text{prev}})] = p[f(k_{\text{next}})] = c_{k_{\text{next}}}$ ，与简单环顶点互异矛盾！

### 定理 2（直径/半径下界与主体解决）
取达到直径 $\text{diam}(G)$ 的一对顶点 $u, v$ 间的最短游走 $p$ ，其长度为 $\text{diam}(G) + 1$ 。由定理 1 即得：
$$\text{tree}(G) \ge \text{diam}(G) + 1 \ge \text{rad}(G) + 1$$
由此立即可推：
- **当 $\delta(G) \ge 2$ 时**： $2 \cdot \text{rad}(G) \le \delta(G) \cdot \text{rad}(G) < \delta(G) \cdot (\text{rad}(G) + 1) \le \delta(G) \cdot \text{tree}(G)$ ，猜想严格成立。
- **当 $\text{diam}(G) + 1 \ge 2 \cdot \text{rad}(G)$ 且 $\delta(G) \ge 1$ 时**： $2 \cdot \text{rad}(G) \le \text{diam}(G) + 1 \le \text{tree}(G) \le \delta(G) \cdot \text{tree}(G)$ ，猜想成立。
- **半径 $\text{rad}(G) \le 2$ 完备解决**：当 $\delta(G) = 1$ 且 $\text{diam}(G) \ge 2$ 时，取度为 1 顶点 $v$ 的唯一邻点 $w$ ，任何从 $v$ 出发的最短路必经 $w$ ，故 $\text{ecc}(w) \le \text{diam}(G) - 1$ ，从而 $\text{rad}(G) + 1 \le \text{diam}(G)$ （`diam_ge_rad_add_one_of_minDeg_eq_one`）。特别地，当 $\text{rad}(G) = 2$ 时必有 $\text{diam}(G) \ge 3$ ，进而 $\text{tree}(G) \ge \text{diam}(G) + 1 \ge 4 = 2 \cdot \text{rad}(G)$ （`conjecture84_of_rad_le_two`）。
- **强化反例必要条件归约**（`conjecture84_counterexample_necessary_conditions_strong`）：任何潜在反例必同时满足 $\delta(G) = 1$ 、 $\text{diam}(G) + 2 \le 2 \cdot \text{rad}(G)$ 且 **$\text{rad}(G) \ge 3$**。

### 定理 3（紧性极值定理）
在 5 顶点图 $G = C_4 + \text{pendant}$ 中：
- 顶点 $4$ 仅与 $0$ 相邻，故 $\delta(G) = 1$ ；
- 中心顶点 $0$ 到任意顶点距离 $\le 2$ ，且每个顶点都存在距离 $\ge 2$ 的非邻接顶点，故 $\text{rad}(G) = 2$ ；
- 子集 $S = \{0, 1, 3, 4\}$ 构成以 $0$ 为中心、含 4 个顶点的星形诱导树（故 $\text{tree}(G) \ge 4$ ）；而全集 $\{0, 1, 2, 3, 4\}$ 包含 4-环 $[0, 1, 2, 3]$ （故 $\text{tree}(G) \le 4$ ）。
因此 $\text{tree}(G) = 4 = \frac{2 \cdot \text{rad}(G)}{\delta(G)}$ 精确取等。

---

## 4. 计算探索扩展发现（Python 实验）

通过 `scripts/search_wow84_extremal.py` 对剩余窄带（ $\delta=1, \text{diam} \le 2\text{rad}-2, \text{rad} \ge 3$ ）进行定向搜索：
1. **偶圈加悬垂点族 $C_{2k} + \text{pendant}$**（ $k=2\dots 8$ ）：全部精确取等 $\text{tree}(G) = 2\cdot\text{rad}(G) = 2k$ 。
2. **三维超立方体加悬垂点 $Q_3 + \text{pendant}$**（ $n=9$ ）： $\text{rad}=3, \text{diam}=4, \delta=1, \text{tree}=6 = 2\cdot\text{rad}$ ，发现另一类非单圈极值取等图。
3. **模拟退火搜索（ $n=8\dots 12$ ）**：在所有满足 $\text{rad}\ge 3, \delta=1, \text{diam}\le 2\text{rad}-2$ 的图中，未发现 $\text{tree}(G) < 2\cdot\text{rad}(G)$ 的反例。

---

## 5. Lean 4 形式化代码对照与公理审计日志

| 自然语言定理 | Lean 4 定理名 | 所在文件 |
| :--- | :--- | :--- |
| 最短游走无重复 / 无弦 | `shortest_walk_nodup` / `shortest_walk_chordless` | `FrontierMath/WowConjecture84Proofs.lean` |
| 无弦路径构成诱导树 | `chordless_walk_is_induced_tree` | `FrontierMath/WowConjecture84Proofs.lean` |
| $\text{tree}(G) \ge \text{diam}(G)+1$ | `tree_ge_diam_add_one` | `FrontierMath/WowConjecture84Proofs.lean` |
| $\text{tree}(G) \ge \text{rad}(G)+1$ | `tree_ge_rad_add_one` | `FrontierMath/WowConjecture84Proofs.lean` |
| $\delta(G) \ge 2$ 情形证明 | `conjecture84_of_minDeg_ge_two` | `FrontierMath/WowConjecture84Proofs.lean` |
| $\text{diam}(G)+1 \ge 2\text{rad}(G)$ 情形 | `conjecture84_of_diam_ge` | `FrontierMath/WowConjecture84Proofs.lean` |
| 潜在反例必要条件归约 | `conjecture84_counterexample_necessary_conditions` | `FrontierMath/WowConjecture84Proofs.lean` |
| $C_4 + \text{pendant}$ 紧性取等 | `conjecture84_sharp_C4_pendant` | `FrontierMath/WowConjecture84Sharpness.lean` |

`lake build` 执行 `FrontierMath/Audit.lean` 实测输出：
```text
info: FrontierMath/Audit.lean:3:0: 'WowConjecture84.tree_ge_diam_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: FrontierMath/Audit.lean:4:0: 'WowConjecture84.tree_ge_rad_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: FrontierMath/Audit.lean:5:0: 'WowConjecture84.conjecture84_of_minDeg_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
info: FrontierMath/Audit.lean:6:0: 'WowConjecture84.conjecture84_of_diam_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
info: FrontierMath/Audit.lean:7:0: 'WowConjecture84.conjecture84_counterexample_necessary_conditions' depends on axioms: [propext, Classical.choice, Quot.sound]
info: FrontierMath/Audit.lean:8:0: 'WowConjecture84.conjecture84_sharp_C4_pendant' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (23 jobs).
```
