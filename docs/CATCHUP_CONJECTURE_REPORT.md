# Catch-Up Game Conjecture：形式化结构定理、内核验证与自然语言解析

> **查新确认（2026-12-08）**：Isaksen–Ismail–Brams–Nealen (2015) 提出的 Catch-Up 博弈猜想目前仍处于 **OPEN（未解决）** 状态，收录于 `google-deepmind/formal-conjectures`（`FormalConjectures/Paper/CatchUpConjecture.lean`）。  
> **形式化验证状态**：已通过 **Lean 4.36.0** 纯核心库全量编译验证（零 `sorry`、零 `admit`、零自定义 `axiom`）  
> **公理依赖审计**：`score_shift_invariance` 仅依赖 `[propext, Quot.sound]`；`catchUp_N3_draw`、`catchUp_N4_draw` 仅依赖 `[propext]`；`no_draw_of_odd_total`、`catchUp_odd_triangular_no_draw` 仅依赖 `[propext, Classical.choice, Quot.sound]`。

---

## 1. 游戏规则与猜想陈述

**Catch-Up** 是定义在有限正整数集合 $S = \{1, 2, \dots, N\}$ 上的二人零和完全信息博弈：
1. 双方初始得分为 $(0, 0)$ 。先手 `p1` 首步**恰好**从 $S$ 中取走一个数。
2. 之后双方轮流行动：当前玩家连续取数，在最后一取之前分数必须**严格落后**于对手，直到累计分数**追平或反超**对手时结束本回合；若即使取光剩余全部数字仍无法追平对手，则游戏立即结束，剩余数字全部归当前玩家。
3. 当 $S = \emptyset$ 时，分数高者胜，平分则平局（`.draw`）。

**Catch-Up 猜想**：当总和 $T_N = \frac{N(N+1)}{2}$ 为偶数（即 $N \equiv 0 \text{ 或 } 3 \pmod 4$ ）时，双方最优策略下的博弈结果必为 `.draw`。

---

## 2. 核心形式化定理与自然语言证明

### 定理 1（分差平移不变性：`score_shift_invariance`）
对任意剩余数字列表 `rem`、任意分数 `s_me, s_opp` 及任意平移常数 $c \in \mathbb{N}$ ：
$$\text{catchUpVal}(\text{rem}, s_{\text{me}} + c, s_{\text{opp}} + c, \text{isFirst}) = \text{catchUpVal}(\text{rem}, s_{\text{me}}, s_{\text{opp}}, \text{isFirst})$$
* **证明**：对递归燃料 `fuel`（取 `rem.length`）作结构归纳。终局比较 $s_{\text{me}} + c > s_{\text{opp}} + c \iff s_{\text{me}} > s_{\text{opp}}$ 、追赶终止判定 $(s_{\text{me}} + c) + \text{sum}(\text{rem}) < s_{\text{opp}} + c \iff s_{\text{me}} + \text{sum}(\text{rem}) < s_{\text{opp}}$ 、以及回合切换条件 $s_{\text{me}} + c + x \ge s_{\text{opp}} + c \iff s_{\text{me}} + x \ge s_{\text{opp}}$ 均在平移下保持等价，结合归纳假设即证。
* **意义**：严格证明博弈状态只依赖于**分差** $d = s_{\text{me}} - s_{\text{opp}}$ ，为所有状态压缩动态规划算法（如 `scripts/explore_catchup.py`）提供了形式化正确性基础。

### 定理 2（奇数总和无平局定理：`no_draw_of_odd_total` 与 `catchUp_odd_triangular_no_draw`）
若 `rem.sum + s_me + s_opp` 为奇数，则 `catchUpVal rem s_me s_opp isFirst ≠ .draw`。特别地，对所有 $N \equiv 1 \text{ 或 } 2 \pmod 4$ ， $\text{Catch-Up}(\{1, \dots, N\})$ 绝不可能平局。
* **证明**：任意合法取数操作 $x \in \text{rem}$ 满足 $\text{sum}(\text{rem.erase } x) + x = \text{sum}(\text{rem})$ ，因此量 $I = \text{sum}(\text{rem}) + s_{\text{me}} + s_{\text{opp}}$ 在每一步取数中保持**严格不变**（奇数不变量）。当游戏终局 $\text{rem} = []$ 时， $s_{\text{me}} + s_{\text{opp}}$ 为奇数，故 $s_{\text{me}} \ne s_{\text{opp}}$ ，不可能平局。由递归结构与 `Outcome.best` 对非平局列表封闭性，任意状态皆不可能返回 `.draw`。当 $N \equiv 1, 2 \pmod 4$ 时， $N(N+1) \equiv 2 \pmod 4 \implies T_N$ 为奇数，故猜想必须限定 $T_N$ 为偶数。

### 定理 3（Lean 内核直接验证：`catchUp_N3_draw`, `catchUp_N4_draw`）
通过将 `catchUpVal` 设计为纯结构递归函数 `catchUpAux`，Lean 4.36.0 内核直接通过 `by decide` 归约证明：
- $\text{Catch-Up}(\{1, 2, 3\}) = \text{.draw}$
- $\text{Catch-Up}(\{1, 2, 3, 4\}) = \text{.draw}$

---

## 3. Python 状压 DP 探索结果（`scripts/explore_catchup.py`）

利用分差平移不变性，我们在 Python 中精确求解了 $N = 1 \dots 15$ 的全部最优博弈值：
- **所有偶数 $T_N$ （ $N = 3, 4, 7, 8, 11, 12, 15$ ）**：全部精确为 `DRAW`，未发现反例；
- **所有奇数 $T_N$**： $N = 1, 2, 5, 6, 13$ 为先手胜（`WIN`）， $N = 9, 10, 14$ 为后手胜（`LOSS`）。
