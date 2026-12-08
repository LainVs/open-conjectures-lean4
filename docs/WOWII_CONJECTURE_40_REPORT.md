# Written on the Wall II — Conjecture 40：形式化结构归约、紧性证明与自然语言解析

> **查新确认（2026-12-08）**：经检索 `formal-conjectures`、`palomar-registry.org` 及公开数学文献，**WOWII Conjecture 40** 目前仍处于 **OPEN（未解决）** 状态，尚无公开发表的常规证明或 Lean 4 形式化证明（已避开已被形式化证毕的 WOWII #133）。  
> **形式化验证状态**：已通过 **Lean 4.36.0** 纯核心库全量编译验证（零 `sorry`、零 `admit`、零自定义 `axiom`）  
> **公理依赖审计**：全部 7 项核心定理仅依赖 `[propext, Classical.choice, Quot.sound]`

---

## 1. 问题来源与数学背景

**Conjecture 40** 出自 Ermelinda DeLaViña 主持的 *Written on the Wall II*（*Graffiti.pc*）图论开放猜想库，收录于 Google DeepMind `formal-conjectures`（`FormalConjectures/WrittenOnTheWallII/GraphConjecture40.lean`）。

**原始命题**：对任意非平凡有限简单连通图 $G$ （顶点数 $n \ge 2$ ）：
$$f(G) \ge \left\lceil \frac{p(G) + b(G) + 1}{2} \right\rceil$$
由于左右两端均为整数，该不等式严格等价于整除/整数形式：
$$p(G) + b(G) + 1 \le 2 \cdot f(G)$$
其中：
- $f(G)$ ：最大诱导森林（induced forest）的顶点数；
- $b(G)$ ：最大诱导二分图（induced bipartite subgraph）的顶点数；
- $p(G)$ ：路径覆盖数（path cover number），即覆盖 $V(G)$ 所需的最少顶点不相交简单路径数目（当 $G$ 存在哈密顿路 / 可迹时， $p(G) = 1$ ）。

---

## 2. 核心直觉与证明蓝图

虽然一般情形下 $p(G)$ 很大时极值行为尚未完全清晰，但通过揭示**“最大独立集 + 1 个异色顶点 $\to$ 诱导森林”**的组合构造，我们可以直接给出 $2f(G)$ 与 $b(G)$ 之间的强下界，从而彻底解决全部可迹图（ $p(G)=1$ ）以及 $p(G)=2$ 且 $b(G)$ 为奇数的图族：

```
非平凡连通图 G (n ≥ 2)
  ├── 取最大诱导二分图 B = X ⊔ Y (设 |X| ≥ |Y|)
  │     ├── 若 Y = ∅ ──▶ B = X 为独立集且 B ≠ V(G) ──▶ 加一点 z∉B 得更大二分图 (矛盾!)
  │     └── 若 Y ≠ ∅ ──▶ 任取 y ∈ Y ──▶ X ∪ {y} 无长度 ≥ 3 的环 ──▶ 诱导森林大小 |X|+1
  │
  ├── 通用下界：2·f(G) ≥ 2(|X|+1) ≥ |X|+|Y|+2 = b(G) + 2
  ├── 奇偶加强：若 b(G) 为奇数，2|X| ≥ b(G)+1 ──▶ 2·f(G) ≥ b(G) + 3
  │
  ├── 分支 1：p(G) = 1（所有存在哈密顿路的图）──▶ p(G)+b(G)+1 = b(G)+2 ≤ 2·f(G) [严格成立 ✅]
  ├── 分支 2：p(G) = 2 且 b(G) 为奇数 ──▶ p(G)+b(G)+1 = b(G)+3 ≤ 2·f(G) [严格成立 ✅]
  └── 剩余窄带（潜在反例必要条件）：p(G) ≥ 2，且若 p(G) = 2 则 b(G) 必为偶数
```

同时，我们在 4 顶点圈 $C_4$ 上证明了精确取等： $p(C_4) = 1, b(C_4) = 4, f(C_4) = 3$ ，故 $1 + 4 + 1 = 6 = 2 \cdot 3$ ，证实该不等式在 $p(G)=1$ 时是紧致的。

---

## 3. 自然语言逐步证明

### 引理 1（独立集加单点必为诱导森林）
设 $X \subseteq V(G)$ 为独立集（ $X$ 内任意两点不相邻）， $y \in V(G) \setminus X$ 。令 $S = X \cup \{y\}$ ，则 $G[S]$ 是诱导森林（不含长度 $\ge 3$ 的简单环）。
* **证明**：反设 $S$ 内存在长度 $m \ge 3$ 的简单环 $c = [c_0, c_1, \dots, c_{m-1}]$ （顶点互异）。
  - 若 $c_0 \ne y$ 且 $c_1 \ne y$ ，则 $c_0, c_1 \in X$ 且相邻，与 $X$ 为独立集矛盾；
  - 若 $c_0 = y$ ，由环顶点互异知 $c_1 \ne y$ 且 $c_2 \ne y$ ，故 $c_1, c_2 \in X$ 且相邻，矛盾；
  - 若 $c_1 = y$ ，由互异知 $c_2 \ne y$ ，且 $c_2$ 的下一位 $c_{3 \bmod m}$ 亦不等于 $y$ （因为 $m \ge 3$ 且 $y$ 仅出现在位置 1），故 $c_2, c_{3 \bmod m} \in X$ 且相邻，矛盾。

### 定理 1（ $2f(G) \ge b(G) + 2$ 与奇偶加强）
对任意 $n \ge 2$ 的连通图 $G$ ，必有 $2f(G) \ge b(G) + 2$ ；若 $b(G)$ 为奇数，进一步有 $2f(G) \ge b(G) + 3$ 。
* **证明**：取达到最大阶数 $b(G)$ 的诱导二分图 $B$ 及其二染色划分 $B = X \sqcup Y$ ，不妨设 $|X| \ge |Y|$ 。
  1. 若 $Y = \emptyset$ ，则 $B = X$ 是独立集。由于 $G$ 连通且 $n \ge 2$ ， $V(G)$ 本身不可能是独立集，故存在 $z \notin B$ 。将 $z$ 染为异于 $X$ 的颜色，则 $B \cup \{z\}$ 构成阶数为 $b(G)+1$ 的诱导二分图，与 $b(G)$ 的极大性矛盾！
  2. 因此 $Y \ne \emptyset$ 。任取 $y \in Y$ ，由引理 1 知 $X \cup \{y\}$ 为诱导森林，故 $f(G) \ge |X| + 1$ 。
  3. 结合 $|X| \ge |Y|$ 与 $b(G) = |X| + |Y|$ ，得 $2|X| \ge b(G)$ ，从而：
     $$2 f(G) \ge 2|X| + 2 \ge b(G) + 2$$
  4. 若 $b(G)$ 为奇数，则 $|X| > |Y|$ ，即 $2|X| \ge b(G) + 1$ ，从而 $2 f(G) \ge b(G) + 3$ 。

### 定理 2（主干图族解决与反例必要条件归约）
由定理 1 立即可得：
- **可迹图完备解决（ $p(G) = 1$ ）**： $p(G) + b(G) + 1 = b(G) + 2 \le 2f(G)$ 。
- **$p(G) = 2$ 且 $b(G)$ 为奇数**： $p(G) + b(G) + 1 = b(G) + 3 \le 2f(G)$ 。
- **反例必要条件归约**：任何潜在反例必满足 $p(G) \ge 2$ ，且若 $p(G) = 2$ 则 $b(G)$ 必为偶数。

### 定理 3（紧性极值定理）
在 4 顶点圈 $C_4$ 上： $[0, 1, 2, 3]$ 为哈密顿路故 $p(C_4)=1$ ；二分染色 $x \mapsto (x \bmod 2 = 0)$ 得 $b(C_4)=4$ ； $C_4$ 本身含 4-环而 $\{0, 1, 2\}$ 为 3 点路径诱导森林，故 $f(C_4)=3$ 。因此 $p(C_4) + b(C_4) + 1 = 6 = 2 \cdot f(C_4)$ 。

---

## 4. Python 计算探索记录（`scripts/explore_wow40.py`）

- **$n = 2 \dots 6$ 全量连通图穷举**：全部图均满足 $2f(G) \ge p(G) + b(G) + 1$ ，最小差值为 $0$ （在 $K_2, K_3, C_4, K_{2,2}$ 等图上取等）。
- **$n = 7 \dots 10$ 定向构造与随机搜索**（偏向高路径覆盖图 $p(G) \ge 2$ ）：未发现反例，最小差值为 $1$ （如 $n=7, f=6, b=7, p=3$ ）。

---

## 5. Lean 4 形式化代码对照与公理审计日志

| 自然语言定理 | Lean 4 定理名 | 所在文件 |
| :--- | :--- | :--- |
| 独立集加单点成诱导森林 | `forest_add_one_of_independent` | `FrontierMath/WowConjecture40.lean` |
| $2f(G) \ge b(G) + 2$ | `two_mul_forest_ge_bipartite_add_two` | `FrontierMath/WowConjecture40.lean` |
| $b(G)$ 奇数时 $2f(G) \ge b(G) + 3$ | `two_mul_forest_ge_bipartite_add_three_of_odd` | `FrontierMath/WowConjecture40.lean` |
| $p(G) = 1$ （可迹图）完备解决 | `conjecture40_of_pathCover_eq_one` | `FrontierMath/WowConjecture40.lean` |
| $p(G) = 2$ 且 $b(G)$ 奇数解决 | `conjecture40_of_pathCover_two_odd_bipartite` | `FrontierMath/WowConjecture40.lean` |
| 潜在反例必要条件归约 | `conjecture40_counterexample_necessary_conditions` | `FrontierMath/WowConjecture40.lean` |
| $C_4$ 紧性取等定理 | `conjecture40_sharp_C4` | `FrontierMath/WowConjecture40.lean` |

`lake build` 执行 `FrontierMath/Audit.lean` 实测输出：
```text
info: FrontierMath/Audit.lean:15:0: 'WowConjecture40.forest_add_one_of_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
info: FrontierMath/Audit.lean:16:0: 'WowConjecture40.two_mul_forest_ge_bipartite_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
info: FrontierMath/Audit.lean:17:0: 'WowConjecture40.two_mul_forest_ge_bipartite_add_three_of_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: FrontierMath/Audit.lean:18:0: 'WowConjecture40.conjecture40_of_pathCover_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: FrontierMath/Audit.lean:19:0: 'WowConjecture40.conjecture40_of_pathCover_two_odd_bipartite' depends on axioms: [propext, Classical.choice, Quot.sound]
info: FrontierMath/Audit.lean:20:0: 'WowConjecture40.conjecture40_counterexample_necessary_conditions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: FrontierMath/Audit.lean:21:0: 'WowConjecture40.conjecture40_sharp_C4' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (26 jobs).
```
