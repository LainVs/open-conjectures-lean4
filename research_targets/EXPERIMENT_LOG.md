# 计算探索实验日志 (Experiment Log)

> 实验环境：Python 3.14 / Windows  
> 目的：对筛选出的跨领域开放猜想进行大规模反例搜索（Disproof Search）与极值结构发现，锁定可形式化突破的目标。

---

## 实验 1：WOWII Conjecture 84 穷举与极值定向搜索

**猜想陈述**：对任意正最小度简单连通图 $G$，$\text{tree}(G) \ge \frac{2 \cdot \text{rad}(G)}{\delta(G)}$。

### 1.1 理论归约发现
- 任意有限连通图 $G$ 中，任意两点间的最短路径必然是无弦诱导路径，因此也是诱导树：
  $$\text{tree}(G) \ge \text{path}(G) \ge \text{diam}(G) + 1 \ge \text{rad}(G) + 1$$
- 当 $\delta(G) \ge 2$ 时：$\frac{2 \cdot \text{rad}(G)}{\delta(G)} \le \text{rad}(G) < \text{rad}(G) + 1 \le \text{tree}(G)$，猜想恒严格成立。
- 当 $\text{diam}(G) + 1 \ge 2 \cdot \text{rad}(G)$ 时（含所有树与直径接近 $2\text{rad}$ 的图）：猜想对任意 $\delta(G) \ge 1$ 恒成立。
- **剩余极值窄带**：任何潜在反例必满足 $\delta(G) = 1 \land \text{diam}(G) + 2 \le 2\cdot \text{rad}(G) \land \text{rad}(G) \ge 3$。

### 1.2 数值搜索结果（`scripts/explore_wow84_and_133.py`, `scripts/search_wow84_extremal.py`）
- **小图穷举**：$n \le 6$ 全部连通图无反例。
- **偶圈加悬垂点 ($C_{2k}+\text{pendant}$)**：$k=2..8$（$n=5..17$）均精确取等号 $\text{tree}(G) = 2 \cdot \text{rad}(G) = 2k$（证明系数 $2$ 为紧界，不可改进）。
- **三维超立方体加悬垂点 ($Q_3+\text{pendant}$, $n=9$)**：$\text{rad}=3, \text{diam}=4, \delta=1, \text{tree}=6 = 2 \cdot \text{rad}$，同样精确取等号！
- **广义 Petersen 图 $GP(m,k)+\text{pendant}$**（$m=5,6,7$）：$\text{tree}$ 均严格大于 $2\cdot\text{rad}$。
- **模拟退火定向搜索（$n=8..12$，约束 $\text{rad}\ge 3, \delta=1, \text{diam}\le 2\text{rad}-2$）**：在所有 $n=8,9,10,11,12$ 上搜索到的最小差值 $\text{tree}(G) - 2\cdot\text{rad}(G)$ 均为 $0$ 或 $1$，未发现反例。

---

## 实验 2：WOWII Conjecture 133 与 Conjecture 189 搜索（`scripts/test_all_wow.py`）
- **测试范围**：$n \le 6$ 全部连通图 + $n \in [7, 12]$ 共 4,800 个随机连通图。
- **结果**：未发现反例。

---

## 实验 3：OEIS 开放猜想大范围反例扫描（`scripts/explore_oeis.py`, `explore_oeis_batch2.py`, `explore_oeis_batch3.py`）

| OEIS 编号 | 测试范围 | 结果 | 备注 |
| :--- | :--- | :--- | :--- |
| **A104320** | $16 \le n \le 5,000$ | 无反例 | $2^n$ 三进制均含 $0$ |
| **A100800** | $1 \le n \le 20,000$（上限 2,000 次迭代） | 存在慢收敛项（如 $n=562, 563, \dots$ 超过 2,000 次未整除） | 需更大迭代界检验是否真不整除 |
| **A103662 ($a(40)$)** | $2 \le b \le 100,000$ | 无命中 | 未找到无零十进制 $b^{40}$ |
| **A113010** | 位数 $d \le 300$ | 仅命中 $n=32$（除 $1$ 外） | 无其他不动点 |
| **A109905** | $n \le 5,000$ | 仅在 $n \in \{1, 6, 30, 54\}$ 为 $0$ | 未发现大于 54 的零点 |
| **A001146** | 偶数 $k \le 50,000$ | 仅命中 $k \in \{16, 256\}$ | 符合 $2^{2^n}$ 形式 |
| **A113609** | $10^6 \le q \le 10^7$ | 无命中 | 无孪生奇素数幂合数对 |
| **A109908 / A109909** | $4 \le n \le 100,000$ | 无反例 | 对所有 $n$ 均可找到素数 $k(n-k)-1$ |
| **A108866** | $4 \le n \le 500$ | 无反例 | 未发现 Wolstenholme 型伪素数 |
| **A001157** | $k \in \{2,3,4,5\}, n \le 1,500$ | 无碰撞 | $\sigma_k(n)/n^k$ 小数部分两两不同 |

---

## 实验 4：WOWII Conjecture 40 穷举与高路径覆盖定向搜索（`scripts/explore_wow40.py`）

**猜想陈述**：对任意非平凡连通图 $G$，$2 \cdot f(G) \ge p(G) + b(G) + 1$。
- **$n=2 \dots 6$ 全量连通图穷举**：无反例，最小差值 $2f - (p+b+1) = 0$（在 $K_2, K_3, C_4$ 等图上取等）。
- **$n=7 \dots 10$ 高路径覆盖定向搜索**：未发现反例，最小差值为 $1$（如 $n=7, f=6, b=7, p=3$）。

---

## 实验 5：OEIS A001146 Hasler 猜想扩展验证（`scripts/explore_hasler_a001146.py`）

**猜想陈述**：对 $k > 1$，$(k^4 - 1) \mid (2^k - 1) \iff k = 2^{2^n}$ ($n \ge 2$)。
- 利用已形式化证明的必要条件（$2 \mid k$ 且 $(4 \mid k \lor 10 \mid k)$）剪枝搜索至 $k \le 500,000$，仅命中 `[16, 256, 65536]`，无反例。

---

## 实验 6：Catch-Up 博弈猜想状压 DP 精确求解（`scripts/explore_catchup.py`）

**猜想陈述**：当 $T_N = N(N+1)/2$ 为偶数（$N \equiv 0, 3 \pmod 4$）时，$\text{Catch-Up}(\{1, \dots, N\})$ 最优结果为平局。
- 利用分差平移不变性进行记忆化精确求解（$N = 1 \dots 15$）：
  - 偶数 $T_N$（$N = 3, 4, 7, 8, 11, 12, 15$）：**全部为 `DRAW`**；
  - 奇数 $T_N$（$N = 1, 2, 5, 6, 9, 10, 13, 14$）：$N=1,2,5,6,13$ 先手胜，$N=9,10,14$ 后手胜。

---

## 锁定形式化目标

基于上述实验，我们锁定 **WOWII Conjecture 84**，在纯 Lean 4.36.0 核心库下完成：
1. 有限简单图、最短路径、连通性、半径、直径、最小度、最大诱导子树的完全自包含忠实形式化；
2. 完整证明 **结构归约定理族**（彻底解决 $\delta(G) \ge 2$ 与 $\text{diam}(G)+1 \ge 2\text{rad}(G)$ 的全部图，将潜在反例严格压缩至 $\delta(G)=1 \land \text{diam}(G)+2 \le 2\text{rad}(G) \land \text{rad}(G) \ge 3$）；
3. 完整证明 **紧性极值定理**（在 $C_4 + \text{pendant}$ 上严格验证 $\delta=1, \text{rad}=2, \text{tree}=4$ 精确取等），证明系数 $2$ 不可改进。
