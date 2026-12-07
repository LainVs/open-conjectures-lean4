# 前沿开放问题调研报告 (Research Survey)

> 调研日期：2026-12-08  
> 数据源：`google-deepmind/formal-conjectures`（共扫描出 **1,918 个** `@[category research open]` 开放猜想）、OEIS 开放序列集、Written on the Wall II 图论猜想库及 Open Quantum Problems。

## 1. 扫描总览

通过 `scripts/scan_open_conjectures.py` 对 `formal-conjectures` 仓库进行全量扫描，按来源分布如下：
- **ErdosProblems**: 826 个
- **OEIS**: 376 个
- **Wikipedia**: 338 个
- **GreensOpenProblems**: 126 个
- **Paper / Arxiv / Mathoverflow / Books**: 145 个
- **OpenQuantumProblems**: 28 个
- **OptimizationConstants**: 10 个
- **WrittenOnTheWallII**: 5 个

## 2. 精选 12 个高价值跨领域候选课题

| 编号 | 领域 | 来源与文件 | 核心陈述 | 探索价值评估 |
| :--- | :--- | :--- | :--- | :--- |
| **WOWII-84** | 图论 / 极值组合 | `WrittenOnTheWallII/GraphConjecture84.lean` | 对正最小度连通图 $G$，$\text{tree}(G) \ge \frac{2\cdot\text{rad}(G)}{\delta(G)}$ | **首选主攻目标**：条件初等、可做结构归约（最短路径必为诱导树），且存在明确可检的极值图族（如偶圈加悬垂点取等号）与极值反例搜寻空间。 |
| **WOWII-133** | 图论 | `WrittenOnTheWallII/GraphConjecture133.lean` | $\text{path}(G) \ge \text{rad}(G) + l(G)^{cC_4(G)}$ | 适合有限图反例枚举。 |
| **WOWII-189** | 图论 / 哈密顿性 | `WrittenOnTheWallII/GraphConjecture189.lean` | $\max_v \text{distEven}(v) \le 1 + \sigma(G) \implies$ 存在哈密顿路 | 适合有限图构造检验。 |
| **OEIS-A104320** | 初等数论 | `OEIS/104320.lean` | $\forall n > 15$，$2^n$ 三进制含至少一个 $0$ | 极易数值测试，但全局证明涉及数字分布深层难题。 |
| **OEIS-A100800** | 初等数论 | `OEIS/100800.lean` | $f(x)=x+s(x)$ 迭代必能整除起点 $n$ | 存在迭代慢收敛项，适合模结构分析。 |
| **OEIS-A001146** | 数论 / 整除 | `OEIS/1146.lean` | $(k^4-1)\mid(2^k-1) \implies k=2^{2^n}$ | 仅偶数 $k$ 可能成立，适合模算术与费马素数关联研究。 |
| **OEIS-A108866** | 数论 / 同余 | `OEIS/108866.lean` | $\text{num}(-2/n + \sum_{k=1}^n 2^k/k) \equiv 0 \pmod{n^2} \iff n$ 为素数 | Wolstenholme 型同余，适合搜索伪素数反例。 |
| **OEIS-A001157** | 数论 | `OEIS/1157.lean` | $\sigma_k(n)/n^k$ ($k\ge 2$) 小数部分两两不同 | Zhi-Wei Sun (2015) 猜想，适合碰撞搜索。 |
| **OEIS-A111291** | 数论 | `OEIS/111291.lean` | $\pi(n) \le 2T(n)$ ($n < 7.42\times 10^{13}$ 区间待闭环) | 大范围筛选重构数计数。 |
| **OQP-13-MUB** | 量子信息 | `OpenQuantumProblems/13.lean` | $\mathbb{C}^6$ 中最大互无偏基 (MUB) 数量 | 量子信息核心开放问题。 |
| **OQP-23-SIC** | 量子信息 | `OpenQuantumProblems/23.lean` | $d=56, 58, 59, 60$ 等维度 SIC-POVM 存在性 | 量子态设计开放问题。 |
| **OPT-6a-Frankl** | 极值组合 | `OptimizationConstants/6a.lean` | Frankl 并闭集猜想 ($C_{6a} = 1/2$) | 极值组合核心问题。 |

## 3. 主攻方向决策

综合可计算性、Lean 4 纯核心库形式化可行性以及产出真实新洞察的概率，本项目优先锁定 **WOWII Conjecture 84** 作为核心突破目标：
1. 从数学结构上，任意连通图的最短路径天然是诱导树，故 $\text{tree}(G) \ge \text{diam}(G) + 1 \ge \text{rad}(G) + 1$。这立即将 $\delta(G) \ge 2$ 的全部图以及 $\text{diam}(G)+1 \ge 2\text{rad}(G)$ 的全部图完全解决！
2. 唯一悬而未决的狭窄地带是：$\delta(G)=1$ 且 $\text{diam}(G) + 2 \le 2\text{rad}(G)$（且 $\text{rad}(G) \ge 3$）。
3. 我们将用 Python 对这一狭窄极值地带做深度定向搜索（寻找反例或验证结构边界），随后在 Lean 4 中完成严格的形式化证伪或结构归约与紧性定理证明。
