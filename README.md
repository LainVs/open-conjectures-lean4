# FrontierMath: AI-Assisted Open Conjecture Exploration & Lean 4 Formalization

> **从“AI 暴力生成”走向“形式化验证 + 人类可读理解”**  
> 本项目是一个面向开放数学/图论/数论猜想的自动化探索与形式化验证工作站：先通过查新与大规模扫描、Python 计算实验锁定至今仍未解决的高价值开放问题，再使用 **Lean 4.36.0** 纯核心库完成零 `sorry` 的严格形式化证明，并配套撰写完整的人类可读自然语言数学报告。

---

## 核心成果摘要 (Key Results)

### 成果一：WOWII Conjecture 40 的形式化结构归约与紧性证明（`WowConjecture40.lean`）
针对 2004 年起开放、且经查新至今仍未解决的图论猜想 **Written on the Wall II — Conjecture 40**（$2 f(G) \ge p(G) + b(G) + 1$）：
1. **独立集扩展引理** (`forest_add_one_of_independent`)：任意独立集加入单个顶点必构成诱导森林。
2. **森林-二分图通用下界** (`two_mul_forest_ge_bipartite_add_two` / `..._of_odd`)：证明对任意非平凡连通图，$2f(G) \ge b(G) + 2$；当 $b(G)$ 为奇数时，$2f(G) \ge b(G) + 3$。
3. **主干图族完备解决**：
   - `conjecture40_of_pathCover_eq_one`：全部可迹图（存在哈密顿路，$p(G)=1$）满足猜想；
   - `conjecture40_of_pathCover_two_odd_bipartite`：$p(G)=2$ 且 $b(G)$ 为奇数的图满足猜想。
4. **反例必要条件归约** (`conjecture40_counterexample_necessary_conditions`)：任何潜在反例必满足 $p(G) \ge 2$ 且 $(p(G)=2 \implies b(G)$ 为偶数$)$。
5. **紧性极值定理** (`conjecture40_sharp_C4`)：在 $C_4$ 上严格证明 $p=1, b=4, f=3$，精确取等 $1 + 4 + 1 = 2 \cdot 3$。

### 成果二：WOWII Conjecture 84 的形式化结构归约与紧性证明（`WowConjecture84*.lean`）
针对经典图论猜想 **Written on the Wall II — Conjecture 84**（$\text{tree}(G) \ge 2\cdot\text{rad}(G)/\delta(G)$）：
1. **最短路径诱导树定理** (`tree_ge_diam_add_one`, `tree_ge_rad_add_one`)：$\text{tree}(G) \ge \text{diam}(G)+1 \ge \text{rad}(G)+1$。
2. **叶邻点半径-直径分离引理** (`diam_ge_rad_add_one_of_minDeg_eq_one`)：$\delta(G)=1 \land \text{diam}(G)\ge 2 \implies \text{rad}(G)+1 \le \text{diam}(G)$。
3. **三大完备图族解决**：$\delta(G) \ge 2$（`conjecture84_of_minDeg_ge_two`）、$\text{diam}(G)+1 \ge 2\text{rad}(G)$（`conjecture84_of_diam_ge`）、以及全部 **$\text{rad}(G) \le 2$** 的图（`conjecture84_of_rad_le_two`）。
4. **强化反例归约** (`conjecture84_counterexample_necessary_conditions_strong`)：任何潜在反例必落入 $\delta(G)=1 \land \text{diam}(G)+2 \le 2\text{rad}(G) \land \text{rad}(G) \ge 3$。
5. **紧性极值定理** (`conjecture84_sharp_C4_pendant`)：在 $C_4 + \text{pendant}$ 上严格证明 $\delta=1, \text{rad}=2, \text{tree}=4$ 精确取等；Python 实验还发现 $Q_3 + \text{pendant}$（$n=9$）同样取等。

> **English Summary**: This repository combines Python computational exploration with self-contained Lean 4.36.0 formalizations (zero `sorry`, standard axioms only) of open conjectures from *Written on the Wall II* (sourced from `google-deepmind/formal-conjectures`):
> - **WOWII Conjecture 40** ($2f(G) \ge p(G) + b(G) + 1$): Formally proves $2f(G) \ge b(G) + 2$ (and $+3$ for odd $b(G)$), resolving all traceable graphs ($p(G)=1$) and $(p(G)=2, b(G)\text{ odd})$, reducing counterexamples to $p(G) \ge 2$, and verifying sharpness on $C_4$.
> - **WOWII Conjecture 84** ($\text{tree}(G) \ge 2\cdot\text{rad}(G)/\delta(G)$): Formally proves $\text{tree}(G) \ge \text{diam}(G)+1$, resolves all graphs with $\delta(G)\ge 2$, $\text{diam}(G)+1 \ge 2\text{rad}(G)$, or $\text{rad}(G) \le 2$, narrows counterexamples to $\delta(G)=1 \land \text{diam}(G)+2 \le 2\text{rad}(G) \land \text{rad}(G) \ge 3$, and proves sharpness on $C_4+\text{pendant}$.

---

## 项目结构

```text
.
├── docs/
│   ├── WOWII_CONJECTURE_40_REPORT.md   # WOWII #40 自然语言证明与审计报告
│   └── WOWII_CONJECTURE_84_REPORT.md   # WOWII #84 自然语言证明与审计报告
├── lean_project/                       # 纯 Lean 4.36.0 形式化工程
│   ├── FrontierMath/
│   │   ├── WowConjecture84.lean        # 有限简单图、距离、半径、直径、诱导树定义
│   │   ├── WowConjecture84Proofs.lean  # 最短路诱导树、δ≥2/rad≤2 解决与结构归约
│   │   ├── WowConjecture84Sharpness.lean # C4+pendant 紧性取等定理
│   │   ├── WowConjecture40.lean        # WOWII #40 森林/二分图/路径覆盖证明与 C4 紧性
│   │   └── Audit.lean                  # 15 项核心定理 #print axioms 标准公理审计
│   └── lakefile.toml
├── research_targets/
│   ├── RESEARCH_SURVEY.md              # 12 个跨领域开放课题调研报告（从 1,918 题中筛选）
│   ├── targets.json                    # 结构化课题清单
│   └── EXPERIMENT_LOG.md               # Python 反例搜索与极值实验记录
└── scripts/                            # Python 扫描与计算探索脚本
```

---

## 本地一键复现与验证

需已安装 Lean 4（`leanprover/lean4:v4.36.0`）：

```bash
cd lean_project
lake build
```

预期输出：`Build completed successfully (26 jobs).`，且 `FrontierMath/Audit.lean` 打印全部 15 项定理均仅依赖 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`。

---

## AI 协作与透明声明（遵循《莱顿宣言》）

本项目遵循 2026 年《莱顿宣言》（*Leiden Declaration on AI and Mathematics*）的学术透明原则：查新、Python 搜索、Lean 4 证明与自然语言报告均在 AI 协同下完成；所有定理的逻辑正确性均由 **Lean 4.36.0 内核**机械验证，并附完整自然语言解析供人类审阅。
