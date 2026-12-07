# Open Conjectures in Lean 4: Self-Contained Formal Proofs, Structural Reductions & Sharpness Results

[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](https://lean-lang.org/)
[![Zero Sorry](https://img.shields.io/badge/sorry-0-brightgreen.svg)](#verification--axiom-audit)
[![Standard Axioms Only](https://img.shields.io/badge/Axioms-Standard%20Only-success.svg)](#verification--axiom-audit)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-lightgrey.svg)](https://www.apache.org/licenses/LICENSE-2.0)

> **Self-contained, zero-`sorry` Lean 4 formalizations and human-readable proofs for active open conjectures across Graph Theory, Number Theory, and Combinatorial Game Theory.**  
> 本仓库针对多领域至今仍未解决（OPEN）的数学与计算科学前沿猜想，提供**零 `sorry`、纯 Lean 4.36.0 核心库自包含形式化证明**（无需拉取庞大 Mathlib 编译缓存）、Python 计算探索脚本及完整的人类可读自然语言数学解析报告。

---

## 跨领域形式化成果总览 (Summary of Formalized Results)

| 课题 / 编号 | 领域 (Domain) | 查新状态 | 核心突破与形式化定理 | Lean 4 源码 | 自然语言报告 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **WOWII Conjecture 40**<br>*(DeLaViña / Graffiti.pc)* | 图论 / 极值组合 | **OPEN** | 证明 $2f(G) \ge b(G)+2$（奇数 $b(G)$ 为 $+3$）；完备解决所有可迹图（$p(G)=1$）与 $(p=2, b\text{ odd})$；归约潜在反例；在 $C_4$ 上证明精确紧性 | [`WowConjecture40.lean`](lean_project/FrontierMath/WowConjecture40.lean) | [`WOWII_CONJECTURE_40_REPORT.md`](docs/WOWII_CONJECTURE_40_REPORT.md) |
| **WOWII Conjecture 84**<br>*(DeLaViña / Graffiti.pc)* | 图论 / 极值组合 | **OPEN** | 证明 $\text{tree}(G) \ge \text{diam}(G)+1$；完备解决 $\delta(G)\ge 2$、$\text{diam}+1 \ge 2\text{rad}$ 及 $\text{rad}(G) \le 2$；归约反例至 $\delta=1 \land \text{rad}\ge 3$；在 $C_4+\text{pendant}$ 证明紧性 | [`WowConjecture84Proofs.lean`](lean_project/FrontierMath/WowConjecture84Proofs.lean)<br>[`WowConjecture84Sharpness.lean`](lean_project/FrontierMath/WowConjecture84Sharpness.lean) | [`WOWII_CONJECTURE_84_REPORT.md`](docs/WOWII_CONJECTURE_84_REPORT.md) |
| **OEIS A001146**<br>*(Hasler's Conjecture, 2015)* | 初等数论 / 整除 | **OPEN** | 完全构造性证明 $(2^m-1)\mid(2^n-1) \iff m\mid n$、正向全解 $k=2^{2^n}$、$2\mid k$、$k\ge 16$、模二分律 $4\mid k \lor 10\mid k$，并彻底解决所有 2 的幂 $k=2^a$ | [`HaslerA001146.lean`](lean_project/FrontierMath/HaslerA001146.lean) | [`HASLER_A001146_REPORT.md`](docs/HASLER_A001146_REPORT.md) |
| **Catch-Up Game Conjecture**<br>*(Isaksen et al., 2015)* | 组合博弈论 | **OPEN** | 证明分差平移不变性（DP 状态归约理论基础）、奇数总和无平局定理（全部 $N \equiv 1,2 \pmod 4$ 必非平局），以及 $N=3,4$ 内核直接验证平局 | [`CatchUpGame.lean`](lean_project/FrontierMath/CatchUpGame.lean) | [`CATCHUP_CONJECTURE_REPORT.md`](docs/CATCHUP_CONJECTURE_REPORT.md) |

---

## 仓库目录结构 (Repository Structure)

```text
.
├── docs/                                   # 人类可读自然语言证明、蓝图与审计报告
│   ├── WOWII_CONJECTURE_40_REPORT.md
│   ├── WOWII_CONJECTURE_84_REPORT.md
│   ├── HASLER_A001146_REPORT.md
│   └── CATCHUP_CONJECTURE_REPORT.md
├── lean_project/                           # 纯 Lean 4.36.0 自包含形式化工程
│   ├── FrontierMath/
│   │   ├── WowConjecture84.lean            # 有限简单图、最短路距离、半径、直径、诱导树
│   │   ├── WowConjecture84Proofs.lean      # 最短路诱导树、δ≥2/rad≤2 解决与反例归约
│   │   ├── WowConjecture84Sharpness.lean   # C4+pendant 紧性取等证明
│   │   ├── WowConjecture40.lean            # 诱导森林、二分图、路径覆盖数与 C4 紧性
│   │   ├── HaslerA001146.lean              # OEIS A001146 构造性数论证明族
│   │   ├── CatchUpGame.lean                # Catch-Up 博弈平移不变性、奇偶不变量与内核验证
│   │   └── Audit.lean                      # 26 项核心定理 #print axioms 公理审计
│   └── lakefile.toml
├── research_targets/                       # 开放猜想调研与 Python 计算实验日志
│   ├── RESEARCH_SURVEY.md                  # 从 1,918 个 formal-conjectures 开放题中筛选的调研报告
│   ├── targets.json
│   └── EXPERIMENT_LOG.md
└── scripts/                                # Python 扫描、反例搜索与 DP 求解脚本
```

---

## 本地一键复现与验证 (Verification & Axiom Audit)

本项目不依赖重型外部库，只需本地安装 Lean 4（`leanprover/lean4:v4.36.0`），即可在数秒内从零编译并完成全部 26 项核心定理的公理审计：

```bash
cd lean_project
lake build
```

实测输出：`Build completed successfully (32 jobs).`，零错误、零警告，且 [`Audit.lean`](lean_project/FrontierMath/Audit.lean) 验证：
- 全项目零 `sorry`、零 `admit`、零自定义 `axiom`；
- `HaslerA001146` 全部 6 项数论定理均为完全构造性证明，仅依赖 `[propext, Quot.sound]`；
- `CatchUpGame.catchUp_N3_draw` 与 `catchUp_N4_draw` 仅依赖 `[propext]`；
- 其余定理均仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`。

---

## 检索关键词 (Keywords & Related Benchmarks)
`Lean 4` · `Formal Mathematics` · `Open Conjectures` · `google-deepmind/formal-conjectures` · `Written on the Wall II` · `WOWII Conjecture 40` · `WOWII Conjecture 84` · `OEIS A001146` · `Hasler Conjecture` · `Catch-Up Game Conjecture` · `Graph Theory` · `Number Theory` · `Combinatorial Game Theory` · `Zero Sorry`

---

## AI 协作与透明声明（遵循《莱顿宣言》）
本项目遵循 2026 年《莱顿宣言》（*Leiden Declaration on AI and Mathematics*）的学术透明原则：查新检索、Python 实验脚本、Lean 4 形式化证明及自然语言报告均在 AI 协同下完成；所有数学结论的逻辑严密性均由 **Lean 4.36.0 内核**机械验证，并附完整自然语言解析供人类学者审阅与推进。
