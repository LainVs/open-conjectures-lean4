# FrontierMath: AI-Assisted Open Conjecture Exploration & Lean 4 Formalization

> **从“AI 暴力生成”走向“形式化验证 + 人类可读理解”**  
> 本项目是一个面向开放数学/图论/数论猜想的自动化探索与形式化验证工作站：先通过大规模扫描与 Python 计算实验锁定高价值开放问题，再使用 **Lean 4.36.0** 核心库完成零 `sorry` 的严格形式化证明，并配套撰写完整的人类可读自然语言数学报告。

---

## 核心成果摘要 (Key Results)

针对 2004 年起开放的经典图论猜想 **Written on the Wall II — Conjecture 84**（DeLaViña / *Graffiti.pc*，收录于 `google-deepmind/formal-conjectures`）：
$$\text{tree}(G) \ge \frac{2 \cdot \text{rad}(G)}{\delta(G)}$$

本项目在纯 Lean 4 核心库（无重型外部依赖）下独立完成了自包含形式化定义与以下严格证明：
1. **最短路径诱导树定理** (`tree_ge_diam_add_one`, `tree_ge_rad_add_one`)：证明任意有限连通图中 $\text{tree}(G) \ge \text{diam}(G) + 1 \ge \text{rad}(G) + 1$。
2. **主干图族完备解决**：
   - `conjecture84_of_minDeg_ge_two`：对所有最小度 $\delta(G) \ge 2$ 的有限连通图，猜想严格成立；
   - `conjecture84_of_diam_ge`：对所有满足 $\text{diam}(G) + 1 \ge 2 \cdot \text{rad}(G)$ 的图（包含所有树），猜想成立。
3. **潜在反例结构归约** (`conjecture84_counterexample_necessary_conditions`)：证明任何潜在反例必落入 $\delta(G)=1 \land \text{diam}(G)+2 \le 2\cdot\text{rad}(G) \land \text{rad}(G) \ge 2$ 的极值窄带。
4. **紧性极值定理** (`conjecture84_sharp_C4_pendant`)：在 5 顶点极值图 $C_4 + \text{pendant}$ 上严格证明 $\delta=1, \text{rad}=2, \text{tree}=4$ 精确取等，证明系数 $2$ 为紧界。
5. **计算扩展发现**：Python 定向搜索进一步发现三维超立方体加悬垂点 $Q_3 + \text{pendant}$（$n=9, \text{rad}=3, \text{tree}=6$）同样精确取等，且 $n \le 12$ 模拟退火未发现反例。

> **English Summary**: This repository combines Python computational exploration with self-contained Lean 4.36.0 formalization to analyze open mathematical conjectures (sourced from `google-deepmind/formal-conjectures`, OEIS, and *Written on the Wall II*). For **WOWII Conjecture 84** ($\text{tree}(G) \ge 2\cdot\text{rad}(G)/\delta(G)$), we formally prove in Lean 4 (zero `sorry`, standard axioms only) that the conjecture holds for all connected graphs with $\delta(G) \ge 2$ or $\text{diam}(G)+1 \ge 2\cdot\text{rad}(G)$, reduce any counterexample to $\delta(G)=1 \land \text{diam}(G)+2 \le 2\cdot\text{rad}(G)$, and formally verify sharpness on $C_4 + \text{pendant}$.

---

## 项目结构

```text
.
├── docs/
│   └── WOWII_CONJECTURE_84_REPORT.md   # 完整自然语言证明、蓝图与公理审计报告
├── lean_project/                       # 纯 Lean 4.36.0 形式化工程
│   ├── FrontierMath/
│   │   ├── WowConjecture84.lean        # 有限简单图、距离、半径、直径、诱导树定义
│   │   ├── WowConjecture84Proofs.lean  # 最短路诱导树、δ≥2/高直径解决与结构归约
│   │   ├── WowConjecture84Sharpness.lean # C4+pendant 紧性取等定理
│   │   └── Audit.lean                  # #print axioms 标准公理审计
│   └── lakefile.toml
├── research_targets/
│   ├── RESEARCH_SURVEY.md              # 12 个跨领域开放课题调研报告（从 1,918 题中筛选）
│   ├── targets.json                    # 结构化课题清单
│   └── EXPERIMENT_LOG.md               # Python 反例搜索与极值实验记录
└── scripts/                            # Python 扫描与计算探索脚本
    ├── scan_open_conjectures.py
    ├── search_wow84_extremal.py
    ├── explore_wow84_and_133.py
    └── explore_oeis*.py
```

---

## 本地一键复现与验证

需已安装 Lean 4（本项目使用 `leanprover/lean4:v4.36.0`）：

```bash
cd lean_project
lake build
```

预期输出：`Build completed successfully (23 jobs).`，且 `FrontierMath/Audit.lean` 会打印所有核心定理的公理依赖，仅包含 `[propext, Classical.choice, Quot.sound]`，无任何 `sorryAx`。

---

## AI 协作与透明声明（遵循《莱顿宣言》）

本项目遵循 2026 年《莱顿宣言》（*Leiden Declaration on AI and Mathematics*）的学术透明原则：
- 课题扫描、Python 数值搜索脚本、Lean 4 形式化证明及自然语言文档整理均在 AI 协同下完成；
- 所有数学结论的逻辑正确性均由 **Lean 4.36.0 内核**机械验证，不依赖对大语言模型自然语言输出的信任；
- 同期发布的完整自然语言解析文档旨在消除“黑箱证明”的可读性障碍，欢迎人类学者与开源社区审阅与进一步推进剩余窄带情形。
