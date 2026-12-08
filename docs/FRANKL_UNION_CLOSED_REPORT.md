# Frankl 并闭集猜想（Frankl's Union-Closed Sets Conjecture, 1979）形式化与结构定理研究报告

> **Lean 4 源码**：[`FranklUnionClosed.lean`](../lean_project/FrontierMath/FranklUnionClosed.lean)  
> **审计模块**：[`Audit.lean`](../lean_project/FrontierMath/Audit.lean)  
> **核心状态**：**OPEN（尚未被证毕）**（2022 年 Gilmer 等人突破至一般下界 $\approx 0.38234$ ，但经典的 $1/2$ 猜想至今仍未完全解决）

---

## 1. 问题背景与查新状态

**Frankl 并闭集猜想（1979）**是极值集合论与信息论中最著名的未解问题之一：

> 设 $\mathcal{F}$ 是一个有限非空**并闭集族**（即对任意 $A, B \in \mathcal{F}$ ，都有 $A \cup B \in \mathcal{F}$ ），且 $\mathcal{F}$ 至少包含一个非空集合。则必存在某个元素 $x$ ，使得包含 $x$ 的集合数不少于总集合数的一半，即：
>
> $$2 \cdot \lvert\{S \in \mathcal{F} : x \in S\}\rvert \ge \lvert\mathcal{F}\rvert.$$

尽管 2022 年底 Gilmer 利用信息熵方法取得了里程碑式突破（证明了常数下界 $0.01$ ，随后 Alweiss–Huang–Sellke、Chase–Lovett、Cambie 将其推进到 $\frac{3-\sqrt{5}}{2} \approx 0.38234$ ），但距离原始猜想的 $1/2$ 上界仍有本质鸿沟。

---

## 2. 本仓库已形式化证明的 6 项定理（零 `sorry`）

我们在纯 Lean 4.36.0 核心库中（不依赖 Mathlib），对有限集族 `FinSet n := Fin n → Bool` 建立了无重复列表模型与 `DecidableEq` 判定，并形式化证明了以下核心结构定理：

| 定理名称 | 数学内容 | 核心证明思路 |
| :--- | :--- | :--- |
| `frankl_of_singleton` | 若并闭集族 $\mathcal{F}$ 含单元素集 $\{a\}$ ，则 $2 \cdot \text{freq}(\mathcal{F}, a) \ge \lvert\mathcal{F}\rvert$ | 在不包含 $a$ 的子族 $\mathcal{F}_0$ 上构造映射 $S \mapsto S \cup \{a\}$ ，证明其单射且落入 $\mathcal{F}_1$ |
| `frankl_of_pair` | 若并闭集族 $\mathcal{F}$ 含二元集 $P = \{a, b\}$ （ $a \ne b$ ），则 $2 \cdot \text{freq}(\mathcal{F}, a) \ge \lvert\mathcal{F}\rvert$ 或 $2 \cdot \text{freq}(\mathcal{F}, b) \ge \lvert\mathcal{F}\rvert$ | 将 $\mathcal{F}$ 四分划为 $\mathcal{F}_{00}, \mathcal{F}_{10}, \mathcal{F}_{01}, \mathcal{F}_{11}$ ，证明 $S \mapsto S \cup P$ 是从 $\mathcal{F}_{00}$ 到 $\mathcal{F}_{11}$ 的单射，从而 $\lvert\mathcal{F}_{00}\rvert \le \lvert\mathcal{F}_{11}\rvert$ |
| `frankl_counterexample_min_size_three` | **最小反例基数下界定理**：任何违反 Frankl 猜想的并闭集族，其所有非空成员集合的基数必须满足 $\lvert P\rvert \ge 3$ | 结合 `frankl_of_singleton`（排除 $\lvert P\rvert=1$ ）与 `frankl_of_pair`（排除 $\lvert P\rvert=2$ ）直接导出矛盾 |
| `powersetTwo_nodup` | $\text{Fin } 2$ 全幂集 $\mathcal{P}(\text{Fin } 2)$ 无重复 | `decide` 内核直接验证 |
| `powersetTwo_union_closed` | $\mathcal{P}(\text{Fin } 2)$ 为并闭集族 | 对 $4 \times 4$ 组合穷举并由 `decide` 验证 |
| `frankl_powerset_two_sharp` | **紧性（Sharpness）定理**：在 $\mathcal{P}(\text{Fin } 2)$ 中，对任意 $x \in \text{Fin } 2$ 精确取等 $2 \cdot \text{freq}(\mathcal{F}, x) = \lvert\mathcal{F}\rvert = 4$ | `decide +revert` 内核验证 |

---

## 3. 自然语言核心证明解析（二元集情形 `frankl_of_pair`）

设 $P = \{a, b\} \in \mathcal{F}$ （ $a \ne b$ ）。按元素 $a, b$ 的隶属关系，将 $\mathcal{F}$ 划分为 4 个两两不交的子族：
- $\mathcal{F}_{00} = \{S \in \mathcal{F} : a \notin S \land b \notin S\}$
- $\mathcal{F}_{10} = \{S \in \mathcal{F} : a \in S \land b \notin S\}$
- $\mathcal{F}_{01} = \{S \in \mathcal{F} : a \notin S \land b \in S\}$
- $\mathcal{F}_{11} = \{S \in \mathcal{F} : a \in S \land b \in S\}$

显然：
$$|\mathcal{F}| = |\mathcal{F}_{00}| + |\mathcal{F}_{10}| + |\mathcal{F}_{01}| + |\mathcal{F}_{11}|,$$
$$\text{freq}(\mathcal{F}, a) = |\mathcal{F}_{10}| + |\mathcal{F}_{11}|, \qquad \text{freq}(\mathcal{F}, b) = |\mathcal{F}_{01}| + |\mathcal{F}_{11}|.$$

考虑映射 $\phi(S) = S \cup \{a, b\}$ 作用在 $\mathcal{F}_{00}$ 上：
1. 由 $\mathcal{F}$ 的并闭性及 $P \in \mathcal{F}$ ，对任意 $S \in \mathcal{F}_{00}$ 有 $\phi(S) \in \mathcal{F}$ ，且 $a, b \in \phi(S)$ ，故 $\phi(S) \in \mathcal{F}_{11}$ ；
2. 若 $S_1, S_2 \in \mathcal{F}_{00}$ 满足 $S_1 \cup P = S_2 \cup P$ ，则在 $y \notin \{a, b\}$ 处有 $S_1(y) = S_2(y)$ ，在 $a, b$ 处两者均为假，故 $S_1 = S_2$ （单射）。

由此立得 $|\mathcal{F}_{00}| \le |\mathcal{F}_{11}|$ ，于是：
$$2 \cdot \text{freq}(\mathcal{F}, a) + 2 \cdot \text{freq}(\mathcal{F}, b) = 2|\mathcal{F}_{10}| + 2|\mathcal{F}_{01}| + 4|\mathcal{F}_{11}| \ge 2(|\mathcal{F}_{00}| + |\mathcal{F}_{10}| + |\mathcal{F}_{01}| + |\mathcal{F}_{11}|) = 2|\mathcal{F}|.$$
因此至少有一个元素的出现频率 $\ge |\mathcal{F}|/2$ 。

---

## 4. Lean 4 公理审计日志

`lake build` 实测所有 6 项定理仅依赖 Lean 4 标准公理：
```text
'FranklUnionClosed.frankl_of_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklUnionClosed.frankl_of_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklUnionClosed.frankl_counterexample_min_size_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklUnionClosed.powersetTwo_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklUnionClosed.powersetTwo_union_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklUnionClosed.frankl_powerset_two_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```
