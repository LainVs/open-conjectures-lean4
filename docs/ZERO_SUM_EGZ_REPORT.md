# 加性组合与零和理论：Cauchy–Davenport 定理与完整 Erdős–Ginzburg–Ziv 定理的 Lean 4 形式化报告

> **核心模块**：[`ZeroSumEGZ.lean`](file:///c:/Users/Lenovo/Desktop/uni_project/lean_project/FrontierMath/ZeroSumEGZ.lean)  
> **底层依赖**：[`FiniteFieldChar.lean`](file:///c:/Users/Lenovo/Desktop/uni_project/lean_project/FrontierMath/FiniteFieldChar.lean)（纯 Lean 4.36.0 标准库，零 Mathlib，零 `sorry`）  
> **形式化审计**：[`Audit.lean`](file:///c:/Users/Lenovo/Desktop/uni_project/lean_project/FrontierMath/Audit.lean) 中全部 5 个核心定理仅依赖 Lean 4 标准公理（`propext`, `Classical.choice`, `Quot.sound`）

---

## 1. 研究背景与主定理概览

加性组合（Additive Combinatorics）与零和理论（Zero-Sum Theory）研究有限阿贝尔群中的和集（sumset）下界与零和子列存在性。本工作在不依赖任何外部数学库（零 Mathlib）的纯 Lean 4 环境下，从有限域逆元与循环游走引理出发，完整证明了 **Cauchy–Davenport 定理** 与 **1961 年 Erdős–Ginzburg–Ziv (EGZ) 定理**（含素数情形、乘法归约、一般合数全情形以及精确紧性反例）。

| 序号 | 定理名称 | Lean 形式化标识 | 数学陈述摘要 |
| :---: | :--- | :--- | :--- |
| 1 | **Cauchy–Davenport 定理** | `cauchy_davenport` | 对任意素数 $p$ 及非空子集 $A, B \subseteq \mathbb{F}_p$ ，有 $\min(p, \lvert A\rvert + \lvert B\rvert - 1) \le \lvert A +_p B\rvert$ |
| 2 | **素数 EGZ 定理** | `egz_prime` | 任意长度为 $2p - 1$ 的整数序列必存在长度为 $p$ 的下标子集，其元素和被 $p$ 整除 |
| 3 | **乘法 EGZ 归约** | `egz_mul` | 若 $m, n \ge 1$ 均满足 EGZ 性质，则乘积 $m \cdot n$ 亦满足 EGZ 性质 |
| 4 | **完整 EGZ 定理 (1961)** | `erdos_ginzburg_ziv` | 对所有正整数 $n \ge 1$ ，任意 $2n - 1$ 个整数中必存在 $n$ 个整数之和被 $n$ 整除 |
| 5 | **EGZ 精确紧性** | `egz_sharp` | 对所有 $n \ge 1$ ，长度为 $2n - 2$ 的序列 $0^{n-1} 1^{n-1}$ 不存在任何 $n$ 元零和子列（ $\bmod n$ ） |

---

## 2. Cauchy–Davenport 定理的证明架构（Dyson $e$-变换）

为在纯 Lean 4 核心中完成无 Mathlib 证明，我们实现了自定义去重结构 `dedup`、模 $p$ 和集 `sumsetMod`、交集 `interList` 与并集 `unionList`，并建立了：

1. **容斥恒等式**（`length_union_add_inter`）：对无重复列表 $A, B$ ，有 $\lvert A \cup B\rvert + \lvert A \cap B\rvert = \lvert A\rvert + \lvert B\rvert$ 。
2. **平移不变性**（`length_sumsetMod_translate`）：对任意平移 $s$ ，和集大小 $\lvert A +_p (B + s)\rvert = \lvert A +_p B\rvert$ 保持不变。
3. **循环游走退出引理**（`cyclic_walk_exit`）：当 $p$ 为素数、 $A \neq \emptyset$ 且 $\lvert A\rvert < p$ 时，对任意非零步长 $0 < d < p$ ，利用 `FiniteFieldChar.invMod` 构造 $a_0 + k d \equiv u \pmod p$ （其中 $u \notin A$ ），取最小退出步数即得 $a \in A$ 满足 $(a + d) \bmod p \notin A$ 。
4. **Dyson $e$-变换归纳**（`cauchy_davenport`）：对 $\lvert B\rvert$ 作强归纳。当 $\lvert B\rvert \ge 2$ 时，取 $b_0 \neq b_1 \in B$ 与步长 $d = (b_1 - b_0) \bmod p$ ，将 $B$ 平移为 $B' = B + (a - b_0)$ ，使得 $a \in A \cap B'$ （非空）且 $(a + d) \bmod p \in B' \setminus A$ ，从而 $1 \le \lvert A \cap B'\rvert < \lvert B\rvert$ 。由 $(A \cup B') +_p (A \cap B') \subseteq A +_p B'$ 及归纳假设即得结论。

---

## 3. 从 Cauchy–Davenport 到完整 EGZ 定理

### 3.1 素数情形（`egz_prime`）

1. 将长度为 $2p - 1$ 的输入序列 `xs : List Int` 映射为 `(xs[i] % p, i)` 对，并通过经过验证的插入排序 `sortPairs` 按模 $p$ 余数非降序排列为 $L = [(x_0, i_0), \dots, (x_{2p-2}, i_{2p-2})]$ 。
2. **情形一（长平台）**：若存在 $0 \le i < p$ 使得 $x_i = x_{i + p - 1}$ ，则单调性保证 $x_i = x_{i+1} = \dots = x_{i+p-1}$ ，这 $p$ 个元素之和为 $p x_i \equiv 0 \pmod p$ 。
3. **情形二（全异对与迭代和集）**：否则对所有 $0 \le i \le p - 2$ 均有 $x_i \neq x_{i+p}$ 。以中心元素 $x_{p-1}$ 为初始单点集，依次对 $p - 1$ 个二元集 $B_i = \{x_i, x_{i+p}\}$ 应用 `cauchy_davenport`（`egz_prime_sumset`），每次使可达余数集规模至少增加 $1$ ，最终达到 $\lvert S\rvert = p$ ，必包含 $0 \in S$ ，并由构造性见证直接给出对应的 $p$ 元无重复下标列表 `idx`。

### 3.2 乘法归约与合数全情形（`egz_mul` & `erdos_ginzburg_ziv`）

- **贪心抽块**（`egz_extract_blocks`）：给定长度为 $2mn - 1$ 的序列与任意剩余下标集 `avail`，只要 $\lvert \text{avail}\rvert \ge 2n - 1$ ，即可由 `EGZProp n` 抽出一个长度为 $n$ 且和被 $n$ 整除的下标块 $B_j$ ，并从 `avail` 中滤除。共可抽出 $2m - 1$ 个两两不交的 $n$ 元块 $B_1, \dots, B_{2m-1}$ 。
- **商序列二次应用**（`egz_mul`）：令 $q_j = (\sum B_j) / n$ ，对长度为 $2m - 1$ 的整数序列 $[q_1, \dots, q_{2m-1}]$ 应用 `EGZProp m`，选出 $m$ 个块合并即得长度为 $mn$ 且和被 $mn$ 整除的下标集。
- **素因子分解强归纳**（`erdos_ginzburg_ziv`）：对 $n \ge 1$ 作强归纳；当 $n \ge 2$ 时，通过经验证的最小素因子算法 `minFacAux` 将 $n$ 分解为 $n = p \cdot m$ （ $p$ 为素数且 $1 \le m < n$ ），结合 `egz_prime`、`ih m` 与 `egz_mul` 立即完成证明。

### 3.3 精确紧性（`egz_sharp`）

构造显式序列 `List.replicate (n - 1) 0 ++ List.replicate (n - 1) 1`（长度 $2n - 2$ ）。任意 $n$ 元下标子集必包含 $c \in [1, n - 1]$ 个下标 $\ge n - 1$ 的元素，故其和等于 $c \in \{1, \dots, n - 1\}$ ，不可能被 $n$ 整除。
