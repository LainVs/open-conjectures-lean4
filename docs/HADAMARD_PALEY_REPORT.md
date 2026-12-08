# Hadamard 矩阵猜想（1893）形式化：有限域特征和、必要性定理与完整 Paley I / II 型全素数构造报告

> **Lean 4 源码**：[`FiniteFieldChar.lean`](../lean_project/FrontierMath/FiniteFieldChar.lean) · [`HadamardConjecture.lean`](../lean_project/FrontierMath/HadamardConjecture.lean)  
> **审计模块**：[`Audit.lean`](../lean_project/FrontierMath/Audit.lean)  
> **核心状态**：**OPEN（一般 $4k$ 情形尚未证毕）**（2026 年 8 月阶数 668 已被攻克，使得 2000 以下已无未解反例/空缺，但对任意正整数 $k$ 是否均存在 $4k$ 阶 Hadamard 矩阵依然是代数组合与正交设计领域最著名的未解猜想之一）

---

## 1. 问题背景与核心难点

若 $n \times n$ 矩阵 $H$ 的所有元素均取自 $\{-1, +1\}$ ，且任意两行两两正交（ $H H^\top = n I_n$ ），则称 $H$ 为 $n$ 阶 **Hadamard 矩阵**。**Hadamard 猜想（1893）**断言：对任意正整数 $k$ ，均存在 $4k$ 阶 Hadamard 矩阵。

与初等数论或有限布尔搜索不同，证明 Paley 无限构造族在纯 Lean 4 核心库（零 Mathlib）中需要从零搭建完整的**有限域 $\mathbb{F}_p$ 二次特征理论**：
1. 扩展欧几里得算法 `extGcd` 与模逆元 `invMod`；
2. 有限列表求和的双射不变性；
3. 二次剩余计数 $|QR| = |QNR| = (p-1)/2$ 与特征正交性 $\sum_{x \in \mathbb{F}_p} \chi(x) = 0$ ；
4. Legendre 特征的完全可乘性 $\chi(ab) = \chi(a)\chi(b)$ ；
5. 对 $p \equiv 3 \pmod 4$ 证明 $\chi(-1) = -1$ ；
6. **Jacobsthal 特征和恒等式** $\sum_{x \in \mathbb{F}_p} \chi(x)\chi(x+c) = -1$ （ $c \not\equiv 0 \pmod p$ ）。

---

## 2. 本仓库已形式化证明的 20 项定理（零 `sorry`）

### 模块 A：有限域 $\mathbb{F}_p$ 二次特征与 Jacobsthal 和（[`FiniteFieldChar.lean`](../lean_project/FrontierMath/FiniteFieldChar.lean)）

| 定理名称 | 数学内容 | 核心证明方法 |
| :--- | :--- | :--- |
| `mul_invMod_eq_one` | 素数模逆存在性： $a \cdot a^{-1} \equiv 1 \pmod p$ | 自建递归扩展欧几里得算法 `extGcd` 与 Bézout 恒等式 |
| `prime_dvd_mul` | Euclid 引理： $p \mid ab \implies p \mid a \lor p \mid b$ | 由 `mul_invMod_eq_one` 直接导出 |
| `card_quadRes_eq` | 奇素数二次剩余计数： $\lvert QR\rvert = (p-1)/2$ | 构造 $\{1, \dots, (p-1)/2\} \to QR$ 的平方双射 $x \mapsto x^2 \bmod p$ |
| `sum_chi_zero` | 特征零和： $\sum_{x=0}^{p-1} \chi(x) = 0$ | 结合 $\lvert QR\rvert = \lvert QNR\rvert = (p-1)/2$ |
| `chi_mul` | 特征可乘性： $\chi(ab) = \chi(a)\chi(b)$ | 当 $a,b \in QNR$ 时利用 $x \mapsto ax$ 将 $QR$ 单射满射至 $QNR$ ，从而迫使 $b \mapsto ab \in QR$ |
| `chi_neg_one_of_mod4_eq3` | 对 $p \equiv 3 \pmod 4$ 有 $\chi(-1) = -1$ | 若 $\chi(-1)=1$ ，则 $x \mapsto p - x$ 是 $QR$ 上的无不动点对合，迫使 $2 \mid \frac{p-1}{2}$ ，与 $p \equiv 3 \pmod 4$ 矛盾 |
| `jacobsthal_sum` | **Jacobsthal 和**： $\sum_{x=0}^{p-1} \chi(x)\chi(x+c) = -1$ | 利用 $\chi(x)\chi(x+c) = \chi(1 + c x^{-1})$ 及双射 $x \mapsto (1 + c x^{-1}) \bmod p$ 映至 $\mathbb{F}_p \setminus \{1\}$ |
| `chi_neg_one_of_mod4_eq1` | **第一补充律 ($p \equiv 1 \pmod 4$)**： $\chi(-1) = 1$ | 结合 Wilson 定理 $(p-1)! \equiv -1 \pmod p$ 与乘法性得出 $((p-1)/2)!^2 \equiv -1 \pmod p$ |

### 模块 B：Hadamard 矩阵与完整 Paley 1933 构造（[`HadamardConjecture.lean`](../lean_project/FrontierMath/HadamardConjecture.lean)）

| 定理名称 | 数学内容 | 核心证明方法 |
| :--- | :--- | :--- |
| `hadamard_order_nec` | **Sylvester–Paley 必要性定理**： $n \in \{1, 2\}$ 或 $4 \mid n$ | 归一化第 0 行后，按第 1、2 行的符号模式 $( \pm 1, \pm 1 )$ 四分划列向量并解线性方程组 |
| `hadamard_kronecker` | **Kronecker 积闭包**： $H_m \otimes H_n$ 仍为 Hadamard 矩阵 | 构造 `sumFinInt` 并证明内积张量可乘律 `rowDot_kronecker` |
| `hadamard_pow_two` | 对任意 $k \ge 0$ ， $2^k$ 阶 Hadamard 矩阵均存在 | 由 $H_1, H_2$ 归纳应用 `hadamard_mul` |
| `hadamard_paley_type1` | **Paley I 型构造 ($p \equiv 3 \pmod 4$)**：`paleyMat p` 为 $p+1$ 阶 Hadamard 矩阵 | 由 $\chi(i-j)+\chi(j-i)=0$ （利用 $\chi(-1)=-1$ ）与 `jacobsthal_sum` 完成严格正交性验证 |
| `hadamard_order_12` / `20` / `24` | 非 2 的幂阶显式 Hadamard 矩阵存在性 | 分别取 $p=11$ 、 $p=19$ 及 $H_2 \otimes H_{12}$ |
| `confMat_ortho` | **对称会议矩阵正交性**： $C_{p+1}^2 = p I_{p+1}$ ($p \equiv 1 \pmod 4$) | 利用 $\chi(-1)=1$ 证得 $C^T = C$ ，结合 `sum_chi_zero` 与 `jacobsthal_sum` 完成正交性验证 |
| `hadamard_paley_type2` | **Paley II 型构造 ($p \equiv 1 \pmod 4$)**：`paleyMat2 p` 为 $2(p+1)$ 阶 Hadamard 矩阵 | 将会议矩阵中的 $0$ 替换为 $D = \begin{pmatrix} 1 & -1 \\ -1 & -1 \end{pmatrix}$ 、 $\pm 1$ 替换为 $\pm B$ ，验证 $D B + B D = 0$ 与 $H H^\top = 2(p+1)I$ |
| `hadamard_order_28` / `36` | 显式 $28$ 阶与 $36$ 阶 Hadamard 矩阵存在性 | 分别取 $p=13$ 与 $p=17$ 代入 `hadamard_paley_type2` |
| `hadamard_paley_all_odd_primes` | **完整 Paley 1933 奇素数定理**：对**一切**奇素数 $p$ 均存在 $2(p+1)$ 阶 Hadamard 矩阵 | 对 $p \bmod 4 \in \{1, 3\}$ 分情形统一由 Paley I + Kronecker 或 Paley II 给出 |

---

## 3. Lean 4 公理审计日志

`lake build` 实测全部 20 项定理仅依赖 Lean 4 标准公理：
```text
'FiniteFieldChar.mul_invMod_eq_one' depends on axioms: [propext, Quot.sound]
'FiniteFieldChar.prime_dvd_mul' depends on axioms: [propext, Quot.sound]
'FiniteFieldChar.card_quadRes_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiniteFieldChar.sum_chi_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiniteFieldChar.chi_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiniteFieldChar.chi_neg_one_of_mod4_eq3' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiniteFieldChar.jacobsthal_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiniteFieldChar.chi_neg_one_of_mod4_eq1' depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardConjecture.hadamard_order_nec' depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardConjecture.hadamard_kronecker' depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardConjecture.hadamard_pow_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardConjecture.hadamard_paley_type1' depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardConjecture.hadamard_order_12' depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardConjecture.hadamard_order_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardConjecture.hadamard_order_24' depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardConjecture.confMat_ortho' depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardConjecture.hadamard_paley_type2' depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardConjecture.hadamard_order_28' depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardConjecture.hadamard_order_36' depends on axioms: [propext, Classical.choice, Quot.sound]
'HadamardConjecture.hadamard_paley_all_odd_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
```
