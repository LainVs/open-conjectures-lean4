# 量子信息 Open Quantum Problem #13：互无偏基（Mutually Unbiased Bases, MUB）形式化研究报告

> **Lean 4 源码**：[`QuantumMUB.lean`](../lean_project/FrontierMath/QuantumMUB.lean)  
> **审计模块**：[`Audit.lean`](../lean_project/FrontierMath/Audit.lean)  
> **核心状态**：**OPEN（一般合数维度尚未证毕）**（2026 年底维度 $d=6$ 已获突破性解决 $N(6)=3$ ，但一般合数维度如 $d=10, 12, 14, 15, \dots$ 的最大 MUB 数量猜想依然是量子信息论的核心未解难题）

---

## 1. 物理与数学背景

在 $d$ 维复希尔伯特空间 $\mathbb{C}^d$ 中，设两组标准正交基 $U = \{|u_0\rangle, \dots, |u_{d-1}\rangle\}$ 与 $V = \{|v_0\rangle, \dots, |v_{d-1}\rangle\}$ 。若它们满足：
$$|\langle u_i | v_j \rangle|^2 = \frac{1}{d}, \qquad \forall\, 0 \le i, j < d,$$
则称 $U$ 与 $V$ 为一对**互无偏基（Mutually Unbiased Bases, MUB）**。

在量子力学与量子信息论中，MUB 具有基础性地位：
- 量子态层析（Quantum State Tomography）的最优测量基；
- BB84 及高维量子密钥分发（QKD）协议的核心安全基础；
- 与有限射影平面、复 Hadamard 矩阵及 Zauner SIC-POVM 猜想紧密相连。

已知上界为 $N(d) \le d + 1$ ，且当 $d = p^k$ 为素数幂时 $N(d) = d + 1$ 。但对于非素数幂的合数维度 $d$ （例如 $d = 10, 12, \dots$ ）， $N(d)$ 的精确值以及“是否存在完备 MUB 族”至今仍是 **Open Quantum Problem #13**。

---

## 2. 精确高斯整数 $\mathbb{Z}[i]$ 建模（零浮点误差）

为避免实数/复数浮点近似带来的逻辑漏洞，我们在纯 Lean 4.36.0 中自主构建了**精确高斯整数环 $\mathbb{Z}[i]$ （`GaussInt`）**，并用整数尺度 $s_1, s_2 > 0$ 对归一化正交基进行等价重述：
- 缩放正交基 `IsOrthoBasis d scale B`： $\langle B_i, B_i \rangle = \text{scale}$ 且 $\langle B_i, B_j \rangle = 0$ （ $i \ne j$ ）；
- 互无偏条件 `AreMUB d s1 s2 U V`：
  $$d \cdot |\langle U_i, V_j \rangle|^2 = s_1 \cdot s_2, \qquad \forall\, i, j \in \text{Fin } d.$$
该整数等价式与标准定义 $|\langle \tilde{U}_i | \tilde{V}_j \rangle|^2 = 1/d$ 完全等价，且全部代数运算均可由 Lean 4 内核精确验证。

---

## 3. 本仓库已形式化证明的 7 项核心定理（零 `sorry`）

| 定理名称 | 数学/物理内容 | 核心证明方法 |
| :--- | :--- | :--- |
| `GaussInt.normSq_mul` | 复数模长平方可乘性： $\lvert z \cdot w\rvert^2 = \lvert z\rvert^2 \cdot \lvert w\rvert^2$ | 精确整数环展开与交叉项恒等式 |
| `dot_tensorVec` | 张量积内积分解律： $\langle u_1 \otimes u_2, v_1 \otimes v_2 \rangle = \langle u_1, v_1 \rangle \cdot \langle u_2, v_2 \rangle$ | 对维度 $d_1$ 归纳并结合 `sumFin_add_split` 与整除模分解 |
| `mub_tensor_ortho` | 两个缩放正交基的张量积仍是维度 $d_1 d_2$ 的缩放正交基 | 商与余数分类讨论 + `dot_tensorVec` |
| `mub_tensor_product` | 两对 MUB 的张量积仍是维度 $d_1 d_2$ 的一对 MUB | `dot_tensorVec` + `GaussInt.normSq_mul` |
| `mub_family_tensor_product` | **张量积下界定理**： $N(d_1 d_2) \ge \min(N(d_1), N(d_2))$ | 将 $k$ 组两两 MUB 族逐对张量积 |
| `qubit_three_mubs` | 单量子比特 $\mathbb{C}^2$ 中 Pauli $Z, X, Y$ 本征基构成 3 组完备 MUB | 显式构造并在内核用 `decide +revert` 全验证 |
| `multi_qubit_three_mubs_exist` | **多量子比特下界定理**：对任意 $m \ge 1$ ， $m$-qubit 空间 $\mathbb{C}^{2^m}$ 至少存在 3 组两两 MUB（ $N(2^m) \ge 3$ ） | 基于 `qubit_three_mubs` 与 `mub_family_tensor_product` 对 $m$ 归纳构造 |

---

## 4. Lean 4 公理审计日志

`lake build` 实测所有 7 项定理仅依赖 Lean 4 标准公理（其中 `qubit_three_mubs` 甚至仅依赖 `[propext]`）：
```text
'QuantumMUB.GaussInt.normSq_mul' depends on axioms: [propext, Quot.sound]
'QuantumMUB.dot_tensorVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantumMUB.mub_tensor_ortho' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantumMUB.mub_tensor_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantumMUB.mub_family_tensor_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantumMUB.qubit_three_mubs' depends on axioms: [propext]
'QuantumMUB.multi_qubit_three_mubs_exist' depends on axioms: [propext, Classical.choice, Quot.sound]
```
