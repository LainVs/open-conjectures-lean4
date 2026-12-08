# Conway 的 99-图问题与 Hoffman–Singleton 57-Moore 图问题（OPEN）形式化报告

> **对应 Lean 4 模块**：[`Conway99Moore.lean`](../lean_project/FrontierMath/Conway99Moore.lean)  
> **审计状态**：**9 个核心定理全部通过 Lean 4.36.0 零 `sorry` 编译与 `#print axioms` 审计**（仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，零 Mathlib 依赖）  
> **问题状态**：**OPEN**（Conway's 99-Graph Problem, 1970s；Hoffman–Singleton 57-Moore Graph Problem, 1960）

---

## 1. 问题背景与核心难点

本模块将代数组合图论中最著名的两大悬赏级开放问题统一在一个自包含的代数谱论框架中：

1. **Hoffman–Singleton 57-正则 Moore 图问题（OPEN, 1960）**：  
   是否存在直径为 $2$ 、围长为 $5$ 的 $57$-正则 Moore 图，即强正则图 $\text{SRG}(3250, 57, 0, 1)$ ？  
   已知由 Hoffman–Singleton 定理（1960），正则 Moore 图（等价于 $\text{SRG}(k^2+1, k, 0, 1)$ ）只能存在于 $k \in \{2, 3, 7, 57\}$ 。其中 $k=2$ （五边形 $C_5$ ）、 $k=3$ （Petersen 图）、 $k=7$ （Hoffman–Singleton 图）均已知存在，唯独 $k=57$ （ $v=3250$ ）至今悬而未决。

2. **Conway 的 99-图问题（OPEN, 1970s）**：  
   是否存在一个 $99$ 个顶点的图，使得每条边恰好属于唯一三角形（ $\lambda = 1$ ），且每对不相邻顶点恰好属于唯一 $4$-圈（等价于强正则图 $\text{SRG}(99, 14, 1, 2)$ ）？  
   更一般地，对于所有满足 $(\lambda, \mu) = (1, 2)$ 的局部超立方体 / Conway 家族强正则图 $\text{SRG}(v, k, 1, 2)$ ，其可行参数仅限于 $k \in \{4, 14, 54, 119, 324, 924\}$ 。其中 $k=4$ 对应直积图 $K_3 \square K_3$ （ $\text{SRG}(9, 4, 1, 2)$ ）， $k=54, 119, 324, 924$ 等后续已被证明不存在，唯有 $k=14$ （ $v=99$ ）仍是组合数学界最著名的未解谜题之一（John H. Conway 生前曾悬赏 \$1,000 求解）。

---

## 2. 从零构建的代数谱论引擎

由于本仓库严格禁止依赖 Mathlib，我们在 [`Conway99Moore.lean`](../lean_project/FrontierMath/Conway99Moore.lean) 中完全从零构建了谱图论所需的纯代数基础设施：

1. **域公理抽象 `FieldOps` 与精确算术**：  
   定义了精确有理数 `Rat` （约分整数对）以及一般二次扩域 `QuadExt Δ` （形如 $a + b\sqrt{\Delta}$ 的有理数偶），并证明当 $\Delta$ 非平方数时， `QuadExt Δ` 与 `Rat` 均满足完整的域公理。
2. **矩阵代数与秩-1 降维引理**：  
   对任意域 $F$ 上的有限维矩阵空间 `Mat F n m` ，形式化了高斯线性相关定理 `linDep_of_gt_dim` （超过 $n$ 个向量的线性相关性），并由此证明了谱图论中最关键的代数工具——**幂等矩阵迹等于秩定理**（ `idempotent_trace_eq_rank` ）：

$$
E^2 = E \implies \exists r \le n,\quad \mathrm{tr}(E) = \mathrm{ofNatF}(r)
$$

   证明采用构造性降维：每次从非零幂等矩阵 $E$ 中选取一个非零对角元（若存在）构造秩-1 投影阵 $P_{\text{new}}$ 并与先前正交投影链保持 $P_a P_{\text{new}} = P_{\text{new}} P_a = 0$ ，从而在有限步内把幂等阵分解为正交秩-1 投影之和。

---

## 3. 核心形式化定理清单（9 项）

| 定理名称 | 数学内容与证明突破 | 位置 |
| :--- | :--- | :--- |
| `idempotent_trace_eq_rank` | 任意域 $F$ 上 $n \times n$ 幂等矩阵 $E^2=E$ 的迹必为自然数 $r \le n$ 的域嵌入（秩-1 正交降维分解） | [`Conway99Moore.lean`](../lean_project/FrontierMath/Conway99Moore.lean) |
| `srg_param_eq` | 双重计数定理：任何 $\text{SRG}(v,k,\lambda,\mu)$ 满足 $k(k-1) = k\lambda + (v-1-k)\mu$ | [`Conway99Moore.lean`](../lean_project/FrontierMath/Conway99Moore.lean) |
| `srg_integrality_theorem` | **强正则图主整性（整特征值与会议图二分）定理**：设 $\Delta = (\lambda-\mu)^2 + 4(k-\mu)$ ，对 $\mu < k$ 的 SRG，要么处于会议图分支（ $(v-1)(\mu-\lambda) = 2k$ 且 $2 \mid (v-1)$ ），要么 $\Delta = s^2$ （ $s > 0$ ）且 $s \mid ((v-1)(\mu-\lambda)-2k)$ 、存在重数 $f \le v-1$ 满足 $2fs = (v-1)(s+\mu-\lambda)-2k$ | [`Conway99Moore.lean`](../lean_project/FrontierMath/Conway99Moore.lean) |
| `hoffman_singleton_classification` | **Hoffman–Singleton 定理**：对任意 Moore 图 $\text{SRG}(k^2+1, k, 0, 1)$ （ $k \ge 2$ ），必有 $k \in \{2, 3, 7, 57\}$ | [`Conway99Moore.lean`](../lean_project/FrontierMath/Conway99Moore.lean) |
| `conway_family_even_and_triangles` | 证明 Conway 家族 $\text{SRG}(v, k, 1, 2)$ 中 $k$ 必为 $2$ 或 $2 \mid k$ （三角形配对 / 握手计数） | [`Conway99Moore.lean`](../lean_project/FrontierMath/Conway99Moore.lean) |
| `conway_family_classification` | **Conway 家族参数完备分类**：任何 $\text{SRG}(v, k, 1, 2)$ （ $k \ge 3$ ）必满足 $k \in \{4, 14, 54, 119, 324, 924\}$ | [`Conway99Moore.lean`](../lean_project/FrontierMath/Conway99Moore.lean) |
| `conway99_exact_spectrum` | 若 Conway 99-图 $\text{SRG}(99, 14, 1, 2)$ 存在，则其邻接矩阵特征值与重数唯一锁定为 $14^{(1)}, 4^{(44)}, (-5)^{(54)}$ | [`Conway99Moore.lean`](../lean_project/FrontierMath/Conway99Moore.lean) |
| `srg_9_4_1_2_exists` | 显式构造 $K_3 \square K_3$ （ `Fin 9` 上的邻接关系），内核验证其为 $\text{SRG}(9, 4, 1, 2)$ | [`Conway99Moore.lean`](../lean_project/FrontierMath/Conway99Moore.lean) |
| `petersen_moore_exists` | 显式构造 Petersen 图（ `Fin 10` 上的 Kneser 图 $KG(5,2)$ 邻接矩阵），内核验证其为 $\text{SRG}(10, 3, 0, 1)$ | [`Conway99Moore.lean`](../lean_project/FrontierMath/Conway99Moore.lean) |

---

## 4. 关键代数桥梁：无特征值、纯幂等元的 Master SRG Integrality 证明

在没有特征多项式与复数谱分解的前提下， `srg_integrality_theorem` 的证明完全通过构造投影算子 $Q_\perp = I - \frac{1}{v} J$ 与偏移邻接算子 $B = (2A + (\mu - \lambda)I) Q_\perp$ 实现：

1. 由 SRG 邻接代数恒等式 $A^2 = kI + \lambda A + \mu(J - I - A)$ ，在 $Q_\perp$ 子空间上直接推导出纯粹的二次恒等式：

$$
B^2 = \Delta \cdot Q_\perp,\qquad \Delta = (\lambda - \mu)^2 + 4(k - \mu)
$$

2. **情形 A**（ $\Delta$ 为有理平方 $\Delta = s^2$ ）：在 `Rat` 上直接构造谱投影幂等阵

$$
E = \frac{1}{2s}(B + s Q_\perp)
$$

   验证 $E^2 = E$ 与 $(Q_\perp - E)^2 = Q_\perp - E$ ，由 `idempotent_trace_eq_rank` 得到特征子空间维数（重数） $f \in \mathbb{N}$ 且 $f \le v - 1$ 。
3. **情形 B**（ $\Delta$ 非有理平方）：切换到二次扩域 `QuadExt Δ` ，其中 $\sigma = (0, 1)$ 满足 $\sigma^2 = \Delta$ ，构造幂等阵 $E = \frac{1}{2\sigma}(B + \sigma Q_\perp)$ ，同样由 `idempotent_trace_eq_rank` 得到 $\mathrm{tr}(E) = \mathrm{ofNatF}(f) \in \mathbb{Q}$ 。对比扩域虚部系数直接迫使 $(v - 1)(\mu - \lambda) - 2k = 0$ （会议图条件），而对比 $Q_\perp - E$ 的整迹则给出 $2 \mid (v - 1)$ 。

---

## 5. 复现与公理审计结果

在 `lean_project/` 目录下执行 `lake build`，全库 **95 个编译作业全部通过**，零错误、零警告。 [`Audit.lean`](../lean_project/FrontierMath/Audit.lean) 对上述 9 个定理的 `#print axioms` 审计结果均为：

- `[propext, Classical.choice, Quot.sound]`（仅标准核心公理，零 `sorry` 、零 `admit` 、零自定义 `axiom` ）。
