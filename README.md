# Open Conjectures in Lean 4: Self-Contained Formal Proofs, Structural Reductions & Sharpness Results

[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](https://lean-lang.org/)
[![Zero Sorry](https://img.shields.io/badge/sorry-0-brightgreen.svg)](#verification--axiom-audit)
[![Standard Axioms Only](https://img.shields.io/badge/Axioms-Standard%20Only-success.svg)](#verification--axiom-audit)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-lightgrey.svg)](https://www.apache.org/licenses/LICENSE-2.0)

> **Self-contained, zero-`sorry` Lean 4 formalizations and human-readable proofs for active open conjectures and foundational theorems across 24 domains: Graph Theory, Number Theory, Combinatorial Game Theory, Extremal Set Theory (Linear Algebra Method), Quantum Information Theory, Diophantine Equations, Automata Theory, Algebraic Combinatorics, Ramsey Theory, Additive Combinatorics (Zero-Sum Theory), Polynomial Method over Finite Fields, Giuga's Conjecture, Ryser's Conjecture on Latin Squares, Lehmer's Totient Problem, Odd Perfect Numbers Conjecture, The Lonely Runner Conjecture, Erdős–Moser Conjecture, Brocard's Problem, Graceful Tree Conjecture, Singmaster's Conjecture, Grimm's Conjecture, Conway's 99-Graph & Hoffman–Singleton 57-Moore Graph Problems, and Prime Power Conjecture for Finite Projective Planes (Bruck–Ryser Theorem).**  
> 本仓库针对多领域至今仍未解决（OPEN）的数学、理论物理与理论计算机科学前沿猜想，提供**零 `sorry`、纯 Lean 4.36.0 核心库自包含形式化证明**（无需拉取庞大 Mathlib 编译缓存）、Python 计算探索脚本及完整的人类可读自然语言解析报告。

---

## 跨领域形式化成果总览 (Summary of Formalized Results)

| 课题 / 编号 | 领域 (Domain) | 查新状态 | 核心突破与形式化定理 | Lean 4 源码 | 自然语言报告 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **WOWII Conjecture 40**<br>*(DeLaViña / Graffiti.pc)* | 图论 / 极值组合 | **OPEN** | 证明 $2f(G) \ge b(G)+2$ （奇数 $b(G)$ 为 $+3$ ）；完备解决所有可迹图（ $p(G)=1$ ）与 $(p=2, b\text{ odd})$ ；归约潜在反例；在 $C_4$ 上证明精确紧性 | [`WowConjecture40.lean`](lean_project/FrontierMath/WowConjecture40.lean) | [`WOWII_CONJECTURE_40_REPORT.md`](docs/WOWII_CONJECTURE_40_REPORT.md) |
| **WOWII Conjecture 84**<br>*(DeLaViña / Graffiti.pc)* | 图论 / 极值组合 | **OPEN** | 证明 $\text{tree}(G) \ge \text{diam}(G)+1$ ；完备解决 $\delta(G)\ge 2$ 、 $\text{diam}+1 \ge 2\text{rad}$ 及 $\text{rad}(G) \le 2$ ；归约反例至 $\delta=1 \land \text{rad}\ge 3$ ；在 $C_4+\text{pendant}$ 证明紧性 | [`WowConjecture84Proofs.lean`](lean_project/FrontierMath/WowConjecture84Proofs.lean)<br>[`WowConjecture84Sharpness.lean`](lean_project/FrontierMath/WowConjecture84Sharpness.lean) | [`WOWII_CONJECTURE_84_REPORT.md`](docs/WOWII_CONJECTURE_84_REPORT.md) |
| **OEIS A001146**<br>*(Hasler's Conjecture, 2015)* | 初等数论 / 整除 | **OPEN** | 完全构造性证明 $(2^m-1)\mid(2^n-1) \iff m\mid n$ 、正向全解 $k=2^{2^n}$ 、 $2\mid k$ 、 $k\ge 16$ 、模二分律 $4\mid k \lor 10\mid k$ ，并彻底解决所有 2 的幂 $k=2^a$ | [`HaslerA001146.lean`](lean_project/FrontierMath/HaslerA001146.lean) | [`HASLER_A001146_REPORT.md`](docs/HASLER_A001146_REPORT.md) |
| **Catch-Up Game Conjecture**<br>*(Isaksen et al., 2015)* | 组合博弈论 | **OPEN** | 证明分差平移不变性（DP 状态归约理论基础）、奇数总和无平局定理（全部 $N \equiv 1,2 \pmod 4$ 必非平局），以及 $N=3,4$ 内核直接验证平局 | [`CatchUpGame.lean`](lean_project/FrontierMath/CatchUpGame.lean) | [`CATCHUP_CONJECTURE_REPORT.md`](docs/CATCHUP_CONJECTURE_REPORT.md) |
| **Frankl's Union-Closed Sets Conjecture**<br>*(Frankl, 1979)* | 极值集合论 / 信息论 | **OPEN** | 证明单元素集定理、二元集四分划单射定理、反例最小基数下界 $\lvert P\rvert\ge 3$ ，以及 $\mathcal{P}(\text{Fin } 2)$ 上的精确紧性取等 | [`FranklUnionClosed.lean`](lean_project/FrontierMath/FranklUnionClosed.lean) | [`FRANKL_UNION_CLOSED_REPORT.md`](docs/FRANKL_UNION_CLOSED_REPORT.md) |
| **Open Quantum Problem #13: MUBs**<br>*(Mutually Unbiased Bases)* | 量子信息 / 理论物理 | **OPEN** *(复合维度)* | 基于精确高斯整数 $\mathbb{Z}[i]$ 证明张量积内积分解律、 $N(d_1 d_2)\ge \min(N(d_1),N(d_2))$ 、 $\mathbb{C}^2$ 三 Pauli MUB 及任意 $m$-qubit 空间 $N(2^m)\ge 3$ 下界 | [`QuantumMUB.lean`](lean_project/FrontierMath/QuantumMUB.lean) | [`QUANTUM_MUB_REPORT.md`](docs/QUANTUM_MUB_REPORT.md) |
| **Erdős–Straus Conjecture**<br>*(1948)* | 加性数论 / 丢番图方程 | **OPEN** | 证明乘法封闭性、全部 $n \not\equiv 1 \pmod{24}$ 完全成立、最小反例必为素数且 $\equiv 1 \pmod{24}$ ，以及 $2\le n\le 100$ 全量验证 | [`ErdosStraus.lean`](lean_project/FrontierMath/ErdosStraus.lean) | [`ERDOS_STRAUS_REPORT.md`](docs/ERDOS_STRAUS_REPORT.md) |
| **Černý's Conjecture**<br>*(1964)* | 理论计算机科学 / 自动机理论 | **OPEN** | 证明成对归并同步等价性、 $n=1,2$ 完全解决、全维极值自动机 $C_n$ 的 $(n-1)^2$ 同步定理，以及 $C_3$ 无更短复位词的内核紧性证明 | [`CernyConjecture.lean`](lean_project/FrontierMath/CernyConjecture.lean) | [`CERNY_CONJECTURE_REPORT.md`](docs/CERNY_CONJECTURE_REPORT.md) |
| **Hadamard Matrix Conjecture**<br>*(Hadamard, 1893)* | 代数组合 / 有限域特征和 | **OPEN** (一般 $4k$ 阶) | 从零构建 $\mathbb{F}_p$ 二次特征理论、Jacobsthal 和与 Wilson 定理，证明 Sylvester–Paley 必要性（ $4\mid n$ ）、Kronecker 积闭包、全素数 **Paley I 型 ($p\equiv 3\pmod 4$)** 与 **Paley II 型 ($p\equiv 1\pmod 4$)** 完整 1933 理论，覆盖一切奇素数 $2(p+1)$ 阶及 $12,20,24,28,36$ 阶显式存在性 | [`FiniteFieldChar.lean`](lean_project/FrontierMath/FiniteFieldChar.lean)<br>[`HadamardConjecture.lean`](lean_project/FrontierMath/HadamardConjecture.lean) | [`HADAMARD_PALEY_REPORT.md`](docs/HADAMARD_PALEY_REPORT.md) |
| **Ramsey Theory & Paley SRGs**<br>(Exact $R(3,3)=6,\quad R(4,4)=18$ ) | Ramsey 理论 / 强正则图 | **跨领域迁移**<br>(通向 $R(5,5)$ ) | 证明二次互反律第一补充（ $p\equiv 1\pmod 4 \implies \chi(-1)=1$ ）、Paley 强正则图参数 $(p,\frac{p-1}{2},\frac{p-5}{4},\frac{p-1}{4})$ 、握手奇偶收紧定理与精确 Ramsey 定理 $R(3,3)=6,\quad R(4,4)=18$ | [`RamseyPaley.lean`](lean_project/FrontierMath/RamseyPaley.lean) | [`RAMSEY_PALEY_REPORT.md`](docs/RAMSEY_PALEY_REPORT.md) |
| **Cauchy–Davenport & Erdős–Ginzburg–Ziv (EGZ)**<br>*(1961)* | 加性组合 / 零和理论 | **定理全证明 + 紧性** | 通过 Dyson $e$-变换与循环游走引理证明 **Cauchy–Davenport 定理**、**素数 EGZ**、**乘法归约**、**全正整数 EGZ 定理**（ $2n-1$ 个整数必有 $n$ 个之和被 $n$ 整除）及 $2n-2$ 精确紧性 | [`ZeroSumEGZ.lean`](lean_project/FrontierMath/ZeroSumEGZ.lean) | [`ZERO_SUM_EGZ_REPORT.md`](docs/ZERO_SUM_EGZ_REPORT.md) |
| **Oddtown, Eventown & Non-Uniform Fisher**<br>*(Berlekamp 1969 / Majumdar 1953)* | 极值集合论 / 线性代数方法 | **定理全证明 + 紧性** | 从零构建 $\mathbb{F}_2$ 与 $\mathbb{Z}$ 高斯消元引擎及 RREF 对偶基延拓，证明 $\mathbb{F}_2$ 自正交子空间 $\le \lfloor n/2\rfloor$ 、**Oddtown**（ $\le n$ ）、**Eventown**（ $\le 2^{\lfloor n/2\rfloor}$ ）及双方显式紧性构造，并基于 Gram 矩阵二次型正定性证明**非均匀 Fisher 不等式**（ $\lambda \ge 1$ ） | [`ExtremalSetTheory.lean`](lean_project/FrontierMath/ExtremalSetTheory.lean) | [`EXTREMAL_SET_THEORY_REPORT.md`](docs/EXTREMAL_SET_THEORY_REPORT.md) |
| **Chevalley–Warning & Olson's Theorem**<br>(Chevalley 1935 / Olson 1969) | 有限域多项式方法 / 零和理论 | **定理全证明 + 紧性** | 从零证明 **Fermat 小定理**、单变量根数界、**Chevalley–Warning 多项式系统定理**、**三元二次型非平凡零点定理**与 **Olson 零和定理**（ $d(p-1)+1$ 向量必有非空零和子集），并给出二次型与 Olson 双方显式紧性构造 | [`ChevalleyWarning.lean`](lean_project/FrontierMath/ChevalleyWarning.lean) | [`CHEVALLEY_WARNING_REPORT.md`](docs/CHEVALLEY_WARNING_REPORT.md) |
| **Giuga's Conjecture**<br>(Giuga, 1950) | 初等数论 / 素性判别 | **OPEN** | 跨领域迁移 `ChevalleyWarning.sum_pow_mod_p` 证明任意反例必为奇无平方因子 Carmichael–Giuga 数（充要等价定理）、倒数和障碍 $\sum_{p\mid n} 1/p > 1$ 、至少 $9$ 个素因子定理与显式下界 $n \ge 3234846615$ | [`GiugaConjecture.lean`](lean_project/FrontierMath/GiugaConjecture.lean) | [`GIUGA_CONJECTURE_REPORT.md`](docs/GIUGA_CONJECTURE_REPORT.md) |
| **Ryser's Conjecture (Latin Squares)**<br>(Ryser, 1967) | 组合设计 / 拉丁方横截线 | **OPEN** | 证明循环拉丁方奇阶横截线与偶阶 Euler 奇偶障碍、Brualdi–Stein $(2m-1)$ 显式构造、同位不变性与直积闭包、 $1,3$ 阶全解、跨领域迁移 `even_length_of_involution` 证明全部奇阶 Abelian 群定理及通用贪心界 $\lfloor(n+1)/2\rfloor$ | [`RyserLatinSquares.lean`](lean_project/FrontierMath/RyserLatinSquares.lean) | [`RYSER_LATIN_SQUARES_REPORT.md`](docs/RYSER_LATIN_SQUARES_REPORT.md) |
| **Lehmer's Totient Problem**<br>(Lehmer, 1932) | 初等数论 / 欧拉函数与 Carmichael 数 | **OPEN** | 从零证明 `extGcd` CRT 双射与 $\varphi(ab)=\varphi(a)\varphi(b)$ 、任意反例必为奇无平方因子 Carmichael 数、互素同余障碍 $q \not\equiv 1 \pmod p$ 、无条件 $\omega(n) \ge 4$ 下界及 $3 \nmid n$ 时 $\omega(n) \ge 7$ 下界 | [`LehmerTotient.lean`](lean_project/FrontierMath/LehmerTotient.lean) | [`LEHMER_TOTIENT_REPORT.md`](docs/LEHMER_TOTIENT_REPORT.md) |
| **Odd Perfect Numbers Conjecture**<br>(Antiquity) | 初等数论 / 约数和与乘性结构 | **OPEN** | 从零证明 $\sigma$ 乘性与 Euclid 偶完全数定理、Euler 结构定理（ $n=p^\alpha m^2,\; p\equiv\alpha\equiv 1\pmod 4$ ）、 $n\equiv 1\pmod 4$ 、丰度障碍 $105 \nmid n$ 、无条件 $\omega(n)\ge 4$ 下界（含排除 $3^a 5^b 11^c$ 与 $3^a 5^b 13^c$ ）及 $3\nmid n$ 时 $\omega(n)\ge 7$ | [`OddPerfect.lean`](lean_project/FrontierMath/OddPerfect.lean) | [`ODD_PERFECT_REPORT.md`](docs/ODD_PERFECT_REPORT.md) |
| **The Lonely Runner Conjecture**<br>(Wills, 1967 / Cusick, 1973) | 丢番图逼近 / 组合数论 | **OPEN** | 算术化有理时刻模型与伸缩不变性，证明 $k=1,2$ 完整定理、 $(k+1)\nmid v$ 充分性、一般 $k\ge 2$ 稀疏/间隙（Lacunary $2kv_i \le (k-1)v_{i+1}$ 与 $3v_i \le v_{i+1}$ ）全定理、素数筛与鸽巢法证明任意速度列万有下界 $\frac{1}{2k}$ 及 $\frac{1}{k+1}$ 不可改进紧性 | [`LonelyRunner.lean`](lean_project/FrontierMath/LonelyRunner.lean) | [`LONELY_RUNNER_REPORT.md`](docs/LONELY_RUNNER_REPORT.md) |
| **Erdős–Moser Conjecture**<br>(Erdős–Moser, 1953) | 丢番图方程 / 幂和与同余障碍 | **OPEN** | 证明 $k=1$ 唯一性 $(3,1)$、 $k=2,3$ 与全奇数指数 $k$ 排除、Moser 下界 $k+2 \le m$ 与多项式上界、模 $16$ / 模 $9$ 障碍，并跨领域迁移 `ChevalleyWarning.sum_pow_mod_p` 证明 $p\mid m\pm 1 \implies (p-1)\mid k$ 与平方整除强障碍 | [`ErdosMoser.lean`](lean_project/FrontierMath/ErdosMoser.lean) | [`ERDOS_MOSER_REPORT.md`](docs/ERDOS_MOSER_REPORT.md) |
| **Brocard's Problem**<br>(Brocard 1876 / Ramanujan 1913) | 丢番图方程 / 阶乘与二次剩余 | **OPEN** | 证明 $n\le 11$ 仅 Brown 数对 $(4,5),(5,11),(7,71)$ 、奇素数幂与 $2$-adic 分裂、迁移 Wilson 定理证明 $(n+1)^2\mid (n!+1)$ ，并从零证明**二次互反律第二补充定理**推出 $n+2, n+3 \equiv 3,5\pmod 8$ 无穷素数邻域障碍族 | [`BrocardProblem.lean`](lean_project/FrontierMath/BrocardProblem.lean) | [`BROCARD_PROBLEM_REPORT.md`](docs/BROCARD_PROBLEM_REPORT.md) |
| **Graceful Tree Conjecture**<br>(Ringel–Kotzig 1964 / Rosa 1967) | 图论 / 组合标号与树分解 | **OPEN** | 证明互补对称性、**Rosa Euler 图奇偶障碍**（ $\lvert E\rvert\equiv 0,3\pmod 4$ ）与 $C_{4k+1}, C_{4k+2}$ 不可优美、路图 $P_n$ / 星图 $K_{1,k}$ / **Rosa 毛毛虫树定理**归纳构造，以及 **Golomb 定理**（ $K_n$ 优美当且仅当 $1\le n\le 4$ ） | [`GracefulTrees.lean`](lean_project/FrontierMath/GracefulTrees.lean) | [`GRACEFUL_TREES_REPORT.md`](docs/GRACEFUL_TREES_REPORT.md) |
| **Singmaster's Conjecture**<br>(Singmaster, 1971) | 组合数论 / 杨辉三角重数 | **OPEN** | 证明 Pascal 对称与严格单调性、显式验证 $N(3003)\ge 8$ 、**Singmaster 对数上界**（ $t<2^B \implies N(t)\le 2(B-1)$ ），以及基于 Cassini 恒等式的 **Lind–Singmaster 恒等式**与无穷 $6$ 重构造定理 | [`SingmasterConjecture.lean`](lean_project/FrontierMath/SingmasterConjecture.lean) | [`SINGMASTER_CONJECTURE_REPORT.md`](docs/SINGMASTER_CONJECTURE_REPORT.md) |
| **Grimm's Conjecture**<br>(Grimm, 1969) | 解析与组合数论 | **OPEN** *(一般 $k$ )* | 从零证明 $k = 1, 2, 3, 4$ 全范围 Grimm 猜想成立，消去 $2^u + 2 = 2^v$ 与 $2^{a-1} \pm 1 = 3^b$ Catalan 型障碍，并证明共享素因子上界 $p < k$ 与 Hall 婚姻必要条件 | [`GrimmConjecture.lean`](lean_project/FrontierMath/GrimmConjecture.lean) | [`GRIMM_CONJECTURE_REPORT.md`](docs/GRIMM_CONJECTURE_REPORT.md) |
| **Conway's 99-Graph & 57-Moore Graph**<br>*(Conway 1970s / Hoffman–Singleton 1960)* | 代数图论 / 强正则图谱论 | **OPEN** | 从零构建有理与二次扩域矩阵代数及幂等矩阵秩-迹定理，证明 **SRG 主整性/会议图二分定理**、**Hoffman–Singleton 定理**（ $k\in\{2,3,7,57\}$ ）、**Conway 家族完备分类**（ $k\in\{4,14,54,119,324,924\}$ ）、 $\text{SRG}(99,14,1,2)$ 精确谱，以及 $K_3\square K_3$ 与 Petersen 图显式存在性 | [`Conway99Moore.lean`](lean_project/FrontierMath/Conway99Moore.lean) | [`CONWAY99_MOORE_REPORT.md`](docs/CONWAY99_MOORE_REPORT.md) |
| **Prime Power Conjecture & Bruck–Ryser**<br>*(Bruck–Ryser, 1949)* | 有限几何 / 组合设计与数论 | **OPEN** (一般 $n$ ) | 从零证明 **Lagrange 四平方和定理**、**Aubry–Davenport–Cassels 下降**、 $p\equiv 3\pmod 4$ 奇幂障碍、关联二次型恒等式、四元数分块正交消元与 **Bruck–Ryser 1949 定理**，导出无穷排除族与 $n=6,14,21,22$ 不可存在性，并显式构造 $PG(2,2)$ 与 $PG(2,3)$ | [`BruckRyser.lean`](lean_project/FrontierMath/BruckRyser.lean) | [`BRUCK_RYSER_REPORT.md`](docs/BRUCK_RYSER_REPORT.md) |

---

## 仓库目录结构 (Repository Structure)

```text
.
├── docs/                                   # 人类可读自然语言证明、蓝图与审计报告
│   ├── WOWII_CONJECTURE_40_REPORT.md
│   ├── WOWII_CONJECTURE_84_REPORT.md
│   ├── HASLER_A001146_REPORT.md
│   ├── CATCHUP_CONJECTURE_REPORT.md
│   ├── FRANKL_UNION_CLOSED_REPORT.md
│   ├── QUANTUM_MUB_REPORT.md
│   ├── ERDOS_STRAUS_REPORT.md
│   ├── CERNY_CONJECTURE_REPORT.md
│   ├── HADAMARD_PALEY_REPORT.md
│   ├── RAMSEY_PALEY_REPORT.md
│   ├── ZERO_SUM_EGZ_REPORT.md
│   ├── EXTREMAL_SET_THEORY_REPORT.md
│   ├── CHEVALLEY_WARNING_REPORT.md
│   ├── GIUGA_CONJECTURE_REPORT.md
│   ├── RYSER_LATIN_SQUARES_REPORT.md
│   ├── LEHMER_TOTIENT_REPORT.md
│   ├── ODD_PERFECT_REPORT.md
│   ├── LONELY_RUNNER_REPORT.md
│   ├── ERDOS_MOSER_REPORT.md
│   ├── BROCARD_PROBLEM_REPORT.md
│   ├── GRACEFUL_TREES_REPORT.md
│   ├── SINGMASTER_CONJECTURE_REPORT.md
│   ├── GRIMM_CONJECTURE_REPORT.md
│   ├── CONWAY99_MOORE_REPORT.md
│   └── BRUCK_RYSER_REPORT.md
├── lean_project/                           # 纯 Lean 4.36.0 自包含形式化工程
│   ├── FrontierMath/
│   │   ├── WowConjecture84.lean            # 有限简单图、最短路距离、半径、直径、诱导树
│   │   ├── WowConjecture84Proofs.lean      # 最短路诱导树、δ≥2/rad≤2 解决与反例归约
│   │   ├── WowConjecture84Sharpness.lean   # C4+pendant 紧性取等证明
│   │   ├── WowConjecture40.lean            # 诱导森林、二分图、路径覆盖数与 C4 紧性
│   │   ├── HaslerA001146.lean              # OEIS A001146 构造性数论证明族
│   │   ├── CatchUpGame.lean                # Catch-Up 博弈平移不变性、奇偶不变量与内核验证
│   │   ├── FranklUnionClosed.lean          # Frankl 并闭集猜想单射归约与 |P|≥3 反例下界
│   │   ├── QuantumMUB.lean                 # 精确 Z[i] 张量积 MUB 理论与多量子比特下界
│   │   ├── ErdosStraus.lean                # Erdős–Straus 模 24 归约与最小反例素数判据
│   │   ├── CernyConjecture.lean            # Černý 同步自动机猜想基础情形与 C_n 全维同步
│   │   ├── FiniteFieldChar.lean            # F_p 逆元、Wilson 定理、特征可乘性与 Jacobsthal 和
│   │   ├── HadamardConjecture.lean         # Hadamard 必要性、Kronecker 积与完整 Paley I / II 型构造
│   │   ├── RamseyPaley.lean                # Paley 强正则图、Erdős–Szekeres 与 R(4,4)=18
│   │   ├── ZeroSumEGZ.lean                 # Cauchy–Davenport、完整 EGZ 定理 (1961) 与 2n-2 紧性
│   │   ├── ExtremalSetTheory.lean          # F2/Z 消元、Oddtown/Eventown 紧性与非均匀 Fisher 不等式
│   │   ├── ChevalleyWarning.lean           # 有限域多项式方法：Chevalley–Warning、三元二次型与 Olson 定理
│   │   ├── GiugaConjecture.lean            # Giuga 猜想 (OPEN, 1950)：结构等价、9 素因子与 3.2B 下界
│   │   ├── RyserLatinSquares.lean          # Ryser 猜想 (OPEN, 1967)：Euler 障碍、3 阶、奇 Abelian 群与贪心界
│   │   ├── LehmerTotient.lean              # Lehmer 总计函数猜想 (OPEN, 1932)：CRT 乘性、Carmichael、ω≥4 与 ω≥7
│   │   ├── OddPerfect.lean                 # 奇完全数猜想 (OPEN, Antiquity)：Euler 结构、105∤n、ω≥4 与 ω≥7
│   │   ├── LonelyRunner.lean               # 孤独跑者猜想 (OPEN, 1967)：k≤2、稀疏序列全定理、万有 1/(2k) 界与紧性
│   │   ├── ErdosMoser.lean                 # Erdős–Moser 猜想 (OPEN, 1953)：奇指数排除、尺度界、模 16/9 与素因子障碍
│   │   ├── BrocardProblem.lean             # Brocard 问题 (OPEN, 1876)：n≤11 分类、p-adic 分裂、Wilson 桥与二次互反障碍族
│   │   ├── GracefulTrees.lean              # 优美树猜想 (OPEN, 1967)：Rosa 奇偶障碍、毛毛虫树定理与 Golomb K_n 刻画
│   │   ├── SingmasterConjecture.lean       # Singmaster 猜想 (OPEN, 1971)：N(3003)≥8、对数上界与 Lind 无穷 6 重家族
│   │   ├── GrimmConjecture.lean            # Grimm 猜想 (OPEN, 1969)：k≤4 完备证明、Catalan 障碍消去与 Hall 必要条件
│   │   ├── Conway99Moore.lean              # Conway 99-图 & 57-Moore 图 (OPEN)：幂等矩阵秩-迹、SRG 主整性、Hoffman-Singleton 与 Conway 家族分类
│   │   ├── BruckRyser.lean                 # 有限射影平面素数幂猜想 (OPEN) & Bruck–Ryser 定理 (1949)：Lagrange 四平方和、ADC 下降与四元数消元
│   │   └── Audit.lean                      # 214 项核心定理 #print axioms 公理审计
│   └── lakefile.toml
├── research_targets/                       # 开放猜想调研与 Python 计算实验日志
│   ├── RESEARCH_SURVEY.md                  # 从 1,918 个 formal-conjectures 开放题中筛选的调研报告
│   ├── targets.json
│   └── EXPERIMENT_LOG.md
└── scripts/                                # Python 扫描、反例搜索与 DP 求解脚本
```

---

## 本地一键复现与验证 (Verification & Axiom Audit)

本项目不依赖重型外部库，只需本地安装 Lean 4（ `leanprover/lean4:v4.36.0` ），即可在数秒内从零编译并完成全部 214 项核心定理的公理审计：

```bash
cd lean_project
lake build
```

实测输出：`Build completed successfully (98 jobs).`，零错误、零警告，且 [`Audit.lean`](lean_project/FrontierMath/Audit.lean) 验证：
- 全项目零 `sorry`、零 `admit`、零自定义 `axiom`；
- `HaslerA001146`、`ErdosStraus`（除反证法反例定理外）、`CernyConjecture`（除 `cerny_n3_no_shorter_reset` 外）、`FiniteFieldChar.mul_invMod_eq_one` / `prime_dvd_mul`、`RamseyPaley.handshaking_even`、`ExtremalSetTheory.linIndepF2_card_le` / `oddtown_bound` / `eventown_sharp` 及 `QuantumMUB.GaussInt.normSq_mul` 均为完全构造性证明，仅依赖 `[propext]` 或 `[propext, Quot.sound]`；
- 其余定理均仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`。

---

## 检索关键词 (Keywords & Related Benchmarks)
`Lean 4` · `Formal Mathematics` · `Open Conjectures` · `google-deepmind/formal-conjectures` · `Written on the Wall II` · `WOWII Conjecture 40` · `WOWII Conjecture 84` · `OEIS A001146` · `Hasler Conjecture` · `Catch-Up Game Conjecture` · `Frankl Union-Closed Sets Conjecture` · `Open Quantum Problems` · `Mutually Unbiased Bases` · `Quantum Information` · `Erdos-Straus Conjecture` · `Cerny Conjecture` · `Hadamard Conjecture` · `Paley Construction` · `Jacobsthal Sum` · `Wilson Theorem` · `Ramsey Theory` · `Strongly Regular Graphs` · `Additive Combinatorics` · `Cauchy-Davenport` · `Erdos-Ginzburg-Ziv` · `Zero-Sum Theory` · `Extremal Set Theory` · `Oddtown` · `Eventown` · `Fishers Inequality` · `Polynomial Method` · `Chevalley-Warning Theorem` · `Olson Theorem` · `Giuga Conjecture` · `Carmichael Numbers` · `Ryser Conjecture` · `Latin Squares` · `Brualdi-Stein Conjecture` · `Lehmer Totient Problem` · `Euler Totient` · `Odd Perfect Numbers` · `Sylvester Theorem` · `Lonely Runner Conjecture` · `Diophantine Approximation` · `Erdos-Moser Conjecture` · `Power Sums` · `Brocard Problem` · `Quadratic Reciprocity` · `Graceful Tree Conjecture` · `Caterpillar Trees` · `Singmaster Conjecture` · `Pascals Triangle` · `Grimm Conjecture` · `Composite Intervals` · `Conways 99-Graph Problem` · `Hoffman-Singleton Theorem` · `Moore Graphs` · `Algebraic Combinatorics` · `Projective Planes` · `Prime Power Conjecture` · `Bruck-Ryser Theorem` · `Lagrange Four-Square Theorem` · `Zero Sorry`

---

## AI 协作与透明声明（遵循《莱顿宣言》）
本项目遵循 2026 年《莱顿宣言》（*Leiden Declaration on AI and Mathematics*）的学术透明原则：查新检索、Python 实验脚本、Lean 4 形式化证明及自然语言报告均在 AI 协同下完成；所有数学结论的逻辑严密性均由 **Lean 4.36.0 内核**机械验证，并附完整自然语言解析供人类学者审阅与推进。
