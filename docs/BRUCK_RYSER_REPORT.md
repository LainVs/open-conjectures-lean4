# 有限射影平面素数幂猜想（OPEN）与 Bruck–Ryser 定理（1949）形式化报告

> **开放猜想（Prime Power Conjecture, OPEN）**：任何有限射影平面的阶 $n$ 是否必然是素数幂 $n = p^k$ ？至今最小的未决阶为 $n = 12$ （已知 $n = 10$ 经 Lam 等人于 1989 年计算机穷举排除， $n = 6, 14, 21, 22$ 由 Bruck–Ryser 定理排除）。
>
> **学术定位声明（Leiden Declaration）**：本模块 [`BruckRyser.lean`](../lean_project/FrontierMath/BruckRyser.lean) 完成的是 **Bruck–Ryser 不可存在性定理（1949）** 及相关数论与设计理论基础设施的**纯 Lean 4.36.0（零 Mathlib、零 `sorry`、仅标准公理）从零完全机器验证形式化**，而不是解决 $n = 12$ 的开放猜想本身。

---

## 1. 数学背景与核心命题

设 $\Pi$ 为阶为 $n \ge 1$ 的有限射影平面，其点数与线数均为 $v = n^2 + n + 1$ ，满足：
1. 每条线恰好经过 $n + 1$ 个点；
2. 每个点恰好位于 $n + 1$ 条线上；
3. 任意两个不同点唯一确定一条直线；
4. 任意两条不同直线唯一相交于一点。

**Prime Power Conjecture（OPEN）** 猜测：若存在 $n$ 阶有限射影平面，则 $n = p^k$ （ $p$ 为素数， $k \ge 1$ ）。对素数幂 $n = q$ ，有限域 $\mathbb{F}_q$ 上的射影平面 $PG(2, q)$ 总是存在；但对非素数幂阶，至今已知最一般性的解析/代数障碍定理仍是 **Bruck–Ryser 定理（1949）**：

> **Bruck–Ryser 定理**：若存在 $n \ge 1$ 阶有限射影平面，且 $n \equiv 1 \pmod 4$ 或 $n \equiv 2 \pmod 4$ ，则 $n$ 必可表示为两个整数的平方和：

$$
n = a^2 + b^2 \quad (a, b \in \mathbb{N})
$$

等价地，若存在素数 $p \equiv 3 \pmod 4$ 以奇数次幂整除 $n$ （即 $p \mid n$ 且 $p^2 \nmid n$ ，从而由 Fermat 平方和障碍可知 $n$ 不能表示为两平方和），则**不存在** $n$ 阶有限射影平面。这一判据直接排除了无穷多阶数，包括最小的合数非素数幂阶 $n = 6$ ，以及 $n = 14, 21, 22, 30, 33, 38, \dots$ 。

---

## 2. 纯 Lean 4.36.0 从零证明架构

由于工程严格禁用 Mathlib，我们在 [`BruckRyser.lean`](../lean_project/FrontierMath/BruckRyser.lean) 中完全自包含地搭建了从初等数论、有理数域到四元数矩阵正交变换与线性形式消元引擎的全部 5 个层次：

| 层次 | 核心定理（Lean 标识符） | 数学内容与证明方法 |
| :--- | :--- | :--- |
| **Part 1：四平方和定理** | `lagrange_four_squares` | Euler 四平方和恒等式 + 中心余数模 $p$ 归约 $x^2 + y^2 + 1 \equiv 0 \pmod p$ + Euler 无限下降法，从零证明 Lagrange 四平方和定理 |
| **Part 2：两平方和下降与障碍** | `rat_sum_two_sq_implies_int`<br>`not_sum_two_sq_of_prime_mod4_sqfree` | **Aubry–Davenport–Cassels 割线下降法**：若 $n d^2 = u^2 + v^2$ （ $d \ge 1$ ），则 $n = a^2 + b^2$ ；结合 Fermat 小定理的模运算 $a^{p-1} \equiv 1 \pmod p$ 证明 $p \equiv 3 \pmod 4$ 奇幂整除时的不可表示性 |
| **Part 3：轻量有理域与消元引擎** | `BRRat`、`elim_all` | 基于整数商集 `Quotient brSetoid` 构造自包含有理数域 `BRRat` ；针对线性形式对 $(L_i, R_i)$ 的平方和恒等式，实现通过变量替换逐步消去所有变元至只剩 $X^2 + W^2$ 项的通用线性形式消元引擎 |
| **Part 4：Bruck–Ryser 主定理** | `pp_incidence_quadratic`<br>`bruck_ryser_theorem` | 证明关联矩阵二次型恒等式 $\sum_i L_i(x)^2 = n \sum_j x_j^2 + (\sum_j x_j)^2$ ；在 $v + 1 \equiv 0 \pmod 4$ 时通过 Lagrange 四平方和构造 $4 \times 4$ 分块四元数正交变换 `quaternion_block_transform` 将 $x_j$ 反演回 $y_j$ 并将 $n$ 从右端移至单侧平方和，最后对 $v$ 个变量执行 `elim_all` 消元并调用 Aubry–Davenport–Cassels 下降完成证明 |
| **Part 5：无穷排除族与显式构造** | `no_projective_plane_of_prime_mod4_sqfree`<br>`no_projective_plane_order_6_14_21_22`<br>`fano_plane_exists`<br>`pg2_order3_exists` | 导出无穷排除族及 $n = 6, 14, 21, 22$ 的显式不可存在性；并通过 Singer 差集 $\{0,1,3\} \pmod 7$ 与 $\{0,1,3,9\} \pmod{13}$ 显式构造并验证 Fano 平面 $PG(2,2)$ 与 $PG(2,3)$ |

---

## 3. 机器验证与公理审计

- **编译指令**：在 `lean_project/` 下执行 `lake build`
- **审计结果**（[`Audit.lean`](../lean_project/FrontierMath/Audit.lean) 第 273–282 行）：
  - `lagrange_four_squares`：`[propext, Classical.choice, Quot.sound]`
  - `rat_sum_two_sq_implies_int`：**`[propext, Quot.sound]`**（无 `Classical.choice`）
  - `not_sum_two_sq_of_prime_mod4_sqfree`：`[propext, Classical.choice, Quot.sound]`
  - `pp_incidence_quadratic`：**`[propext, Quot.sound]`**（无 `Classical.choice`）
  - `bruck_ryser_theorem`：`[propext, Classical.choice, Quot.sound]`
  - `no_projective_plane_of_prime_mod4_sqfree`：`[propext, Classical.choice, Quot.sound]`
  - `no_projective_plane_order_6_14_21_22`：`[propext, Classical.choice, Quot.sound]`
  - `fano_plane_exists`：`[propext, Classical.choice, Quot.sound]`
  - `pg2_order3_exists`：`[propext, Classical.choice, Quot.sound]`
- **全库状态**：零 `sorry`、零 `admit`、零自定义 `axiom`、零警告。
