# Erdős–Straus 猜想（1948）形式化、模 24 归约与最小反例素数判据报告

> **Lean 4 源码**：[`ErdosStraus.lean`](../lean_project/FrontierMath/ErdosStraus.lean)  
> **审计模块**：[`Audit.lean`](../lean_project/FrontierMath/Audit.lean)  
> **核心状态**：**OPEN（尚未被证毕）**（截至 2026 年计算机已验证至 $n \le 10^{17}$ ，虽有自然密度为 1 的部分同余类结果，但对所有 $n \ge 2$ 的一般性证明仍未完成）

---

## 1. 问题陈述与等价丢番图形式

**Erdős–Straus 猜想（1948）**断言：对任意整数 $n \ge 2$ ，方程
$$\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$$
恒存在正整数解 $(x, y, z) \in \mathbb{Z}_+^3$ 。

去分母后，该问题等价于如下纯自然数丢番图方程：
$$4xyz = n(yz + xz + xy), \qquad x, y, z > 0.$$

---

## 2. 本仓库已形式化证明的 8 项定理（零 `sorry`）

| 定理名称 | 数学内容 | 核心证明思路 / 显式构造 |
| :--- | :--- | :--- |
| `erdos_straus_mul` | **乘法封闭性**：若 $n$ 成立且 $k > 0$ ，则 $kn$ 亦成立 | 取 $(kx, ky, kz)$ |
| `erdos_straus_even` | 全部偶数 $n = 2k$ （ $k \ge 1$ ） | 取 $(k, 2k, 2k)$ |
| `erdos_straus_mod4_eq3` | 全部 $n = 4k + 3$ | 取 $x = k + 1,\quad  y = z = 2(k+1)(4k+3)$ |
| `erdos_straus_mod3_eq2` | 全部 $n = 3k + 2$ | 取 $x = k + 1,\quad  y = 3k + 2,\quad  z = (k+1)(3k+2)$ |
| `erdos_straus_mod8_eq5` | 全部 $n = 8k + 5$ | 取 $x = 2(k+1),\quad  y = (k+1)(8k+5),\quad  z = 2(k+1)(8k+5)$ |
| `erdos_straus_of_not_mod24_eq1` | **模 24 全覆盖定理**：全部 $n \ge 2$ 且 $n \not\equiv 1 \pmod{24}$ 均成立 | 按 $n \bmod 24$ 分类覆盖偶数、 $\bmod 4=3$ 、 $\bmod 8=5$ 、 $\bmod 3=2$ 及 $\bmod 24=9$ （被 $3$ 整除） |
| `erdos_straus_min_counterexample_prime_mod24` | **最小反例必为素数且 $\equiv 1 \pmod{24}$** | 反证法结合 `erdos_straus_of_not_mod24_eq1` 与乘法封闭性 `erdos_straus_mul` |
| `erdos_straus_le_100` | **$2 \le n \le 100$ 全量验证** | 结合模 24 定理与 $25=5\times 5$ 、 $49=7\times 7$ 、`73` $(20,292,730)$ 、`97` $(25,970,4850)$ |

---

## 3. Lean 4 公理审计日志

`lake build` 实测所有 8 项定理仅依赖 Lean 4 标准公理（其中 7 项为完全构造性证明，不使用 `Classical.choice`）：
```text
'ErdosStraus.erdos_straus_mul' depends on axioms: [propext]
'ErdosStraus.erdos_straus_even' depends on axioms: [propext, Quot.sound]
'ErdosStraus.erdos_straus_mod4_eq3' depends on axioms: [propext, Quot.sound]
'ErdosStraus.erdos_straus_mod3_eq2' depends on axioms: [propext, Quot.sound]
'ErdosStraus.erdos_straus_mod8_eq5' depends on axioms: [propext, Quot.sound]
'ErdosStraus.erdos_straus_of_not_mod24_eq1' depends on axioms: [propext, Quot.sound]
'ErdosStraus.erdos_straus_min_counterexample_prime_mod24' depends on axioms: [propext, Classical.choice, Quot.sound]
'ErdosStraus.erdos_straus_le_100' depends on axioms: [propext, Quot.sound]
```
