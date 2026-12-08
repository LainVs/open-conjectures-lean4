# Brocard's Problem（Brocard 猜想）：Lean 4 全公理审计报告

## 1. 猜想背景与历史状态

**Brocard 问题（Brocard's Problem）**由 Henri Brocard 于 1876 年提出，并于 1913 年由 Srinivasa Ramanujan 独立重新提出，是阶乘与平方数交叉领域最经典的开放猜想之一。

- **数学表述**：寻找所有满足如下丢番图方程的正整数对 $(n, m)$：
  $$n! + 1 = m^2.$$
  目前仅发现三组解——著名的 **Brown 数对（Brown Numbers）**：$(4, 5)$、$(5, 11)$ 与 $(7, 71)$。
- **研究现状（GENUINELY OPEN）**：
  - Berndt 与 Galway（2000）通过计算验证至 $n \le 10^9$ 均无第四组解；
  - Matson（2017）进一步将搜索上界推至 $n \le 10^{12}$；
  - Dabrowski（1996）证明了若广义化为 $n! + A = m^2$ 则在 $A$ 非平方数时仅有有限解，但**对于 $A = 1$ 的原问题，是否存在第四组解至今仍完全未解决（OPEN）**。

本模块 [BrocardProblem.lean](file:///c:/Users/Lenovo/Desktop/uni_project/lean_project/FrontierMath/BrocardProblem.lean) 在 **纯 Lean 4.36.0 内核（零 Mathlib、零 `sorry`、仅标准公理）** 中，跨领域复用 [FiniteFieldChar.lean](file:///c:/Users/Lenovo/Desktop/uni_project/lean_project/FrontierMath/FiniteFieldChar.lean) 中的 **Wilson 定理** 与 [ChevalleyWarning.lean](file:///c:/Users/Lenovo/Desktop/uni_project/lean_project/FrontierMath/ChevalleyWarning.lean) 中的 **Fermat 小定理**，并从零构建 **Gauss 引理与二次互反律第二补充定理**，证明了 9 项核心结构与无穷障碍族定理。

---

## 2. 已证明定理汇总（9 项全公理审计定理）

| 定理名称 | 数学内容 | 证明技术与跨领域迁移 |
| :--- | :--- | :--- |
| `brocard_brown_numbers` | Brown 数对验证：$(4,5)$、$(5,11)$ 与 $(7,71)$ 均满足 $n! + 1 = m^2$ | 精确可判定验证 |
| `brocard_ge_four_and_odd` | 基本结构约束：任意解必满足 $n \ge 4$、$m \ge 5$ 且 $m$ 为奇数 | 排除 $n \le 3$ 后利用 $24 \mid n!$ 推出 $m^2 \equiv 1 \pmod 2$ |
| `brocard_small_classification` | **小规模全分类**：当 $n \le 11$ 时，$(4,5)$、$(5,11)$ 与 $(7,71)$ 是**全部**解 | 构造夹逼引理 `not_sq_of_between`（ $a^2 < x < (a+1)^2 \implies x$ 非平方数）逐一排除 $n \in \{0..11\}\setminus\{4,5,7\}$ |
| `brocard_odd_prime_pow_split` | **奇素数幂分裂**：对任意奇素数 $p$，若 $p^e \mid n!$，则 $p^e \mid (m-1)$ 或 $p^e \mid (m+1)$ | 利用 $n! = (m-1)(m+1)$ 与 $\gcd(m-1, m+1) \mid 2$ 实现素因子幂整除分裂 |
| `brocard_two_adic_split` | **$2$-adic 分裂**：若 $e \ge 2$ 且 $2^e \mid n!$，则 $2^{e-1} \mid (m-1)$ 或 $2^{e-1} \mid (m+1)$ | 对奇 $m = 2t+1$ 分解 $n! = 4 t(t+1)$ 并利用奇偶互斥完成 $2$-adic 分裂 |
| `brocard_wilson_prime_bridge` | **Wilson 素数平方整除桥**：若 $n+1$ 为素数且 $n!+1=m^2$，则 $(n+1)^2 \mid (n!+1)$ | **跨领域迁移**：调用 `FiniteFieldChar.wilson_theorem` 得 $n! \equiv -1 \pmod{n+1}$，由素性推出 $(n+1) \mid m$ |
| `second_supplement_qr_two` | **二次互反律第二补充定理**：对任意奇素数 $p$， $2^{(p-1)/2} \equiv 1 \pmod p$ 当且仅当 $p \equiv \pm 1 \pmod 8$ | 从零证明 **Gauss 引理**（构造 $\{1,\dots,(p-1)/2\}$ 上的对合重排与 `prodList` 双射乘积），经 `invMod` 消去 $((p-1)/2)!$ 后依 $p \bmod 8$ 奇偶性定符号 |
| `brocard_no_sol_prime_sub_two` | **无穷素数邻域障碍族 I**：若 $p = n+2$ 为素数且 $p \equiv 3, 5 \pmod 8$，则 $n! + 1 = m^2$ 无解 | 由 Wilson 定理得 $n! \equiv 1 \pmod p \implies m^2 \equiv 2 \pmod p$，与 `second_supplement_qr_two` 矛盾 |
| `brocard_no_sol_prime_sub_three` | **无穷素数邻域障碍族 II**：若 $p = n+3$ 为素数且 $p \equiv 3, 5 \pmod 8$，则 $n! + 1 = m^2$ 无解 | 由 Wilson 定理得 $2 \cdot n! \equiv -1 \pmod p \implies (2m)^2 \equiv 2 \pmod p$，再次与 `second_supplement_qr_two` 矛盾 |

---

## 3. 全公理审计结果

在 `FrontierMath/Audit.lean` 中对上述 9 条公开定理执行 `#print axioms` 审计，全部仅依赖 Lean 4 标准核心公理（`propext`、`Classical.choice`、`Quot.sound`），零 `sorry`、零 `admit`、零自定义 `axiom`。
