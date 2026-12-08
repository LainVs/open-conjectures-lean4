# Černý 同步自动机猜想（1964）形式化、基础情形与极值自动机全维紧性证明报告

> **Lean 4 源码**：[`CernyConjecture.lean`](../lean_project/FrontierMath/CernyConjecture.lean)  
> **审计模块**：[`Audit.lean`](../lean_project/FrontierMath/Audit.lean)  
> **核心状态**：**OPEN（尚未被证毕）**（作为理论计算机科学自动机领域最著名的未解难题之一，一般 $n$ 状态同步确定性有限自动机是否存在长度 $\le (n-1)^2$ 的复位词仍未完全证明）

---

## 1. 问题背景与核心定义

设 $M = (Q, \Sigma, \delta)$ 是一个具有 $n = |Q|$ 个状态的确定性有限自动机（DFA）。若存在输入词 $w \in \Sigma^$ 与目标状态 $t \in Q$ ，使得无论从任何初始状态 $s \in Q$ 出发，读取 $w$ 后都停留在 $t$ （即 $\delta^(s, w) = t$ ），则称 $w$ 为 $M$ 的**复位词（Reset Word）**，并称 $M$ 是**可同步的（Synchronizing）**。

**Černý 猜想（1964）**断言：任意 $n \ge 1$ 个状态的可同步 DFA，必存在长度至多为 $(n - 1)^2$ 的复位词：
$$|w| \le (n - 1)^2.$$

---

## 2. 本仓库已形式化证明的 6 项核心定理（零 `sorry`）

| 定理名称 | 数学/计算机科学内容 | 核心证明思路 |
| :--- | :--- | :--- |
| `sync_iff_pair_mergeable` | **成对归并等价定理**： $n > 0$ 时 DFA 可同步当且仅当任意两状态 $(s, t)$ 均可被某词合并 | 反向对状态列表长度归纳：逐个将新状态与当前公共目标状态合并 |
| `cerny_n1_bound` | $n = 1$ 情形完全成立 | 空词 `[]` 长度为 $0 = (1 - 1)^2$ |
| `cerny_n2_bound` | $n = 2$ 情形对任意有限字母表 `Fin k` 完全成立 | 对任意复位词 $w$ 长度归纳：若首字母合并 $0,1$ 则取 $[a]$ ，否则 $a$ 为双射故 $w'$ 仍为复位词 |
| `cernyResetWord_length` | 极值复位词 $w_n = b \cdot (a^{n-1} b)^{n-2}$ 的精确长度等于 $(n - 1)^2$ | 由 $1 + (n - 2) \cdot n = (n - 1)^2$ 严格证明 |
| `cerny_automaton_sync_upper` | **全维极值自动机同步定理**：对**所有 $n \ge 2$**，Černý 自动机 $C_n$ 均被 $w_n$ 同步至状态 `0` | 证明循环不变式：`stepWord n = a^{n-1} b` 将任意状态上界严格递减 $1$ （并在 $0$ 处饱和） |
| `cerny_n3_no_shorter_reset` | **$n = 3$ 精确下界紧性**： $C_3$ 不存在任何长度 $< 4$ 的复位词 | 通过可判定谓词 `isResetWordBool` 在内核穷举长度 $0,1,2,3$ 的全部词 |

---

## 3. 自然语言核心证明解析（`cerny_automaton_sync_upper`）

对于任意 $n \ge 2$ ，Černý 极值自动机 $C_n$ 定义在状态集 $\{0, 1, \dots, n-1\}$ 上，字母表为 $\{a, b\}$ ：
- $a: s \mapsto (s + 1) \bmod n$ （循环移位）；
- $b: (n - 1) \mapsto 0$ ，且对所有 $s < n - 1$ 保持不变。

考虑单词 $\text{step} = a^{n-1} b$ ：
1. 若当前状态 $s = 0$ ，则 $a^{n-1}(0) = n - 1$ ，再经 $b$ 映回 $0$ ；
2. 若当前状态 $1 \le s \le n - 1$ ，则 $a^{n-1}(s) = s - 1 < n - 1$ ，再经 $b$ 保持为 $s - 1$ 。

因此，对任意 $k \ge 0$ 与任意状态 $s$ ，连续执行 $k$ 次 $\text{step}$ 后，状态编号必满足：
$$\delta^*(s, \text{step}^k) \le \max(0, s - k).$$
而词首的单个字母 $b$ 将全部 $n$ 个状态（含 $n-1 \mapsto 0$ ）压缩进上界 $n - 2$ 内，随后执行 $n - 2$ 次 $\text{step}$ 即把全部状态精确压至 $0$ ，总长度恰好为 $1 + (n - 2)n = (n - 1)^2$ 。

---

## 4. Lean 4 公理审计日志

`lake build` 实测所有 6 项定理仅依赖 Lean 4 标准公理（其中 5 项无需 `Classical.choice`）：
```text
'CernyConjecture.sync_iff_pair_mergeable' depends on axioms: [propext]
'CernyConjecture.cerny_n1_bound' depends on axioms: [propext, Quot.sound]
'CernyConjecture.cerny_n2_bound' depends on axioms: [propext, Quot.sound]
'CernyConjecture.cernyResetWord_length' depends on axioms: [propext, Quot.sound]
'CernyConjecture.cerny_automaton_sync_upper' depends on axioms: [propext, Quot.sound]
'CernyConjecture.cerny_n3_no_shorter_reset' depends on axioms: [propext, Classical.choice, Quot.sound]
```
