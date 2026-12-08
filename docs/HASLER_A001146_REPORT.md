# OEIS A001146 (Hasler's Divisibility Conjecture)：形式化证明、数论归约与自然语言解析

> **查新确认（2026-12-08）**：M. F. Hasler 于 2015 年提出的 A001146 反方向猜想目前仍处于 **OPEN（未解决）** 状态，收录于 `google-deepmind/formal-conjectures`（`FormalConjectures/OEIS/1146.lean`）。  
> **形式化验证状态**：已通过 **Lean 4.36.0** 纯核心库全量编译验证（零 `sorry`、零 `admit`、零自定义 `axiom`）  
> **公理依赖审计**：全部 6 项核心定理均为**完全构造性证明**，仅依赖 `[propext, Quot.sound]`（无需 `Classical.choice`）

---

## 1. 问题来源与数学陈述

设 $k > 1$ 为正整数。M. F. Hasler (2015) 猜想：
$$(k^4 - 1) \mid (2^k - 1) \iff \exists n \ge 2,\ k = 2^{2^n}$$
即满足 $k^4 - 1 \mid 2^k - 1$ 的整数 $k > 1$ 恰好就是序列 $\{16, 256, 65536, 4294967296, \dots\}$ 。

---

## 2. 核心定理与自然语言逐步证明

### 引理 1（指数整除充要刻画：`div_pow_sub_one_iff`）
对任意自然数 $m, n \in \mathbb{N}$ ， $(2^m - 1) \mid (2^n - 1) \iff m \mid n$ 。
* **充分性**：若 $n = mq$ ，由恒等式 $2^{m(k+1)} - 1 = (2^{mk} - 1)\cdot 2^m + (2^m - 1)$ 对 $q$ 归纳即得。
* **必要性**：若 $m=0$ ，则 $0 \mid 2^n - 1 \implies 2^n = 1 \implies n = 0$ 。若 $m > 0$ ，作带余除法 $n = mq + r$ （ $0 \le r < m$ ），由恒等式：
  $$2^n - 1 = (2^{mq} - 1)\cdot 2^r + (2^r - 1)$$
  结合 $(2^m - 1) \mid (2^{mq} - 1)$ 与 $(2^m - 1) \mid (2^n - 1)$ ，得 $(2^m - 1) \mid (2^r - 1)$ 。又因 $r < m \implies 2^r - 1 < 2^m - 1$ ，故必有 $2^r - 1 = 0$ ，即 $r = 0$ ， $m \mid n$ 。

### 定理 1（正向完备证明：`hasler_forward`）
对任意 $n \ge 2$ ，令 $k = 2^{2^n}$ ，则 $(k^4 - 1) \mid (2^k - 1)$ 。
* **证明**：由归纳法易证对一切 $n \ge 2$ 有 $n + 2 \le 2^n$ ，故 $2^{n+2} \mid 2^{2^n} = k$ 。又 $k^4 - 1 = (2^{2^n})^4 - 1 = 2^{2^{n+2}} - 1$ ，由引理 1 立得 $(2^{2^{n+2}} - 1) \mid (2^k - 1)$ 。

### 定理 2（奇偶性与下界：`hasler_k_even`, `hasler_k_ge_16`）
任何满足 $k > 1$ 且 $(k^4 - 1) \mid (2^k - 1)$ 的整数 $k$ 必满足 $2 \mid k$ 且 $k \ge 16$ 。
* **证明**：若 $k$ 为奇数，则 $k^4 - 1$ 为偶数而 $2^k - 1$ 为奇数，偶数不能整除奇数，矛盾！故 $2 \mid k$ 。又 $2^k - 1 > 0$ 蕴含 $k^4 \le 2^k$ ，逐一检验偶数 $k \in \{2,4,6,8,10,12,14\}$ 均不满足 $k^4 \le 2^k$ ，故 $k \ge 16$ 。

### 定理 3（模 5 / 模 4 二分归约：`hasler_mod5_mod4_dichotomy`）
任何满足 $k > 1$ 且 $(k^4 - 1) \mid (2^k - 1)$ 的整数 $k$ 必满足 $4 \mid k$ 或 $10 \mid k$ 。
* **证明**：若 $5 \mid k$ ，结合 $2 \mid k$ 即得 $10 \mid k$ ；若 $5 \nmid k$ ，由费马小定理（直接枚举 $k \bmod 5 \in \{1,2,3,4\}$ ）知 $5 \mid (k^4 - 1) \mid (2^k - 1)$ ，故 $2^k \equiv 1 \pmod 5$ 。因 $2^4 \equiv 1 \pmod 5$ 且 $2 \mid k$ ，若 $k \equiv 2 \pmod 4$ 则 $2^k \equiv 2^2 = 4 \not\equiv 1 \pmod 5$ 矛盾，故必有 $4 \mid k$ 。

### 定理 4（2 的幂情形完整解决：`hasler_power_of_two_iff`）
对任意 $a \ge 1$ ，令 $k = 2^a$ ，则 $((2^a)^4 - 1) \mid (2^{2^a} - 1) \iff \exists n \ge 2,\ a = 2^n$ 。
* **证明**：由引理 1， $(2^{4a}-1) \mid (2^{2^a}-1) \iff 4a \mid 2^a$ ，从而 $a \mid 2^a$ 。利用纯归纳引理 `dvd_two_pow_is_pow`（ $2^m$ 的任意正因子必为 2 的幂），得 $a = 2^n$ ；再由 $4 \cdot 2^n \mid 2^{2^n}$ 排除 $n=0, 1$ 即得 $n \ge 2$ 。

---

## 3. Python 扩展搜索与 Lean 4 审计日志

- **Python 验证**（`scripts/explore_hasler_a001146.py`）：利用定理 2、3 将搜索空间加速过滤后检验至 $k \le 500,000$ ，仅命中 `[16, 256, 65536]`。
- **Lean 4 公理审计**：全部 6 项定理均仅依赖 `[propext, Quot.sound]`，零 `sorryAx`、零 `Classical.choice`。
