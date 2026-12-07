import math

def test_a104320(max_n=5000):
    print(f"Testing A104320 (zeros in ternary of 2^n) for 16 <= n <= {max_n}...")
    val = 1 << 15
    hits = []
    for n in range(16, max_n + 1):
        val <<= 1
        # convert to base 3
        x = val
        has_zero = False
        while x > 0:
            if x % 3 == 0:
                has_zero = True
                break
            x //= 3
        if not has_zero:
            hits.append(n)
    print("A104320 counterexamples (no 0 in ternary):", hits)

def sum_digits(n):
    s = 0
    while n > 0:
        s += n % 10
        n //= 10
    return s

def test_a100800(max_n=50000, max_iter=2000):
    print(f"Testing A100800 (f(n)=n+sum_digits(n)) for 1 <= n <= {max_n}...")
    slowest = (0, 0)
    unsolved = []
    for n in range(1, max_n + 1):
        cur = n
        found = False
        for k in range(1, max_iter + 1):
            cur = cur + sum_digits(cur)
            if cur % n == 0:
                if k > slowest[0]:
                    slowest = (k, n)
                found = True
                break
        if not found:
            unsolved.append(n)
    print(f"A100800 slowest up to {max_n}: {slowest[0]} iters at n={slowest[1]}")
    print(f"A100800 unsolved within {max_iter} iters:", unsolved[:20])

def test_a103662_a40(max_b=200000):
    print(f"Testing A103662 a(40) (b^40 has no digit 0) for 2 <= b <= {max_b}...")
    hits = []
    for b in range(2, max_b + 1):
        if b % 10 == 0:
            continue
        # quick check last 2 digits: if b^40 mod 100 has 0 in tens place
        m100 = pow(b, 40, 100)
        if m100 < 10 or m100 % 10 == 0:
            continue
        m1000 = pow(b, 40, 1000)
        if (m1000 // 100) % 10 == 0:
            continue
        s = str(b ** 40)
        if '0' not in s:
            hits.append(b)
    print("A103662 a(40) hits:", hits)

if __name__ == "__main__":
    test_a104320(5000)
    test_a100800(20000, 2000)
    test_a103662_a40(100000)
