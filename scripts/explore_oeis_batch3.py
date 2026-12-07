from fractions import Fraction
import math

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    if n % 3 == 0: return n == 3
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True

def test_a109908(max_n=100000):
    print(f"Testing A109908 (k(n-k)-1 prime for some 1<=k<=n/2) for 4 <= n <= {max_n}...")
    for n in range(4, max_n + 1):
        ok = False
        for k in range(1, n // 2 + 1):
            if is_prime(k * (n - k) - 1):
                ok = True
                break
        if not ok:
            print(f"COUNTEREXAMPLE A109908 & A109909 at n={n}!")
            return
    print("No counterexample for A109908 up to", max_n)

def test_a108866(max_n=800):
    print(f"Testing A108866 (num(-2/n + sum 2^k/k) mod n^2 == 0 iff n prime) for 4 <= n <= {max_n}...")
    s = Fraction(0, 1)
    for k in range(1, max_n + 1):
        s += Fraction(1 << k, k)
        if k > 3:
            val = s + Fraction(-2, k)
            div = (val.numerator % (k * k)) == 0
            p = is_prime(k)
            if div != p:
                print(f"COUNTEREXAMPLE A108866 at n={k}: div={div}, prime={p}")
                return
    print("No counterexample for A108866 up to", max_n)

def test_a1157(max_n=2000):
    print(f"Testing A001157 (Zhi-Wei Sun: fract(sigma_k(n)/n^k) distinct) for k=2..5, n<= {max_n}...")
    for k in range(2, 6):
        seen = {}
        for n in range(1, max_n + 1):
            # sigma_k(n) / n^k = sum_{d|n} 1/d^k
            # To compute fractional part exactly: compute (sigma_k(n) % n^k) / n^k reduced!
            nk = n ** k
            sig = 0
            for d in range(1, int(n**0.5) + 1):
                if n % d == 0:
                    sig += d ** k
                    if d * d != n:
                        sig += (n // d) ** k
            rem = sig % nk
            g = math.gcd(rem, nk)
            frac = (rem // g, nk // g)
            if frac in seen:
                print(f"COUNTEREXAMPLE A001157 at k={k}, n1={seen[frac]}, n2={n}, fract={frac}")
                return
            seen[frac] = n
    print("No counterexample for A001157 up to", max_n)

if __name__ == "__main__":
    test_a109908(100000)
    test_a108866(500)
    test_a1157(1500)
