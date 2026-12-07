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

def test_a113010(max_d=200):
    print(f"Testing A113010 fixed points for digits d <= {max_d}...")
    hits = []
    for d in range(2, max_d + 1):
        # n = d^s must have d digits: 10^(d-1) <= d^s < 10^d
        min_s = math.ceil((d - 1) * math.log(10, d))
        max_s = math.floor(d * math.log(10, d))
        for s in range(max(1, min_s), min(9 * d, max_s) + 1):
            val = d ** s
            st = str(val)
            if len(st) == d and sum(int(c) for c in st) == s:
                hits.append((val, d, s))
    print("A113010 hits (excluding 1):", hits)

def test_a109905(max_n=10000):
    print(f"Testing A109905 (k(n-k)+1 all composite) for n <= {max_n}...")
    zeros = []
    for n in range(1, max_n + 1):
        found_prime = False
        for k in range(1, n // 2 + 1):
            if is_prime(k * (n - k) + 1):
                found_prime = True
                break
        if not found_prime:
            zeros.append(n)
    print("A109905 zeros:", zeros)

def test_a1146(max_k=200000):
    print(f"Testing A001146 (k^4-1 | 2^k-1) for even k <= {max_k}...")
    hits = []
    for k in range(2, max_k + 1, 2):
        mod = k**4 - 1
        if pow(2, k, mod) == 1:
            hits.append(k)
    print("A001146 hits:", hits)

def test_a113609(limit=10000000):
    # q and q+2 both prime powers, neither prime, q >= 10^6
    # Actually one of q, q+2 must be odd, the other is odd too! Wait: if q is even prime power (2^a), q+2 = 2^a + 2 = 2(2^(a-1)+1), not prime power unless 2^a+2=4 -> q=2.
    # So both q and q+2 are odd prime powers!
    print(f"Testing A113609 (odd prime powers q, q+2 >= 10^6, neither prime) up to {limit}...")
    # Generate all odd prime powers p^e (e >= 2) up to limit
    # Sieve primes up to sqrt(limit)
    sq = int(limit**0.5) + 1
    sieve = [True] * (sq + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(sq**0.5) + 1):
        if sieve[i]:
            for j in range(i*i, sq + 1, i):
                sieve[j] = False
    primes = [i for i, v in enumerate(sieve) if v and i > 2]
    pp = set()
    for p in primes:
        val = p * p
        while val <= limit + 2:
            pp.add(val)
            val *= p
    hits = []
    for q in sorted(pp):
        if q >= 1000000 and (q + 2) in pp:
            hits.append((q, q + 2))
    print("A113609 hits:", hits)

if __name__ == "__main__":
    test_a113010(300)
    test_a109905(5000)
    test_a1146(50000)
    test_a113609(10000000)
