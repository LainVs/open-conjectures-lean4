def main():
    limit = 500000
    print(f"Searching Hasler's conjecture (k^4 - 1) | (2^k - 1) for 2 <= k <= {limit}...")
    hits = []
    # Proven necessary condition: k must be even and (4 | k or 10 | k)
    for k in range(2, limit + 1, 2):
        if (k % 4 != 0) and (k % 10 != 0):
            continue
        mod = k**4 - 1
        if pow(2, k, mod) == 1:
            hits.append(k)
    print(f"Hits up to {limit}: {hits}")

if __name__ == "__main__":
    main()
