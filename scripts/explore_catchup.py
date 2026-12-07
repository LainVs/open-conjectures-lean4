from functools import lru_cache

# Outcomes: 1 = win, 0 = draw, -1 = loss (from current player's perspective)
def neg(o):
    return -o

def best(outcomes):
    return max(outcomes) if outcomes else -1

def solve_catchup(N):
    # State: (mask, diff, is_first) where diff = s_me - s_opp
    # Numbers are 1..N (bit i represents i+1)
    vals = [i + 1 for i in range(N)]
    full = (1 << N) - 1

    @lru_cache(maxsize=None)
    def dp(mask, diff, is_first):
        if mask == 0:
            if diff > 0: return 1
            elif diff < 0: return -1
            else: return 0
        rem_sum = sum(vals[i] for i in range(N) if (mask >> i) & 1)
        if is_first:
            res = -1
            for i in range(N):
                if (mask >> i) & 1:
                    # p1 picks one number, turn passes to p2; p2's diff becomes -(diff + vals[i])
                    o = neg(dp(mask ^ (1 << i), -(diff + vals[i]), False))
                    if o > res:
                        res = o
                    if res == 1:
                        return 1
            return res
        else:
            # Current player's score < opponent's (diff < 0) at start of turn
            # If even taking all remaining still leaves diff + rem_sum < 0, game ends immediately
            if diff + rem_sum < 0:
                return -1
            res = -1
            for i in range(N):
                if (mask >> i) & 1:
                    ndiff = diff + vals[i]
                    nmask = mask ^ (1 << i)
                    if ndiff >= 0:
                        o = neg(dp(nmask, -ndiff, False))
                    else:
                        o = dp(nmask, ndiff, False)
                    if o > res:
                        res = o
                    if res == 1:
                        return 1
            return res

    return dp(full, 0, True)

def main():
    names = {1: "WIN (p1)", 0: "DRAW", -1: "LOSS (p2 wins)"}
    print("Testing Catch-Up({1..N}) for N = 1..15...")
    for n in range(1, 16):
        tn = n * (n + 1) // 2
        o = solve_catchup(n)
        parity = "EVEN" if tn % 2 == 0 else "ODD"
        print(f"N={n:2d} | T_N={tn:3d} ({parity:4s}) | Outcome={names[o]}")
        if tn % 2 == 0 and o != 0:
            print(f"  >>> COUNTEREXAMPLE FOUND AT N={n}! T_N is even but outcome is {names[o]}!")

if __name__ == "__main__":
    main()
