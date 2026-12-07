import itertools
import random
from collections import deque

def is_connected(adj, n):
    vis = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in vis:
                vis.add(v)
                q.append(v)
    return len(vis) == n

def max_induced_forest(adj, n):
    # A subset S induces a forest iff every connected component is a tree,
    # i.e., edges(S) == |S| - num_components(S), or simply acyclic via DFS.
    for r in range(n, 0, -1):
        for sub in itertools.combinations(range(n), r):
            sset = set(sub)
            vis = set()
            acyclic = True
            for start in sub:
                if start in vis:
                    continue
                # BFS/DFS with parent
                q = deque([(start, -1)])
                vis.add(start)
                while q and acyclic:
                    u, par = q.popleft()
                    for v in adj[u]:
                        if v not in sset:
                            continue
                        if v not in vis:
                            vis.add(v)
                            q.append((v, u))
                        elif v != par:
                            acyclic = False
                            break
                if not acyclic:
                    break
            if acyclic:
                return r
    return 0

def max_induced_bipartite(adj, n):
    for r in range(n, 0, -1):
        for sub in itertools.combinations(range(n), r):
            sset = set(sub)
            col = {}
            ok = True
            for start in sub:
                if start in col:
                    continue
                col[start] = 0
                q = deque([start])
                while q and ok:
                    u = q.popleft()
                    for v in adj[u]:
                        if v not in sset:
                            continue
                        if v not in col:
                            col[v] = 1 - col[u]
                            q.append(v)
                        elif col[v] == col[u]:
                            ok = False
                            break
                if not ok:
                    break
            if ok:
                return r
    return 0

def path_cover_number(adj, n):
    # Bitmask DP: find all masks that form a single simple path
    N = 1 << n
    dp_end = [0] * N # bitmask of possible ending vertices for a path covering `mask`
    for i in range(n):
        dp_end[1 << i] = 1 << i
    is_path_mask = [False] * N
    for mask in range(1, N):
        if dp_end[mask]:
            is_path_mask[mask] = True
            for u in range(n):
                if (dp_end[mask] >> u) & 1:
                    for v in adj[u]:
                        if not ((mask >> v) & 1):
                            dp_end[mask | (1 << v)] |= (1 << v)
    # Min partition of (N - 1) into is_path_mask subsets
    full = N - 1
    min_p = [n + 1] * N
    min_p[0] = 0
    for mask in range(1, N):
        # Iterate over submasks of mask containing the lowest set bit of mask
        lsb = mask & -mask
        sub = mask
        while sub > 0:
            if (sub & lsb) and is_path_mask[sub]:
                cand = 1 + min_p[mask ^ sub]
                if cand < min_p[mask]:
                    min_p[mask] = cand
            sub = (sub - 1) & mask
    return min_p[full]

def check_graph(adj, n):
    f = max_induced_forest(adj, n)
    b = max_induced_bipartite(adj, n)
    p = path_cover_number(adj, n)
    lhs = 2 * f
    rhs = p + b + 1
    return f, b, p, lhs - rhs

def main():
    print("=== Exhaustive test of WOWII Conjecture 40 on connected graphs n=2..6 ===")
    sharp_examples = []
    min_gap = 999
    for n in range(2, 7):
        edges = list(itertools.combinations(range(n), 2))
        m = len(edges)
        for mask in range(1, 1 << m):
            adj = [[] for _ in range(n)]
            for idx, (u, v) in enumerate(edges):
                if (mask >> idx) & 1:
                    adj[u].append(v)
                    adj[v].append(u)
            if not is_connected(adj, n):
                continue
            f, b, p, gap = check_graph(adj, n)
            if gap < min_gap:
                min_gap = gap
            if gap < 0:
                print(f"COUNTEREXAMPLE FOUND at n={n}! f={f}, b={b}, p={p}, 2f={2*f} < p+b+1={p+b+1}")
                print("Edges:", [edges[i] for i in range(m) if (mask >> i) & 1])
                return
            if gap == 0 and len(sharp_examples) < 5:
                sharp_examples.append((n, f, b, p, [edges[i] for i in range(m) if (mask >> i) & 1]))
    print(f"Exhaustive n=2..6 complete. Min gap (2f - (p+b+1)) = {min_gap}")
    for ex in sharp_examples:
        print("  Sharp example:", ex)

    print("\n=== Targeted search for p(G) >= 2 and random graphs n=7..10 ===")
    random.seed(2026)
    min_gap_rand = 999
    for n in range(7, 11):
        for trial in range(150):
            # Include bipartite / tree-like / multi-leaf graphs to maximize p(G)
            adj = [set() for _ in range(n)]
            # Build random tree
            for v in range(1, n):
                # bias toward small-index parents to create high-degree hubs -> high p(G)
                u = random.randint(0, max(0, v // 2))
                adj[u].add(v)
                adj[v].add(u)
            extra = random.randint(0, n)
            for _ in range(extra):
                u = random.randint(0, n - 1)
                v = random.randint(0, n - 1)
                if u != v:
                    adj[u].add(v)
                    adj[v].add(u)
            adj_list = [list(s) for s in adj]
            f, b, p, gap = check_graph(adj_list, n)
            if gap < min_gap_rand:
                min_gap_rand = gap
                print(f"  n={n} new min gap={gap} (f={f}, b={b}, p={p})")
            if gap < 0:
                print(f"COUNTEREXAMPLE FOUND at n={n}! f={f}, b={b}, p={p}")
                print("Edges:", [(u, v) for u in range(n) for v in adj_list[u] if u < v])
                return
    print(f"Targeted search n=7..10 complete. Min gap = {min_gap_rand}")

if __name__ == "__main__":
    main()
