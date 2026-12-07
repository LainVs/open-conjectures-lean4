import itertools
import random
from collections import deque

def bfs_dist(adj, start, n):
    dist = [-1] * n
    dist[start] = 0
    q = deque([start])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist

def is_connected(adj, n):
    return all(x != -1 for x in bfs_dist(adj, 0, n))

def has_c4(adj, n):
    for a in range(n):
        for b in adj[a]:
            if b <= a: continue
            for c in adj[b]:
                if c == a: continue
                for d in adj[c]:
                    if d != a and d != b and d in adj[a]:
                        return True
    return False

def max_independent_set(adj, nodes):
    nodes = list(nodes)
    k = len(nodes)
    if k == 0:
        return 0
    best = 1
    for r in range(k, 1, -1):
        if r <= best:
            break
        for sub in itertools.combinations(nodes, r):
            sset = set(sub)
            ok = True
            for u in sub:
                if any(v in sset for v in adj[u]):
                    ok = False
                    break
            if ok:
                return r
    return best

def largest_induced_path(adj, n):
    # path(G) = max vertices in an induced path
    best = 1
    # DFS over induced paths
    def dfs(curr, path_set):
        nonlocal best
        if len(path_set) > best:
            best = len(path_set)
        for nxt in adj[curr]:
            if nxt in path_set:
                continue
            # nxt must not be adjacent to any node in path_set except curr
            if all((v == curr or v not in adj[nxt]) for v in path_set):
                path_set.add(nxt)
                dfs(nxt, path_set)
                path_set.remove(nxt)
    for start in range(n):
        dfs(start, {start})
    return best

def largest_induced_tree(adj, n):
    best = 1
    for r in range(n, 1, -1):
        if r <= best:
            break
        for sub in itertools.combinations(range(n), r):
            sset = set(sub)
            edges = 0
            for u in sub:
                for v in adj[u]:
                    if v in sset and u < v:
                        edges += 1
            if edges != r - 1:
                continue
            vis = {sub[0]}
            q = deque([sub[0]])
            while q:
                u = q.popleft()
                for v in adj[u]:
                    if v in sset and v not in vis:
                        vis.add(v)
                        q.append(v)
            if len(vis) == r:
                return r
    return best

def has_hamiltonian_path(adj, n):
    # DP bitmask
    dp = [[False] * n for _ in range(1 << n)]
    for i in range(n):
        dp[1 << i][i] = True
    for mask in range(1, 1 << n):
        for u in range(n):
            if not dp[mask][u]: continue
            for v in adj[u]:
                if not ((mask >> v) & 1):
                    dp[mask | (1 << v)][v] = True
    full = (1 << n) - 1
    return any(dp[full][u] for u in range(n))

def test_conj133(adj, n):
    eccs = [max(bfs_dist(adj, u, n)) for u in range(n)]
    rad = min(eccs)
    c4 = has_c4(adj, n)
    cC4 = 0 if c4 else 1
    l_G = sum(max_independent_set(adj, adj[v]) for v in range(n)) / n
    lhs = rad + (l_G ** cC4)
    p = largest_induced_path(adj, n)
    if p < lhs - 1e-9:
        return True, (rad, cC4, l_G, lhs, p)
    return False, None

def test_conj189(adj, n):
    degs = sorted(len(adj[u]) for u in range(n))
    second_smallest = degs[1]
    max_dist_even = 0
    for v in range(n):
        d = bfs_dist(adj, v, n)
        cnt = sum(1 for x in d if x % 2 == 0)
        if cnt > max_dist_even:
            max_dist_even = cnt
    if max_dist_even <= 1 + second_smallest:
        if not has_hamiltonian_path(adj, n):
            return True, (max_dist_even, second_smallest)
    return False, None

def main():
    random.seed(123)
    print("Exhaustive testing Conj 133 and Conj 189 on all connected graphs n=2..6...")
    for n in range(2, 7):
        edges = list(itertools.combinations(range(n), 2))
        m = len(edges)
        for mask in range(1 << m):
            adj = [set() for _ in range(n)]
            for idx, (u, v) in enumerate(edges):
                if (mask >> idx) & 1:
                    adj[u].add(v)
                    adj[v].add(u)
            if not is_connected(adj, n):
                continue
            ok133, info133 = test_conj133(adj, n)
            if ok133:
                print(f"COUNTEREXAMPLE Conj 133 at n={n}: {info133}, edges={[edges[i] for i in range(m) if (mask>>i)&1]}")
                return
            ok189, info189 = test_conj189(adj, n)
            if ok189:
                print(f"COUNTEREXAMPLE Conj 189 at n={n}: {info189}, edges={[edges[i] for i in range(m) if (mask>>i)&1]}")
                return
    print("No counterexample up to n=6. Testing random graphs n=7..12...")
    for n in range(7, 13):
        for _ in range(800):
            adj = [set() for _ in range(n)]
            for v in range(1, n):
                u = random.randint(0, v - 1)
                adj[u].add(v)
                adj[v].add(u)
            p = random.uniform(0.05, 0.7)
            for u in range(n):
                for v in range(u+1, n):
                    if random.random() < p:
                        adj[u].add(v)
                        adj[v].add(u)
            ok133, info133 = test_conj133(adj, n)
            if ok133:
                print(f"COUNTEREXAMPLE Conj 133 at n={n}: {info133}")
                print("Edges:", [(u, v) for u in range(n) for v in adj[u] if u < v])
                return
            ok189, info189 = test_conj189(adj, n)
            if ok189:
                print(f"COUNTEREXAMPLE Conj 189 at n={n}: {info189}")
                print("Edges:", [(u, v) for u in range(n) for v in adj[u] if u < v])
                return
    print("Done WOWII tests: no counterexamples found in sample.")

if __name__ == "__main__":
    main()
