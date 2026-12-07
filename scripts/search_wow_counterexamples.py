import random
import itertools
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
    d = bfs_dist(adj, 0, n)
    return all(x != -1 for x in d)

def radius_and_min_deg(adj, n):
    eccs = []
    for u in range(n):
        d = bfs_dist(adj, u, n)
        eccs.append(max(d))
    return min(eccs), min(len(adj[u]) for u in range(n))

def largest_induced_tree(adj, n):
    # Exact for n <= 16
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

def search_conj84():
    print("Searching Conj 84 on structured + random graphs (n=7..14)...")
    # 1. Exhaustive n=7 with min_deg = 1 (actually sample/prune or random)
    # 2. Structured: K_m + path, two cliques + path + pendant, etc.
    for n in range(7, 15):
        for trial in range(500):
            # Build random graph with min_deg == 1
            # Start with a spanning tree (random) + random edges avoiding vertex 0
            adj = [set() for _ in range(n)]
            for v in range(1, n):
                u = random.randint(0, v - 1)
                adj[u].add(v)
                adj[v].add(u)
            # Ensure vertex n-1 has degree 1 by keeping it connected to one node, add edges among 0..n-2
            p = random.uniform(0.1, 0.7)
            for u in range(n - 1):
                for v in range(u + 1, n - 1):
                    if random.random() < p:
                        adj[u].add(v)
                        adj[v].add(u)
            rad, md = radius_and_min_deg(adj, n)
            if md == 0:
                continue
            # Quick check: if 2 * rad / md > n, impossible; only compute tree if 2*rad/md > 4
            if 2 * rad / md > 5:
                tree = largest_induced_tree(adj, n)
                if tree < 2 * rad / md - 1e-9:
                    print(f"FOUND COUNTEREXAMPLE Conj 84! n={n}, rad={rad}, md={md}, tree={tree}, rhs={2*rad/md}")
                    print("Edges:", [(u, v) for u in range(n) for v in adj[u] if u < v])
                    return
    print("No counterexample found for Conj 84 in random search.")

if __name__ == "__main__":
    random.seed(42)
    search_conj84()
