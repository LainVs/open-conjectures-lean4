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
    rad = min(eccs)
    min_deg = min(len(adj[u]) for u in range(n))
    return rad, min_deg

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
            # check connected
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

def test_conj84_cycles_with_pendant():
    print("Testing Conj 84 on Cycle C_k + pendant edge (or path)...")
    # Cycle of length k, attach 1 pendant vertex at 0
    for k in range(3, 18):
        n = k + 1
        adj = [[] for _ in range(n)]
        for i in range(k):
            j = (i + 1) % k
            adj[i].append(j)
            adj[j].append(i)
        adj[0].append(k)
        adj[k].append(0)
        rad, min_deg = radius_and_min_deg(adj, n)
        tree = largest_induced_tree(adj, n)
        if tree < 2 * rad / min_deg:
            print(f"COUNTEREXAMPLE C_{k}+pendant: n={n}, rad={rad}, min_deg={min_deg}, tree={tree}, 2*rad/min_deg={2*rad/min_deg}")
        else:
            print(f"C_{k}+pendant: rad={rad}, min_deg={min_deg}, tree={tree}, rhs={2*rad/min_deg:.2f}")

def test_conj84_all_small_graphs(max_n=7):
    print(f"Exhaustive test of Conj 84 on connected graphs up to n={max_n}...")
    for n in range(2, max_n + 1):
        edges = list(itertools.combinations(range(n), 2))
        m = len(edges)
        for mask in range(1 << m):
            adj = [[] for _ in range(n)]
            for idx, (u, v) in enumerate(edges):
                if (mask >> idx) & 1:
                    adj[u].append(v)
                    adj[v].append(u)
            if not is_connected(adj, n):
                continue
            rad, min_deg = radius_and_min_deg(adj, n)
            if min_deg != 1:
                continue
            tree = largest_induced_tree(adj, n)
            if tree < 2 * rad:
                print(f"COUNTEREXAMPLE n={n}: rad={rad}, min_deg={min_deg}, tree={tree}, edges={[edges[i] for i in range(m) if (mask>>i)&1]}")
                return
    print("No counterexample for small graphs.")

if __name__ == "__main__":
    test_conj84_cycles_with_pendant()
    test_conj84_all_small_graphs(6)
