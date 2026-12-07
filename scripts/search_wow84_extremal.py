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

def graph_metrics(adj, n):
    eccs = []
    for u in range(n):
        d = bfs_dist(adj, u, n)
        if any(x == -1 for x in d):
            return None
        eccs.append(max(d))
    rad = min(eccs)
    diam = max(eccs)
    min_deg = min(len(adj[u]) for u in range(n))
    return rad, diam, min_deg

def largest_induced_tree(adj, n):
    # Branch and bound / exact search for largest induced tree
    best = 1
    # Check from largest to smallest if n <= 16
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

def greedy_lower_bound_tree(adj, n):
    # Fast heuristic: start from each vertex, greedily add neighbors that create no cycle with current set
    best = 1
    for s in range(n):
        cur = {s}
        changed = True
        while changed:
            changed = False
            cands = []
            for u in range(n):
                if u in cur:
                    continue
                deg_in = sum(1 for v in adj[u] if v in cur)
                if deg_in == 1:
                    cands.append(u)
            if cands:
                # prefer vertex with fewer total neighbors to avoid blocking future vertices
                cands.sort(key=lambda x: len(adj[x]))
                cur.add(cands[0])
                changed = True
        if len(cur) > best:
            best = len(cur)
    return best

def build_cycle_plus_chords_and_pendant(k, chords, pendant_at=0):
    n = k + 1
    adj = [set() for _ in range(n)]
    for i in range(k):
        j = (i + 1) % k
        adj[i].add(j)
        adj[j].add(i)
    for u, v in chords:
        adj[u].add(v)
        adj[v].add(u)
    adj[pendant_at].add(k)
    adj[k].add(pendant_at)
    return adj, n

def test_structured_families():
    print("=== Testing Structured Self-Centered / Low-Diam Families ===")
    # 1. Generalized Petersen GP(m, k) + pendant
    for m in range(5, 8):
        for k in range(1, (m + 1) // 2):
            n = 2 * m + 1
            adj = [set() for _ in range(n)]
            for i in range(m):
                adj[i].add((i + 1) % m)
                adj[(i + 1) % m].add(i)
                adj[i].add(m + i)
                adj[m + i].add(i)
                adj[m + i].add(m + ((i + k) % m))
                adj[m + ((i + k) % m)].add(m + i)
            adj[0].add(n - 1)
            adj[n - 1].add(0)
            rad, diam, md = graph_metrics(adj, n)
            lb = greedy_lower_bound_tree(adj, n)
            tree = largest_induced_tree(adj, n) if n <= 13 else lb
            print(f"GP({m},{k})+pendant (n={n}): rad={rad}, diam={diam}, md={md}, tree~={tree}, 2*rad={2*rad}")
            if tree < 2 * rad:
                print("  >>> POTENTIAL COUNTEREXAMPLE!")

    # 2. Hypercube Q_3 (n=8) + pendant, Q_3 with extra edges, C_6 x K_2 + pendant
    # Q_3 + pendant: n=9
    adj = [set() for _ in range(9)]
    for u in range(8):
        for b in range(3):
            v = u ^ (1 << b)
            adj[u].add(v)
            adj[v].add(u)
    adj[0].add(8)
    adj[8].add(0)
    rad, diam, md = graph_metrics(adj, 9)
    tree = largest_induced_tree(adj, 9)
    print(f"Q_3+pendant (n=9): rad={rad}, diam={diam}, md={md}, tree={tree}, 2*rad={2*rad}")

    # 3. C_6 + antipodal/non-antipodal chords + pendant (n=7)
    for r in range(6, 12, 2):
        # C_r + 1 chord + pendant
        for u in range(r):
            for v in range(u + 2, r):
                if u == 0 and v == r - 1: continue
                adj, n = build_cycle_plus_chords_and_pendant(r, [(u, v)], 0)
                rad, diam, md = graph_metrics(adj, n)
                if 2 * rad > diam + 1:
                    tree = largest_induced_tree(adj, n)
                    if tree < 2 * rad:
                        print(f"FOUND COUNTEREXAMPLE C_{r}+chord({u},{v})+pendant: rad={rad}, diam={diam}, tree={tree}")
                        return

def simulated_annealing_search():
    print("\n=== Simulated Annealing Search on n=8..13 (targeting rad>=3, diam<=2*rad-2, md=1) ===")
    random.seed(2026)
    for n in [8, 9, 10, 11, 12]:
        # Start with C_{n-1} + pendant (which achieves tree = 2*rad when n-1 is even)
        best_gap = 999
        for restart in range(30):
            adj = [set() for _ in range(n)]
            for i in range(n - 1):
                j = (i + 1) % (n - 1)
                adj[i].add(j)
                adj[j].add(i)
            adj[0].add(n - 1)
            adj[n - 1].add(0)
            for step in range(200):
                # Mutate: toggle random edge among 0..n-2
                u = random.randint(0, n - 2)
                v = random.randint(0, n - 2)
                if u == v: continue
                had = v in adj[u]
                if had:
                    adj[u].remove(v)
                    adj[v].remove(u)
                else:
                    adj[u].add(v)
                    adj[v].add(u)
                m = graph_metrics(adj, n)
                if m is None:
                    # revert
                    if had: adj[u].add(v); adj[v].add(u)
                    else: adj[u].remove(v); adj[v].remove(u)
                    continue
                rad, diam, md = m
                if rad >= 3 and md == 1 and diam <= 2 * rad - 2:
                    # promising! check greedy tree bound first, if <= 2*rad check exact
                    lb = greedy_lower_bound_tree(adj, n)
                    if lb <= 2 * rad:
                        exact_tree = largest_induced_tree(adj, n)
                        gap = exact_tree - 2 * rad
                        if gap < best_gap:
                            best_gap = gap
                        if gap < 0:
                            print(f"COUNTEREXAMPLE FOUND at n={n}! rad={rad}, diam={diam}, md={md}, tree={exact_tree} < 2*rad={2*rad}")
                            print("Edges:", [(a, b) for a in range(n) for b in adj[a] if a < b])
                            return
                # Keep mutation with some probability if rad >= 3
                if rad < 3 and random.random() < 0.8:
                    if had: adj[u].add(v); adj[v].add(u)
                    else: adj[u].remove(v); adj[v].remove(u)
        print(f"n={n}: best gap (tree - 2*rad) among rad>=3, diam<=2*rad-2 = {best_gap}")

if __name__ == "__main__":
    test_structured_families()
    simulated_annealing_search()
