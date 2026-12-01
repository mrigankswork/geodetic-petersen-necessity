# Control 2 for PROOF-57.md: steps 1-5 on geodetic graphs that DO contain anti edges (odd cycles and cacti of odd cycles with arbitrary branch vertices,
# random 2-connected graphs), where the first control is vacuous. Also: a U-W edge f != e always has e as an anti edge of f.
import random, collections, itertools, sys
src = open(__file__.replace('lemma_check2', 'lemma_check')).read().split("V = list(itertools.combinations(range(5), 2))")[0]
exec(src)
def anti_dual(n, adj, x):
    D, par = bfs(n, x); X = dict(x); X.update({(b, a): L for (a, b), L in x.items()}); t = 0
    cls = lambda u, v, s: 'U' if D[s, v] == D[s, u]+X[u, v] else 'W' if D[s, u] == D[s, v]+X[u, v] else 'M'
    for (u, v) in X:
        for (w, z) in X:
            if {u, v} == {w, z}: continue
            if cls(u, v, w) == 'U' and cls(u, v, z) == 'W':
                need(len({u, v, w, z}) == 4, 'disjoint'); need(cls(w, z, u) == 'M' == cls(w, z, v), 'ends in M_f')
                need(par[w, v] == u and par[z, u] == v, 'e anti for f'); t += 1
    return t
def run(n, x):
    adj = [set() for _ in range(n)]
    for a, b in x: adj[a].add(b); adj[b].add(a)
    r = bfs(n, x)
    if not r or any(r[0][e] != L for e, L in x.items()): return 0
    check(n, adj, x, False); return 1 + (1 << 20)*(anti_dual(n, adj, x) > 0)
random.seed(57); tot = wa = 0
def rec(r):
    global tot, wa
    tot += r & 1; wa += r >> 20
for m in (3, 4, 5, 6, 7):
    for _ in range(1500): rec(run(m, {(i, (i+1) % m): random.randint(1, 5) for i in range(m)}))
print('odd cycles: %d geodetic, %d with a U-W edge (dual anti edge)' % (tot, wa), dict(C)); C.clear(); tot = wa = 0
for _ in range(3000):                                    # two cycles sharing a vertex
    m, l = random.randint(3, 6), random.randint(3, 6); x = {(i, (i+1) % m): random.randint(1, 5) for i in range(m)}
    cyc = [0]+list(range(m, m+l-1)); x.update({(cyc[i], cyc[(i+1) % l]): random.randint(1, 5) for i in range(l)}); rec(run(m+l-1, x))
print('two cycles: %d geodetic, %d with a U-W edge' % (tot, wa), dict(C)); C.clear(); tot = wa = 0
for _ in range(60000):                                   # random graphs on 4-6 vertices
    n = random.randint(4, 6); P = list(itertools.combinations(range(n), 2)); Es = random.sample(P, random.randint(n, min(len(P), n+3)))
    x = {e: random.randint(1, 4) for e in Es}; 
    seen = {0}; ch = True
    while ch:
        ch = False
        for a, b in Es:
            if (a in seen) != (b in seen): seen |= {a, b}; ch = True
    if len(seen) == n: rec(run(n, x))
print('random graphs: %d geodetic with geodesic segments, %d with a U-W edge' % (tot, wa), dict(C)); C.clear()
# mutants: the checker must be able to fail: corrupt one distance or one parent of a good example
bad = 0; base = {(0, 1): 1, (1, 2): 2, (2, 3): 4, (3, 0): 2}; adj = [{1, 3}, {0, 2}, {1, 3}, {2, 0}]; orig = bfs
for key in [(s, u) for s in range(4) for u in range(4) if s != u]:
    for what in ('D', 'par'):
        def mutant(n, x):
            D, par = orig(n, x)
            if what == 'D': D[key] += 1
            else: par[key] = next(q for q in range(4) if q not in (key[1], par[key]))
            return D, par
        globals()['bfs'] = mutant
        try: check(4, adj, base, False)
        except SystemExit: bad += 1
        except KeyError: bad += 1
globals()['bfs'] = orig
print('mutants caught: %d of 24' % bad)
