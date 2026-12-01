# Control for PROOF-57.md: every lemma that holds for all degrees is tested on explicit geodetic subdivisions
# (Petersen k=3: all 512 cuts with odd lengths 1,3 and even length 2; K4: all lengths 1..4; HS and Petersen uniform).
import itertools, collections
def bfs(n, x):
    """x: dict (a,b)->length. Returns D, par on branch vertices or None if not geodetic."""
    G = collections.defaultdict(list); N = n
    for (a, b), L in x.items():
        p = [a] + list(range(N, N+L-1)) + [b]; N += L-1
        for q, r in zip(p, p[1:]): G[q].append(r); G[r].append(q)
    D, par = {}, {}
    for s in range(N):
        d, pre, Q = {s: 0}, {}, [s]
        for q in Q:
            for r in G[q]:
                if r not in d: d[r] = d[q]+1; pre[r] = q; Q.append(r)
                elif d[r] == d[q]+1: return None
        if s < n:
            for u in range(n):
                D[s, u] = d[u]
                if u != s:
                    q = pre[u]
                    while q >= n: q = pre[q]
                    par[s, u] = q
    return D, par
C = collections.Counter()
def need(c, msg):
    if not c: raise SystemExit('LEMMA FAILS: %s' % (msg,))
def comps(S, nb):
    S = set(S); out = []
    while S:
        st = [S.pop()]; comp = set(st)
        while st:
            q = st.pop()
            for r in nb(q):
                if r in S: S.discard(r); comp.add(r); st.append(r)
        out.append(comp)
    return out
def check(n, adj, x, moore):
    r = bfs(n, x)
    if r is None: return False
    D, par = r; k = len(adj[0]); X = dict(x); X.update({(b, a): L for (a, b), L in x.items()})
    inT = lambda s, w, z: par.get((s, z)) == w or par.get((s, w)) == z
    for (a, b) in x: need(D[a, b] == X[a, b], 'A')          # segments are geodesics
    allgood = True; anyanti = False; anyempty = False; data = {}
    for (u, v) in X:
        U = {s for s in range(n) if D[s, v] == D[s, u]+X[u, v]}; W = {s for s in range(n) if D[s, u] == D[s, v]+X[u, v]}
        M = set(range(n))-U-W; h = {s: D[u, s]-D[v, s] for s in range(n)}
        need(not (U & W) and u in U and v in W, 'UW')
        need(all((s in U or s in W) == inT(s, u, v) for s in range(n)), 'U,W = {s: e in T_s}')
        need(len(comps(U, lambda q: adj[q])) == 1, 'U connected')
        for w in range(n):
            for z in adj[w]:
                if {w, z} == {u, v}: continue
                need((inT(w, u, v)+inT(z, u, v)+inT(u, w, z)+inT(v, w, z)) % 2 == 0, 'parity lemma (Q)'); C['Q'] += 1
                if w in U and z in M: need(par[u, z] == w and not inT(v, w, z), 'UM'); C['UM'] += 1
                if w in U and z in W:
                    need(not inT(u, w, z) and not inT(v, w, z), 'UW edge not in T_u,T_v'); C['UW edges'] += 1; anyanti = True
        lost = collections.defaultdict(set); anti = set()
        for z in M:
            need(sum(y in U for y in adj[z]) <= 1 and sum(y in W for y in adj[z]) <= 1, 'one nbr'); C['M'] += 1
            for w in adj[z]:
                if w in M:
                    need(inT(u, w, z) == inT(v, w, z), 'MM both or neither')
                    if not inT(u, w, z): need(h[w] == h[z], '(*)'); C['*'] += 1
                    elif (par.get((u, z)) == w) != (par.get((v, z)) == w): anti.add((w, z)); lost[z].add(w); need(h[w] != h[z], 'anti h'); anyanti = True
                    else: need(h[w] == h[z], 'same orientation h')
                else: lost[z].add(w)
            need(lost[z] <= {par[u, z], par[v, z]}, 'lost nbrs are T_u-, T_v-parents'); C['lost'] += 1
        Mc = comps(M, lambda q: [y for y in adj[q] if y in M and (q, y) not in anti])
        for c in Mc: need(len({h[s] for s in c}) == 1, 'h constant on components of M minus anti')
        if moore:
            for c in Mc: need(len(c) >= 1+(k-2)**2 if k >= 3 else True, 'component size'); C['comp'] += 1
        if not M: anyempty = True
        data[u, v] = (U, W, M, len(Mc), len(anti))
        for c in adj[u]:
            if c != v and c not in U: allgood = False
    C['all edges have connected M' if all(q[3] == 1 for q in data.values()) else 'some M disconnected'] += 1
    if not anyanti and not anyempty:                          # steps 5-8 apply
        C['no anti edges'] += 1
        for (u, v), (U, W, M, c, _) in data.items():
            need(not any(z in W and (w, z) != (u, v) for w in U for z in adj[w]), 'only e between U and W')
            Y = {z for z in M if adj[z] & U}; need(Y == {z for z in M if adj[z] & W}, 'gates')
            if moore:
                a, b = len(U), len(W); eU = sum(len(adj[w] & U) for w in U)//2; al, be = len(adj[u] & U), len(adj[v] & W)
                need(len(Y) == k*a-2*eU-1 and a*b-1 == len(Y)+al+be and a*(k-b) == 2*eU-al-be, 'count'); C['count'] += 1
    C['all good' if allgood else 'some bad turn'] += 1
    return True
V = list(itertools.combinations(range(5), 2)); Pa = [{j for j in range(10) if not set(V[i]) & set(V[j])} for i in range(10)]
E = [(a, b) for a in range(10) for b in Pa[a] if a < b]; g = 0
for mask in range(512):
    cut = [(mask >> a & 1) != (mask >> b & 1) for a, b in E]
    for bits in itertools.product((1, 3), repeat=15-sum(cut)):
        it = iter(bits); g += check(10, Pa, {e: 2 if c else next(it) for e, c in zip(E, cut)}, True)
print('Petersen: %d geodetic subdivisions, all lemmas hold' % g, dict(C)); C.clear()
K4 = [set(range(4))-{i} for i in range(4)]; E4 = list(itertools.combinations(range(4), 2)); g = 0
for L in itertools.product(range(1, 6), repeat=6):
    x = dict(zip(E4, L)); r = bfs(4, x)
    if r and all(r[0][e] == x[e] for e in E4): g += check(4, K4, x, False)
print('K4 (lengths 1..5): %d geodetic subdivisions, all lemmas hold' % g, dict(C)); C.clear()
HS = [set() for _ in range(50)]
P_ = lambda h, j: 5*h+j; Q_ = lambda i, j: 25+5*i+j
for h in range(5):
    for j in range(5):
        for a, b in ((P_(h, j), P_(h, (j+1) % 5)), (Q_(h, j), Q_(h, (j+2) % 5))): HS[a].add(b); HS[b].add(a)
        for i in range(5): a, b = P_(h, j), Q_(i, (h*i+j) % 5); HS[a].add(b); HS[b].add(a)
for L in (1, 3):
    need(check(50, HS, {(a, b): L for a in range(50) for b in HS[a] if a < b}, True), 'HS uniform')
print('HS uniform 1, 3: all lemmas hold', dict(C))
