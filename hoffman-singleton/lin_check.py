# Control for section 5 of PROOF-HS.md (not part of the proof): connectivity of R(u,v), the two identities, and the old rank computation, on explicit data.
import itertools, random
import hs_cert as C
n, adj, cn = C.n, C.adj, C.cn
random.seed(7); X = {e: random.randint(1, 10**6) for e in C.E}
x = lambda a, b: X[min(a, b), max(a, b)]
d2 = lambda a, b: x(a, cn(a, b)) + x(cn(a, b), b)
for u in range(n):
    for v in adj[u]:
        R = {w for w in range(n) if C.far(u, w) and C.far(v, w)}; assert len(R) == 36 and all(len(adj[w] & R) == 5 for w in R)
        s = {min(R)}; f = list(s)
        while f:
            for y in (adj[f.pop()] & R) - s: s.add(y); f.append(y)
        assert s == R
cnt = 0
for p0 in range(n):
    for p1 in adj[p0]:
        for p2 in adj[p1]-{p0}:
            for p3 in adj[p2]-{p1}:
                p = [p0, p1, p2, p3, cn(p3, p0)]; assert len(set(p)) == 5; cnt += 1
                g = lambda i: d2(p[i], p[(i+3) % 5]) - d2(p[(i+1) % 5], p[(i+3) % 5])          # g(p_i -> p_{i+1}) read off at the opposite vertex
                assert x(p2, p3) - x(p[4], p0) == g(2) + g(4)                                  # identity (5.2), valid for arbitrary lengths
print('R(u,v): 36 vertices, 5-regular, connected, for all 350 directed edges; identity (5.2) holds on all', cnt, 'labelled 5-cycles (random lengths)')
# old rank computation, rebuilt: g equal at both ends of every edge of R(u,v)
EI = {e: i for i, e in enumerate(C.E)}; P_ = 1000003; basis = {}; rows = 0
for u, v in C.E:
    R = [w for w in range(n) if C.far(u, w) and C.far(v, w)]
    for w in R:
        for z in adj[w]:
            if z in R and w < z:
                r = {}
                for a, b, sg in ((u, w, 1), (v, w, -1), (u, z, -1), (v, z, 1)):
                    c = cn(a, b)
                    for e in ((min(a, c), max(a, c)), (min(b, c), max(b, c))): r[EI[e]] = r.get(EI[e], 0) + sg
                rows += 1; r = {i: q % P_ for i, q in r.items() if q % P_}
                while r:
                    i = min(r)
                    if i not in basis: inv = pow(r[i], -1, P_); basis[i] = {j: q*inv % P_ for j, q in r.items()}; break
                    q = r[i]
                    for j, t in basis[i].items():
                        r[j] = (r.get(j, 0) - q*t) % P_
                        if not r[j]: del r[j]
print('rank of the', rows, 'equations modulo', P_, '=', len(basis), 'of 175 unknowns')
