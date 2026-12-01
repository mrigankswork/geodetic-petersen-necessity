# Control (not part of the proof): the encoder of hs_cert.py on the Petersen graph. (a) number of solutions on the variables H; (b) every geodetic subdivision with lengths 1..3, found by BFS, satisfies all clauses.
import itertools, os, subprocess, collections
import hs_cert as C
V = list(itertools.combinations(range(5), 2)); n = 10; adj = [{j for j in range(n) if not set(V[i]) & set(V[j])} for i in range(n)]
K = C.encode(n, adj); cl = [list(c) for c in K.BASE]; hs = sorted(K.H.values()); cnt = 0; f = os.environ.get('WORK', '/tmp') + '/pet.cnf'
while True:
    open(f, 'w').write('p cnf %d %d\n' % (K.nv, len(cl)) + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
    out = subprocess.run([C.CAD, '-q', f], capture_output=True, text=True).stdout
    if 's UNSATISFIABLE' in out: break
    C.need('s SATISFIABLE' in out, 'solver')
    m = {int(x) for l in out.splitlines() if l.startswith('v ') for x in l.split()[1:]}
    cl.append([-v if v in m else v for v in hs]); cnt += 1
os.remove(f); print('(a) solutions on the variables H:', cnt, flush=True)
def geodetic(x):                         # x: lengths; full BFS on the subdivided graph; returns (branch distances, branch parents) or None if not geodetic
    G = collections.defaultdict(list); N = n
    def e(a, b): G[a].append(b); G[b].append(a)
    for (a, b), L in x.items():
        p = [a] + list(range(N, N+L-1)) + [b]; N += L-1
        for q, r in zip(p, p[1:]): e(q, r)
    D, par = {}, {}
    for s in range(N):
        d, pre = {s: 0}, {}; Q = [s]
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
good = bad = nonuni = 0; pats = set(); E = K.E
# in a geodetic subdivision all 5-cycles of the Petersen graph have odd length (proved), and they span its cycle space, so the even segments form an edge cut: one of 512 cuts; the odd segments are 1 or 3, the even ones 2
for mask in range(512):
  cut = [(mask >> a & 1) != (mask >> b & 1) for a, b in E]
  for bits in itertools.product((1, 3), repeat=15-sum(cut)):
    it = iter(bits); x = {e: 2 if c else next(it) for e, c in zip(E, cut)}; L = tuple(x.values())
    r = geodetic(x)
    if r is None: bad += 1; continue
    D, par = r; true = {v for (s, u, a), v in K.H.items() if par[s, u] == a} | {v for e, v in K.PAR.items() if x[e] % 2} | {v for q, v in K.PHI.items() if D[q] % 2}
    true |= {v for (s, w, z), v in K.TV.items() if par[s, w] == z or par[s, z] == w}
    C.need(all(any((l > 0) == (abs(l) in true) for l in c) for c in K.BASE), ('clause violated', L)); good += 1; nonuni += len(set(L)) > 1; pats.add(frozenset(true & set(hs)))
print('(b) lengths 1..3 (even segments a cut): %d geodetic (non-uniform: %d), all clauses satisfied; %d not geodetic; H-patterns realised: %d' % (good, nonuni, bad, len(pats)))
