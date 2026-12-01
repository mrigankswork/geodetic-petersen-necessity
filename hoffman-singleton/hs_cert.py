# Theorem HS, steps 0-4, in ONE file (no imports of other project files). Every UNSAT step: CaDiCaL writes an LRAT proof, checked by lrat-check and by cake_lpr.
# Environment: CADICAL, LRAT_CHECK, CAKE_LPR = programs; GUARD = optional memory-watchdog wrapper; WORK = scratch folder; DRY=1 = only build and check, no solver.
import sys, os, subprocess, time, hashlib, itertools
comb = itertools.combinations
def need(ok, what):                                                              # used instead of 'assert', which python3 -O would skip
    if not ok: print('FAILED:', what, flush=True); sys.exit(1)

# ---------- 1. the graph (Robertson's pentagons and pentagrams)
n, k = 50, 7
adj = [set() for _ in range(n)]
def join(a, b): adj[a].add(b); adj[b].add(a)
for h in range(5):
    for j in range(5):
        join(5*h+j, 5*h+(j+1) % 5); join(25+5*h+j, 25+5*h+(j+2) % 5)
        for i in range(5): join(5*h+j, 25+5*i+(h*i+j) % 5)
need(all(len(a) == k for a in adj), 'degree')
need(all(len(adj[u] & adj[w]) == (0 if w in adj[u] else 1) for u, w in comb(range(n), 2)), 'srg')   # strongly regular (50,7,0,1); by Hoffman and Singleton this characterises HS

# ---------- 2, 3. variables and base clauses, for a graph of girth 5 and diameter 2
# H[s,u,a] "a is the T_s-parent of u"; PAR[e] parity of x_e; PHI[s,u] parity of d(s,u), s,u at distance 2; TV[s,e] "e in T_s" for e with both ends at distance 2 from s
class Enc: pass
def encode(n, adj):
    K = Enc(); K.nv = 0
    def new(): K.nv += 1; return K.nv
    def far(s, u): return u != s and u not in adj[s]
    def cn(u, w): return next(iter(adj[u] & adj[w]))
    K.E = [(u, w) for u in range(n) for w in sorted(adj[u]) if u < w]
    H = K.H = {(s, u, a): new() for s in range(n) for u in range(n) if far(s, u) for a in sorted(adj[u])}
    PAR = K.PAR = {e: new() for e in K.E}
    PHI = K.PHI = {(s, u): new() for s, u in comb(range(n), 2) if far(s, u)}
    TV = K.TV = {}
    BASE = K.BASE = []
    def phi(s, u): return PAR[min(s, u), max(s, u)] if u in adj[s] else PHI[min(s, u), max(s, u)]   # s != u; by (A), d(s,u) = x_su for adjacent s,u
    for s in range(n):
        for u in range(n):
            if not far(s, u): continue
            N = sorted(adj[u]); c = cn(s, u)
            BASE.append([H[s, u, a] for a in N])                                     # u has a parent in T_s ...
            BASE += [[-H[s, u, a], -H[s, u, b]] for a, b in comb(N, 2)]              # ... and only one
            BASE.append([-H[s, u, c], H[u, s, c]])                                   # parent c is a neighbour of s: the geodesic is s c u
            for a in N:
                if a == c: continue
                for b in sorted(adj[s]):                                             # parent a is not a neighbour of s: first vertex after s is the same towards u and towards a
                    BASE.append([-H[s, u, a], -H[a, s, b], H[u, s, b]])
                    BASE.append([-H[s, u, a], -H[u, s, b], H[a, s, b]])
    for s in range(n):
        for w, z in K.E:
            if s in (w, z): continue
            if far(s, w) and far(s, z):                                              # TV = "w is the parent of z or z the parent of w", never both
                t = TV[s, w, z] = new(); a, b = H[s, w, z], H[s, z, w]
                BASE += [[-a, -b], [-a, t], [-b, t], [a, b, -t]]
            elif far(s, z): t = H[s, z, w]                                           # w in N(s): by (A) its parent is s, so wz in T_s iff w is the parent of z
            else: t = H[s, w, z]
            vs = [PAR[w, z], phi(s, w), phi(s, z)]                                   # (P): wz in T_s iff x_wz + d(s,w) + d(s,z) is even
            for bits in itertools.product((0, 1), repeat=3):
                BASE.append([(-v if x else v) for v, x in zip(vs, bits)] + [t if sum(bits) % 2 == 0 else -t])
    return K
K = encode(n, adj); H, PAR, PHI, TV, BASE, E, NV = K.H, K.PAR, K.PHI, K.TV, K.BASE, K.E, K.nv   # no variables are created after this line
def cn(u, w): return next(iter(adj[u] & adj[w]))
def far(s, u): return u != s and u not in adj[s]
def good(a, b, c): return H[a, c, b]                                             # turn a b c is good: a b c is a geodesic. BASE contains good(a,b,c) -> good(c,b,a) both ways

# ---------- 4. automorphisms (found by backtracking, then verified edge by edge)
def extend(m):
    m = dict(m); used = set(m.values()); best = None
    for x in range(n):
        if x in m: continue
        im = [adj[m[y]] for y in adj[x] if y in m]
        if not im: continue
        C = {c for c in set.intersection(*im) - used if all((y in adj[x]) == (m[y] in adj[c]) for y in m)}
        if best is None or len(C) < len(best[1]): best = (x, C)
        if len(C) <= 1: break
    if best is None: return m
    for c in sorted(best[1]):
        r = extend({**m, best[0]: c})
        if r: return r
    return None
def is_aut(g): return sorted(g) == list(range(n)) == sorted(g.values()) and all(g[b] in adj[g[a]] for a in range(n) for b in adj[a])
N0 = sorted(adj[0]); u0 = N0[0]; M0 = N0[1:]
gT, gC, gS = extend({0: 0, **dict(zip(N0, [N0[1], N0[0]] + N0[2:]))}), extend({0: 0, **dict(zip(N0, N0[1:] + N0[:1]))}), extend({0: u0, u0: 0})
need(is_aut(gT) and is_aut(gC) and is_aut(gS), 'automorphisms')
need(gT[0] == gC[0] == 0 and [gT[x] for x in N0] == [N0[1], N0[0]] + N0[2:] and [gC[x] for x in N0] == N0[1:] + N0[:1], 'action')   # the stabiliser of 0 induces S_7 on N(0)
def orbit(x, gens, act):
    S, fr = {x}, [x]
    while fr:
        y = fr.pop()
        for g in gens:
            z = act(g, y)
            if z not in S: S.add(z); fr.append(z)
    return S
need(len(orbit(0, [gT, gC, gS], lambda g, x: g[x])) == n, 'transitive')          # vertex-transitive; together: transitive on directed edges
INV = {v: key for key, v in H.items()}
LAB = {**{v: ('p',) + e for e, v in PAR.items()}, **{v: ('f',) + e for e, v in PHI.items()}, **{v: ('t',) + e for e, v in TV.items()}}
def mapvar(g, v):
    if v in INV: return H[tuple(g[x] for x in INV[v])]
    L = LAB[v]
    if L[0] == 't': return TV[(g[L[1]],) + tuple(sorted((g[L[2]], g[L[3]])))]
    return (PAR if L[0] == 'p' else PHI)[tuple(sorted((g[L[1]], g[L[2]])))]
def mapcl(g, c): return tuple(sorted(mapvar(g, abs(l)) * (1 if l > 0 else -1) for l in c))
def invariant(F, gens=(gT, gC, gS)):
    S = {tuple(sorted(c)) for c in F}
    for g in gens:
        mv = [0] + [mapvar(g, v) for v in range(1, NV+1)]
        if {tuple(sorted(mv[l] if l > 0 else -mv[-l] for l in c)) for c in S} != S: return False
    return True

# ---------- 5. boundary clauses BL of a directed edge v -> u (implied by BASE: step 0)
def first(w, v, u):                                                              # literal "the geodesic from v to w starts with u"; True / False when constant
    if w == u: return True
    if w == v or w in adj[v]: return False
    return H[w, v, u]
def child(u, z, w):                                                              # literal "the T_u-parent of z is w"
    if z == u: return False
    if z in adj[u]: return w == u
    return H[u, z, w]
def clause(pos, neg):                                                            # disjunction with constants removed; None if it is constantly true
    if any(x is True for x in pos) or any(x is False for x in neg): return None   # 'is', because the variable number 1 equals True in Python
    return [x for x in pos if x is not False] + [-x for x in neg if x is not True]
def bl(u, v):
    out = []
    for w in range(n):
        for z in sorted(adj[w]): out.append(clause([first(z, v, u), first(z, u, v), child(u, z, w)], [first(w, v, u)]))
    for z in range(n):
        for x, y in comb(sorted(adj[z]), 2): out.append(clause([first(z, v, u), first(z, u, v)], [first(x, v, u), first(y, v, u)]))
    return [c for c in out if c is not None]

# ---------- 6. lemma clauses
BL = [c for u in range(n) for v in sorted(adj[u]) for c in bl(u, v)]
L1, L2b, L3, L4 = [], [], [], []
for u in range(n):
    for v in sorted(adj[u]):
        O = sorted(adj[u]-{v})
        L1.append([good(v, u, x) for x in O])                                                                              # step 1: gamma_u(v) >= 1, and
        L1 += [[-good(v, u, x) for x in t3] + [good(v, u, y)] for t3 in comb(O, 3) for y in O if y not in t3]               # gamma_u(v) >= 3 -> gamma_u(v) = 6
        L2b += [[-good(v, u, x) for x in t3] + [good(u, v, y)] for t3 in comb(O, 3) for y in sorted(adj[v]-{u})]            # step 2-univ (with L1): gamma_u(v) >= 3 -> gamma_v(u) = 6
        L4 += [[-good(v, u, a), -good(v, u, b), good(v, u, c)] for a, b in comb(O, 2) for c in O if c not in (a, b)]        # step 3: gamma_u(v) >= 2 -> gamma_u(v) = 6
    for a, b in itertools.permutations(sorted(adj[u]), 2):                                                                 # step 2: a good pair {a,b} has a universal member
        L3 += [[-good(a, u, b), good(a, u, x), good(b, u, y)] for x in sorted(adj[u]-{a, b}) for y in sorted(adj[u]-{a, b})]

# ---------- 7. the 15 types: all graphs on 7 vertices with degrees in {1,2,6}, up to isomorphism, except K7
def path(vs): return [frozenset(p) for p in zip(vs, vs[1:])]
def parts(*ps):                                                                  # disjoint union of paths (m) and cycles (-m)
    e, i = [], 0
    for m in ps:
        vs = list(range(i, i+abs(m))); e += path(vs) + ([frozenset((vs[-1], vs[0]))] if m < 0 else []); i += abs(m)
    need(i == 7, 'parts')
    return frozenset(e)
TYPES = {'P7': parts(7), 'C7': parts(-7), 'P5P2': parts(5, 2), 'C5P2': parts(-5, 2), 'P4P3': parts(4, 3), 'P4C3': parts(4, -3), 'C4P3': parts(-4, 3), 'C4C3': parts(-4, -3),
         'P3P2P2': parts(3, 2, 2), 'C3P2P2': parts(-3, 2, 2)}
for m in range(4): TYPES['star+%d' % m] = frozenset([frozenset((0, i)) for i in range(1, 7)] + [frozenset((2*i+1, 2*i+2)) for i in range(m)])   # K1 v (m K2 + (6-2m) K1)
TYPES['K2v5'] = frozenset([frozenset((0, 1))] + [frozenset((a, i)) for a in (0, 1) for i in range(2, 7)])                                     # K2 v 5K1
def check_types():                                                               # exhaustive: every labelled graph with degrees in {1,2,6} is K7 or a relabelling of one type
    PR = list(comb(range(7), 2)); ALL = set()
    def rec(i, e, d):
        if i == len(PR):
            if all(x in (1, 2, 6) for x in d): ALL.add(frozenset(e))
            return
        a, b = PR[i]
        if i and PR[i-1][0] != a and d[PR[i-1][0]] not in (1, 2, 6): return
        rec(i+1, e, d)
        d[a] += 1; d[b] += 1; rec(i+1, e + [frozenset((a, b))], d); d[a] -= 1; d[b] -= 1
    rec(0, [], [0]*7); left = ALL - {frozenset(map(frozenset, PR))}
    for nm, e in TYPES.items():
        orb = {frozenset(frozenset(p[x] for x in q) for q in e) for p in itertools.permutations(range(7))}
        need(orb <= left, nm)                                                    # occurs, and is not isomorphic to an earlier type
        left -= orb
    need(not left and len(TYPES) == 15, 'types')
def type_units(nm): return [[good(N0[a], 0, N0[b]) if frozenset((a, b)) in TYPES[nm] else -good(N0[a], 0, N0[b])] for a, b in comb(range(7), 2)]   # Gamma_0 is exactly this graph

# ---------- 8. solver and checkers
WORK = os.environ.get('WORK', '/tmp/hscert'); os.makedirs(WORK, exist_ok=True)
CAD, LC, CK = os.environ.get('CADICAL', 'cadical'), os.environ.get('LRAT_CHECK', 'lrat-check'), os.environ.get('CAKE_LPR', 'cake_lpr')
GUARD, DRY, DONE = os.environ.get('GUARD'), os.environ.get('DRY'), []
def run(cmd):                                                                    # output, exit code, sampled peak memory
    if not GUARD:
        p = subprocess.run(cmd, capture_output=True, text=True)
        return p.stdout, p.returncode, 0
    log = WORK + '/out.txt'
    if os.path.exists(log): os.remove(log)
    g = subprocess.run([GUARD, '2500', '300', log, '--'] + cmd, capture_output=True, text=True).stdout
    with open(log) as f: return f.read(), int(g.split('exit=')[1].split()[0]), int(g.split('peak_rss=')[1].split('MB')[0])
def step(name, *families):
    L = [c for F in families for c in F]; text = 'p cnf %d %d\n' % (NV, len(L)) + ''.join(' '.join(map(str, c)) + ' 0\n' for c in L); sha = hashlib.sha256(text.encode()).hexdigest()[:16]
    if DRY: print('%-10s clauses %d  cnf sha256 %s' % (name, len(L), sha), flush=True); DONE.append(name); return
    cnf, prf = WORK + '/x.cnf', WORK + '/x.lrat'
    for p in (cnf, prf):
        if os.path.exists(p): os.remove(p)
    with open(cnf, 'w') as f: f.write(text)
    t0 = time.time(); a, r0, m0 = run([CAD, '-q', '--lrat', '--no-binary', cnf, prf]); t1 = time.time()
    need('s UNSATISFIABLE' in a and r0 == 20 and os.path.exists(prf), (name, r0, a[:80]))
    b, r1, m1 = run([LC, cnf, prf]); c, r2, m2 = run([CK, '--CML_HEAP_SIZE=1700', '--CML_STACK_SIZE=300', cnf, prf])
    ok1, ok2 = 'VERIFIED' in b and 'NOT VERIFIED' not in b and r1 == 0, 's VERIFIED UNSAT' in c and r2 == 0
    print('%-10s solve %.0fs proof %.0fMB | lrat-check %s | cake_lpr %s | check %.0fs | sampled peak %d MB | cnf sha256 %s' % (name, t1-t0, os.path.getsize(prf)/1e6, ok1, ok2, time.time()-t1, max(m0, m1, m2), sha), flush=True)
    os.remove(prf); os.remove(cnf)
    need(ok1 and ok2, name)
    DONE.append(name)

# ---------- 9. the chain
if __name__ == '__main__':
    check_types(); print('15 types + K7: complete, pairwise non-isomorphic')
    for nm, F in (('BASE', BASE), ('BL', BL), ('L1', L1), ('L2b', L2b), ('L3', L3), ('L4', L4)):
        need(invariant(F), nm)
    print('BASE, BL, L1, L2b, L3, L4 are invariant under the three verified generators', flush=True)
    true = set(PAR.values()) | {H[s, u, cn(s, u)] for s, u, a in H}                                                         # control: all x_e = 1 (HS itself) satisfies everything
    need(all(any((l > 0) == (abs(l) in true) for l in c) for F in (BASE, BL, L1, L2b, L3, L4) for c in F), 'control')
    print('control: the model of HS itself (all lengths 1) satisfies every clause', flush=True)
    B0 = {tuple(sorted(c)) for c in bl(u0, 0)}
    g6 = [extend({0: 0, u0: u0, **dict(zip(M0, p))}) for p in ([M0[1], M0[0]] + M0[2:], M0[1:] + M0[:1])]
    need(all(is_aut(g) and g[0] == 0 and g[u0] == u0 for g in g6) and invariant(BASE, g6), 'stabiliser of the directed edge')
    left, reps = set(B0), []
    while left: reps.append(min(left)); left -= orbit(reps[-1], g6, mapcl)
    print('BL clauses of one directed edge: %d, orbits: %d' % (len(B0), len(reps)), flush=True)
    for i, c in enumerate(reps): step('0-BL%d' % i, BASE, [[-l] for l in c])
    X = sorted(adj[u0]-{0}); pat = lambda g: [[good(0, u0, x)] for x in X[:g]] + [[-good(0, u0, x)] for x in X[g:]]          # gamma_{u0}(0) = g
    for g in (0, 3, 4, 5): step('1-gamma%d' % g, BASE, BL, pat(g))
    step('2-univ', BASE, BL, L1, pat(6), [[-good(u0, 0, y) for y in M0]])                                                  # gamma_{u0}(0) = 6 and some turn u0 0 y bad
    for nm in TYPES:
        if nm not in ('star+0', 'K2v5'): step('2-' + nm, BASE, BL, L1, type_units(nm))
    step('3-K2v5', BASE, BL, L1, L2b, L3, type_units('K2v5'))
    step('4-star', BASE, BL, L1, L2b, L3, L4, type_units('star+0'))
    need(len(DONE) == 28, 'number of steps')
    print('dry run: 28 CNFs built, nothing was solved' if DRY else 'ALL 28 STEPS VERIFIED')
