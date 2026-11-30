# Independent test of every numbered fact in proofs/count.md. The proof does not depend on it. Stdlib only, < 50 MB.
from itertools import combinations, product
from collections import deque
V=list(combinations(range(5),2)); E=[(i,j) for i,j in combinations(range(10),2) if not set(V[i])&set(V[j])]; K={frozenset(e):k for k,e in enumerate(E)}
N=[[j for j in range(10) if frozenset((i,j)) in K] for i in range(10)]
def ok(c,m):
    if not c: raise SystemExit('FAIL '+m)
def cyc(L):
    R=set()
    def go(p):
        if len(p)==L:
            if p[0] in N[p[-1]]: R.add(frozenset(K[frozenset((p[i],p[(i+1)%L]))] for i in range(L)))
            return
        for w in N[p[-1]]:
            if w>p[0] and w not in p: go(p+[w])
    for v in range(10): go([v])
    return R
C={L:cyc(L) for L in range(3,11)}; vs=lambda c:frozenset(v for k in c for v in E[k])
ok(not C[3] and not C[4] and len(C[5])==12,'girth, F1')
pairs={frozenset((vs(c),frozenset(range(10))-vs(c))) for c in C[5]}; ok(len(pairs)==6 and all(q in {vs(c) for c in C[5]} for p in pairs for q in p),'F1 pairs')
pairs=[tuple(p) for p in pairs]; M=[frozenset(k for k,(a,b) in enumerate(E) if (a in p[0])!=(b in p[0])) for p in pairs]
ok(all(len(m)==5 and len(vs(m))==10 for m in M) and all(sum(k in m for m in M)==2 for k in range(15)),'F1 matching, F2')
for L in C:
    for c in C[L]:
        h=[len(c&m) for m in M]; ok(all(x%2==0 for x in h),'F3 even')
        ok(sorted(h)==[0,2,2,2,2,2] if L==5 else (h==[2]*6 if L==6 else min(h)>=2),'F3 counts')
ok(all(len(m&n)==1 for m,n in combinations(M,2)),'F4')
idx=set()
for v in range(10):
    for u,w in combinations(N[v],2):
        t={K[frozenset((u,v))],K[frozenset((v,w))]}; Z=[c for c in C[5] if t<=c]; ok(len(Z)==2,'F5 two cycles')
        mn=[[len(c&m) for m in M].index(0) for c in Z]; ok(mn[0]!=mn[1],'F5 distinct'); idx|=set(mn)
        ok([len(t&M[k]) for k in range(6)]==[0 if k in mn else 1 for k in range(6)],'F5 one each')
ok(idx==set(range(6)),'F5 all indices')
Cy=[frozenset(k for k,e in enumerate(E) if not(set(e)&{y,*N[y]})) for y in range(10)]; ok(set(Cy)==C[6] and len(set(Cy))==10,'F6')
ok(all(len(Cy[a]&Cy[b])==2 for a,b in combinations(range(10),2)) and all(len(c)==6 for c in Cy),'F7')
def sub(x):
    adj=[[] for _ in range(10)]
    for (u,v),l in zip(E,x):
        p=u
        for _ in range(l-1): adj.append([p]); adj[p].append(len(adj)-1); p=len(adj)-1
        adj[p].append(v); adj[v].append(p)
    return adj
def gd(adj):
    D=0
    for s in range(len(adj)):
        d={s:0}; c={s:1}; q=deque([s])
        while q:
            a=q.popleft()
            for w in adj[a]:
                if w not in d: d[w]=d[a]+1; c[w]=c[a]; q.append(w)
                elif d[w]==d[a]+1: c[w]+=c[a]
        if max(c.values())>1: return None
        D=max(D,max(d.values()))
    return D
n={}
for a in product(range(5),repeat=6):
    if sum(a)<=4:
        x=tuple(1+sum(a[m] for m in range(6) if k in M[m]) for k in range(15)); ok(gd(sub(x))==2+sum(a),'sections 3, 4'); n.setdefault(sum(a),set()).add(x)
ok([len(n[s]) for s in range(5)]==[1,6,21,56,126],'section 5'); print('all facts of proofs/count.md verified; counts',[len(n[s]) for s in range(5)])
