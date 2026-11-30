# Independent recheck of the finite step (every geodesic between nodes has at most 2 segments), without certs.json. Stdlib only, exact Fractions.
import itertools, sys
from fractions import Fraction as F
V=list(itertools.combinations(range(5),2)); n=10                       # Petersen = Kneser graph K(5,2)
E=[(i,j) for i in range(n) for j in range(i+1,n) if not set(V[i])&set(V[j])]
EI={}
for k,(a,b) in enumerate(E): EI[a,b]=EI[b,a]=k
N=[[j for j in range(n) if (i,j) in EI] for i in range(n)]
assert len(E)==15 and all(len(x)==3 for x in N)
# all spanning trees (14-choose style: 9 of 15 edges), as root-free masks, then paths from each root
def paths(mask,s):
    P={s:()}; st=[s]
    while st:
        u=st.pop()
        for w in N[u]:
            k=EI[u,w]
            if mask>>k&1 and w not in P: P[w]=P[u]+(k,); st.append(w)
    return P
def spanning(mask): return len(paths(mask,0))==n
trees=[sum(1<<k for k in c) for c in itertools.combinations(range(15),9)]
trees=[m for m in trees if spanning(m)]
print('spanning trees of Petersen',len(trees))                              # known value 2000
star=[sum(1<<EI[s,w] for w in N[s]) for s in range(n)]
cand=[[m for m in trees if m&star[s]==star[s]] for s in range(n)]
print('trees per root',[len(c) for c in cand])
# cut space mod 2
cuts=set()
for S in range(1<<(n-1)):
    c=0
    for k,(a,b) in enumerate(E):
        if (S>>a&1)^(S>>b&1): c|=1<<k
    cuts.add(c)
assert len(cuts)==512
PT=[{m:paths(m,s) for m in cand[s]} for s in range(n)]
def ok(s,m,t,m2):
    if (m^m2) not in cuts: return False
    P=PT[s][m]; Q=PT[t][m2]
    if P[t]!=Q[s][::-1]: return False
    # every geodesic from s through t continues as the geodesic from t, and conversely
    for v in range(n):
        if P[v][:len(P[t])]==P[t] and t!=v and P[v]!=P[t]+Q[v]: return False
        if Q[v][:len(Q[s])]==Q[s] and s!=v and Q[v]!=Q[s]+P[v]: return False
    return True
comp={}
for s in range(n):
    for t in range(s+1,n):
        comp[s,t]={m:[m2 for m2 in cand[t] if ok(s,m,t,m2)] for m in cand[s]}
sols=[]
def rec(s,ch,dom):
    if s==n: sols.append(tuple(ch)); return
    for m in dom[s]:
        d2=list(dom); good=True
        for t in range(s+1,n):
            c=set(comp[s,t][m]); d2[t]=[x for x in dom[t] if x in c]
            if not d2[t]: good=False; break
        if good: rec(s+1,ch+[m],d2)
rec(0,[],[list(c) for c in cand])
print('consistent systems',len(sols))
def std(sol): return all(len(PT[s][sol[s]][t])<=2 for s in range(n) for t in range(n))
print('standard ones',sum(map(std,sols)))
# exact infeasibility: integers x>=1, strict triangle for non-tree segments (>=1), equalities (*)
def lin(P): 
    r=[0]*15
    for k in P: r[k]+=1
    return r
def system(sol):
    D=[[lin(PT[s][sol[s]][t]) for t in range(n)] for s in range(n)]
    ineq=[]; eq=[]
    for k in range(15): r=[0]*15; r[k]=1; ineq.append((r,1))
    for s in range(n):
        for k,(w,z) in enumerate(E):
            if not sol[s]>>k&1:
                for sg in(1,-1):
                    r=[sg*(a-b) for a,b in zip(D[s][w],D[s][z])]; r[k]+=1; ineq.append((r,1))
    for e,(u,v) in enumerate(E):
        for f,(w,z) in enumerate(E):
            if e!=f and not (sol[w]>>e&1 or sol[z]>>e&1 or sol[u]>>f&1 or sol[v]>>f&1):
                r=[a+b-c-d for a,b,c,d in zip(D[u][w],D[v][z],D[u][z],D[v][w])]
                if any(r): eq.append(r)
    return ineq,eq
def farkas(ineq,eq):
    """Find y>=0 (ineq), free z (eq) with y A + z B = 0 and y.b = 1  (b=1s): phase-1 exact simplex on the dual."""
    uniq=[]; seen=set()
    for r,b in ineq:
        if tuple(r) not in seen: seen.add(tuple(r)); uniq.append(r)
    es=[]; 
    for r in eq:
        if tuple(r) not in seen: seen.add(tuple(r)); es.append(r); es.append([-a for a in r])
    cols=[(r,1) for r in uniq]+[(r,0) for r in es]
    m=16; rows=[[F(c[0][i]) for c in cols]+[F(0)] for i in range(15)]+[[F(c[1]) for c in cols]+[F(1)]]
    nc=len(cols)
    T=[rows[i][:-1]+[F(int(i==j)) for j in range(m)]+[rows[i][-1]] for i in range(m)]
    obj=[-sum(T[i][j] for i in range(m)) for j in range(nc)]+[F(0)]*m+[-sum(T[i][-1] for i in range(m))]
    B=[nc+i for i in range(m)]
    while True:
        e=next((j for j in range(nc) if obj[j]<0),None)
        if e is None: break
        best=None
        for i in range(m):
            if T[i][e]>0:
                q=(T[i][-1]/T[i][e],B[i])
                if best is None or q<best[0]: best=(q,i)
        assert best; i=best[1]; p=T[i][e]; T[i]=[a/p for a in T[i]]
        for k in range(m):
            if k!=i and T[k][e]: q=T[k][e]; T[k]=[a-q*b for a,b in zip(T[k],T[i])]
        q=obj[e]; obj=[a-q*b for a,b in zip(obj,T[i])]; B[i]=e
    if obj[-1]!=0: return None
    y=[F(0)]*nc
    for i in range(m):
        if B[i]<nc: y[B[i]]=T[i][-1]
    assert all(v>=0 for v in y) and all(sum(v*c[0][i] for v,c in zip(y,cols))==0 for i in range(15)) and sum(v*c[1] for v,c in zip(y,cols))==1
    return y
res=[]
for sol in sols:
    i,e=system(sol); y=farkas(i,e); res.append((std(sol),y is not None))
print('non-standard systems refuted exactly:',sum(1 for s,r in res if not s and r),'of',sum(1 for s,_ in res if not s))
print('standard system refuted (must be False):',[r for s,r in res if s])

if not (len(sols)==19 and sum(map(std,sols))==1 and sum(1 for s,r in res if not s and r)==18 and [r for s,r in res if s]==[False]): raise SystemExit('FAIL')
