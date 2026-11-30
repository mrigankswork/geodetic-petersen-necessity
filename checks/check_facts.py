# finite facts about the Petersen graph used in proofs/necessity.md and proofs/count.md. Stdlib only; exits non-zero on failure.
from itertools import combinations
from fractions import Fraction
E=[(i,(i+1)%5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]+[(i,5+i) for i in range(5)]
I={}; [I.update({(a,b):k,(b,a):k}) for k,(a,b) in enumerate(E)]
N=[[w for w in range(10) if (v,w) in I] for v in range(10)]
def need(c,m):
    if not c: raise SystemExit('FAIL '+m)
need(all(len(n)==3 for n in N) and all(len(set(N[u])&set(N[w]))==(0 if w in N[u] else 1) for u,w in combinations(range(10),2)),'Petersen')
M=[m for m in combinations(range(15),5) if len({v for k in m for v in E[k]})==10]; need(len(M)==6 and all(sum(k in m for m in M)==2 for k in range(15)),'matchings')
def paths(u,w):
    st=[(u,)]; 
    while st:
        p=st.pop()
        if p[-1]==w: yield p; continue
        st+=[p+(z,) for z in N[p[-1]] if z not in p]
ed=lambda p:[I[a,b] for a,b in zip(p,p[1:])]; hit=lambda es:[sum(k in m for k in es) for m in M]
cyc={}
for u in range(10):
    for w in N[u]:
        for p in paths(u,w):
            if len(p)>2: c=frozenset(ed(p)+[I[u,w]]); cyc.setdefault(len(c),set()).add(c)
need({L:len(c) for L,c in cyc.items()}=={5:12,6:10,8:15,9:20},'cycles')
need(all(sorted(hit(c))==[0,2,2,2,2,2] for c in cyc[5]) and all(hit(c)==[2]*6 for c in cyc[6]),'5- and 6-cycle hits')
need(all(sum(hit(c)[m]==0 for c in cyc[5])==2 for m in range(6)),'every matching missed by two 5-cycles')
prs=set()
need(all(min(hit(c))>=2 for L in(6,8,9) for c in cyc[L]),'long cycles meet every matching twice')
for v in range(10):
    for u,w in combinations(N[v],2):
        t=hit(ed((u,v,w)))
        for p in paths(u,w):
            if p!=(u,v,w): need(len(p)>=4 and all(x>=y for x,y in zip(hit(ed(p)),t)),'turn is strictly shorter')
        two=[hit(c).index(0) for c in cyc[5] if {I[u,v],I[v,w]}<=c]; need(len(two)==2 and two[0]!=two[1],'two 5-cycles per turn, missing different matchings'); prs.add(frozenset(two))
def rank(R):
    R=[[Fraction(a) for a in r] for r in R]; k=0
    for c in range(len(R[0])):
        p=next((i for i in range(k,len(R)) if R[i][c]),None)
        if p is None: continue
        R[k],R[p]=R[p],R[k]
        for i in range(len(R)):
            if i!=k and R[i][c]: q=R[i][c]/R[k][c]; R[i]=[a-q*b for a,b in zip(R[i],R[k])]
        k+=1
    return k
need(rank([[int(k in m) for m in M] for k in range(15)])==6,'rank 6'); H=[[int(k in c) for k in range(15)] for c in cyc[6]]
need(rank([[a-b for a,b in zip(r,H[0])] for r in H[1:]])==9,'rank 9')
V=lambda c:{v for k in c for v in E[k]}; cen=lambda c:next(v for v in range(10) if not({v,*N[v]}&V(c)))
for c in cyc[6]:
    link=set()
    for e,f in combinations(c,2):
        if all(b not in N[a] and a!=b for a in E[e] for b in E[f]):
            o=[d for d in cyc[6] if d!=c and e in d and f in d]; need(len(o)==1,'one other 6-cycle'); link.add(cen(o[0]))
    need(link==set(N[cen(c)]),'links are the neighbours of the centre')
need(len(prs)==15,'all pairs occur')
print('all finite facts verified')
