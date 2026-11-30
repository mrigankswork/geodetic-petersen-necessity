# Solver-free, stdlib-only verifier. (1) re-enumerates all consistent tree systems; (2) checks exactly one is standard;
# (3) checks that every other one has a valid integer infeasibility certificate in data/certs.json.
import json, itertools
D=json.load(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'certs.json'))); ed=[tuple(e) for e in D['edges']]
nb={v:set() for v in range(10)}
for u,v in ed: nb[u].add(v); nb[v].add(u)
assert len(ed)==15 and all(len(nb[v])==3 for v in nb)
for u,v in itertools.combinations(range(10),2): assert len(nb[u]&nb[v])==(0 if v in nb[u] else 1)   # srg(10,3,0,1) = Petersen
def tree_paths(s,T):
    P={s:(s,)}; todo=[s]
    while todo:
        p=todo.pop()
        for q in nb[p]:
            if tuple(sorted((p,q))) in T:
                if q in P:
                    if len(P[p])<2 or P[p][-2]!=q: return None
                else: P[q]=P[p]+(q,); todo.append(q)
    return P if len(P)==10 else None
trees=[frozenset(T) for T in itertools.combinations(ed,9)]; PT={s:[(T,tree_paths(s,T)) for T in trees if all(tuple(sorted((s,w))) in T for w in nb[s])] for s in range(10)}
PT={s:[(T,P) for T,P in L if P] for s,L in PT.items()}; print('spanning trees containing the star:',{len(L) for L in PT.values()})
cuts=set()                                   # cut space mod 2, listed explicitly as edge sets (2^9 vertex bipartitions)
for mask in range(512): cuts.add(frozenset(e for e in ed if (mask>>e[0]&1)!=(mask>>e[1]&1)))
assert len(cuts)==512
def compat(s,A,t,B):
    if A[1][t]!=B[1][s][::-1] or (A[0]^B[0]) not in cuts: return False
    for r in range(10):
        pa,pb=A[1][r],B[1][r]
        if t in pa and pa[pa.index(t):]!=pb: return False
        if s in pb and pb[pb.index(s):]!=pa: return False
    return True
found=[]
def rec(k,ch):
    if k==10: found.append(ch); return
    for X in PT[k]:
        if all(compat(t,ch[t],k,X) for t in range(k)): rec(k+1,ch+[X])
rec(0,[])
K=lambda ts:tuple(tuple(sorted(T)) for T in ts)
cert={K([[tuple(e) for e in T] for T in S['trees']]):S['cert'] for S in D['systems']}
std=bad=good=0
for ch in found:
    k=K([X[0] for X in ch])
    if max(len(p)-1 for X in ch for p in X[1].values())<=2: std+=1; assert k not in cert; continue
    P=lambda s,t:[tuple(sorted(p)) for p in zip(ch[s][1][t],ch[s][1][t][1:])]
    inT=lambda e,s:tuple(sorted(e)) in ch[s][0]
    tot={e:0 for e in ed}; rhs=0; ok=k in cert
    for n,c in cert.get(k,[]):
        def add(es,sg):
            for e in es: tot[tuple(sorted(e))]+=sg*c
        if n[0]=='pos': assert c>0; add([tuple(n[1])],1); rhs+=c
        elif n[0]=='geo':
            s,p,q=n[1:]; assert c>0 and q in nb[p] and not inT((p,q),s); add(P(s,q),1); add([(p,q)],1); add(P(s,p),-1); rhs+=c
        else:
            u,v,w,z=n[1:]; assert v in nb[u] and z in nb[w] and {u,v}!={w,z}
            assert not (inT((u,v),w) or inT((u,v),z) or inT((w,z),u) or inT((w,z),v)); add(P(u,w),1); add(P(v,z),1); add(P(u,z),-1); add(P(v,w),-1)
    if ok and rhs>0 and not any(tot.values()): good+=1
    else: bad+=1
print('systems',len(found),'standard',std,'refuted by certificate',good,'NOT refuted',bad)

if not (len(found)==19 and std==1 and good==18 and bad==0): raise SystemExit('FAIL')
