# Geodetic subdivisions of Moore graphs of diameter 2 and degree k >= 7 (in particular degree 57)
STATUS (v1.2): proof by hand, no computer. One hostile Claude referee (fresh, own derivation and programs): ACCEPT. Google Gemini: ACCEPT. One Claude referee for the Lean statement (own equivalence proofs, own rebuild): ACCEPT. Formalized in Lean 4: [lean/](lean/) (theorems GeodeticMoore.uniform and GeodeticMoore.necessity, axioms propext, Classical.choice, Quot.sound; replayed by leanchecker). Not peer reviewed; no human expert has read it.

A graph is geodetic if any two vertices are joined by exactly one shortest path (geodesic). A Moore graph of diameter 2 and degree k is a k-regular graph with n = k^2+1 vertices, diameter 2 and girth 5: adjacent vertices have
no common neighbour, two different non-adjacent vertices have exactly one. (Hoffman-Singleton: k is 2, 3, 7 or 57; k = 7 is unique; existence for k = 57 is unknown.)

**Theorem.** Let P be a Moore graph of diameter 2 and degree k >= 7, and let G be homeomorphic to P: every edge ("segment") e of P is replaced by a path of x_e >= 1 edges. If G is geodetic, then every path of two successive segments is a
geodesic and all x_e are equal to one odd number.
Hence Frasser's three conditions (arXiv 2202.10663, section 3.A, second statement, d = 2) hold: (1) each path of two successive segments is a geodesic, (2) each cycle of five segments is odd, (3) all cycles of six segments have equal length.
(For k = 3 the conclusion is false: the Petersen graph has non-uniform geodetic subdivisions. So k must enter the proof: it enters in (4), which is what breaks for k = 3, and, as written, in (8). Example: spokes of length 3, the two 5-cycles of length 1. This is geodetic, and for a spoke uv the set M of Part II is two disjoint edges, with d(.,u)-d(.,v) equal to -2 on one and 2 on the other.)

## Notation
d = distance in G; s,u,v,w,z are branch vertices (vertices of P); e = uv, f = wz are different segments (edges of P). T_s = the set of segments on the geodesics from s to the other branch vertices. A geodesic between branch vertices consists of
whole segments; subpaths of geodesics are geodesics; geodesics are unique. So T_s is a spanning tree of P. The T_s-parent of u is the last branch vertex before u on the geodesic from s to u. If f = wz is in T_s, one of w, z is the T_s-parent of the other.
[f in T_s] is 1 or 0. n = k^2+1.

## Part I. General facts (as in section 1 of [../hoffman-singleton/PROOF.md](../hoffman-singleton/PROOF.md); repeated here to be self-contained)
**(P)** f is in T_s iff x_f+d(s,w)+d(s,z) is even. Proof. |d(s,w)-d(s,z)| <= x_f, with equality iff f is in T_s (if d(s,z) = d(s,w)+x_f, the geodesic from s to w followed by f is a geodesic to z; conversely clear). If f is in T_s the sum is 2d(s,z) or 2d(s,w). If f is not in T_s and the sum is even, t = (x_f+d(s,z)-d(s,w))/2 is an integer with
 0 < t < x_f, and the point of f at distance t from w along f has two geodesics to s, one through w and one through z. Contradiction.
**(Q)** [e in T_w]+[e in T_z]+[f in T_u]+[f in T_v] is even. Proof. By (P) the number of these four that are 0 has the parity of (x_e+d(w,u)+d(w,v))+(x_e+d(z,u)+d(z,v))+(x_f+d(u,w)+d(u,z))+(x_f+d(v,w)+d(v,z)), which is even; 4 is even.
**(*)** If e is not in T_w, T_z and f is not in T_u, T_v, then d(u,w)-d(v,w) = d(u,z)-d(v,z). Proof. Suppose "<" (for ">" exchange w and z). Put A' = (x_e+d(v,z)-d(u,z))/2 < B' = (x_e+d(v,w)-d(u,w))/2. By (P) both are halves of odd integers, and
 both lie strictly between 0 and x_e. So there is an integer i with 0 < A' < i < B' < x_e. Let p be the point of e at distance i from u along e. Its geodesic to w starts towards u (i < B') and its geodesic to z starts towards v (i > A'):
 d(p,w) = i+d(u,w), d(p,z) = x_e-i+d(v,z). By (P) x_f+d(u,w)+d(u,z) and x_e+d(u,z)+d(v,z) are odd; adding, x_f+d(p,z)-d(p,w) is even, so j = (x_f+d(p,z)-d(p,w))/2 is an integer, 0 <= j <= x_f. Let q be the point of f at distance j from w (q = w or q = z is allowed; so is a common end of e and f).
 Then d(p,w)+j = d(p,z)+x_f-j. The point p is inside e, not on f, so every path from p to q passes w or z and d(p,q) = min(d(p,w)+j, d(p,z)+x_f-j); the walks p..w..q and p..z..q both have this length, so both are geodesics; one starts
 towards u, the other towards v. Contradiction.
**(A)** Every segment is a geodesic. Proof. Suppose e = uv is not. Then e is in no T_s. Put h(s) = d(s,u)-d(s,v). Let f = wz be any segment other than e. By (Q) T_u and T_v contain the same segments: T_u = T_v = T. If f is not in T, (*) gives h(w) = h(z). If f is in T but not on the T-path K from
 u to v, u and v reach f through the same vertex of K, so h(w) = h(z). Along K from u to v, h is strictly increasing. K has at least 2 segments (e is not in T), so C = K+e is a cycle of P. So h is constant on each component of P - E(C) and takes different values at different vertices of C:
 each component of P - E(C) contains at most one vertex of C. Take c on C and an edge cy not in C (c has degree k >= 3). y is not on C, and the component of y meets C only in c, so deleting the vertex c separates y from C - c. But P has no cut vertex: if a, b are
 different from c, not adjacent, with common neighbour c, take a' in N(a)-c, b' in N(b)-c; they are not adjacent to c (no triangles) and a' is not b' (no 4-cycles), so they are adjacent or have a common neighbour, which is not c; so a and b
 are still joined. Contradiction.
By (A), T_s contains all segments at s, and d(u,v) = x_uv for adjacent u, v.

## Part II. One segment and the rest of the graph
Fix a segment e = uv. Put U = {s : d(s,v) = d(s,u)+x_e}, W = {s : d(s,u) = d(s,v)+x_e}, M = the other branch vertices, h(s) = d(s,u)-d(s,v). So s is in U iff the geodesic from v to s starts with e, in W iff the geodesic from u to s starts with e,
and s is in M iff e is not in T_s. By (A) u is in U and v in W; U, W, M partition the branch vertices. (Exchanging u and v exchanges U and W, keeps M and changes the sign of h.) U is the set of T_v-descendants of u (u included), so it is connected in P; W likewise.
**(1) Edges between U and M.** Let f = wz, w in U, z in M. Then w is the T_u-parent of z, and f is not in T_v. Hence a vertex of M has at most one neighbour in U; likewise at most one in W, and that one is its T_v-parent.
 Proof. e is in T_w, not in T_z, so by (Q) f is in exactly one of T_u, T_v. Suppose f is in T_v. If w is the T_v-parent of z, the geodesic from v to z contains the geodesic from v to w, which starts with e: then z is in U, no. If z is the T_v-parent of w,
 then z is a branch vertex other than w on the geodesic from v to w, which starts v, u: so z = v or z is in U, no. So f is in T_u. If z were the T_u-parent of w, the geodesic from v to w, which is e followed by the geodesic from u to w, would
 contain z, and z would be in U, no. So w is the T_u-parent of z.
**(2) Parents.** Let z be in M. Its T_u-parent is in U or M (if it were in W, the geodesic from u to z would start with e). Its T_v-parent is in W or M.
**(3) Edges inside M.** Let f = wz, w and z in M. By (Q) f is in both T_u and T_v or in neither. If in neither, (*) gives h(w) = h(z). If in both with the same orientation (w is the parent of z in both trees, or z of w in both), then h(w) = h(z).
 Otherwise call f an **anti edge for e**: one of w, z, say w, is the T_u-parent of z, and z is the T_v-parent of w; then h(z) = d(u,w)+x_f-(d(v,w)-x_f) = h(w)+2x_f, not equal to h(w).
**(4) There are no anti edges, and h is constant on M.** Let M' be the graph on M whose edges are the edges of P inside M that are not anti edges. Let z be in M. A neighbour of z in P that is not a neighbour in M' is in U (then it is the T_u-parent of z),
 in W (then it is the T_v-parent of z), or joined to z by an anti edge (then it is the T_u-parent or the T_v-parent of z). So z has at least k-2 neighbours in M'. M' has no cycles of length 3 or 4, so each component of M' has at least
 1+(k-2)+(k-2)(k-3) = 1+(k-2)^2 vertices (a vertex, its neighbours, their neighbours). Two components would need 2+2(k-2)^2 <= |M| <= n-2 = k^2-1, that is k^2-8k+11 <= 0, which is false for k >= 7. So M' is connected (or empty).
 By (3) h is constant along the edges of M', so it is constant on M, and no anti edge exists.
**(5) e is the only edge between U and W.** Suppose f = wz with w in U, z in W, f not e. If w = u: the geodesic from u to z is the segment f (A) and does not start with e, so z is not in W. So w is not u, and likewise z is not v; e and f are disjoint.
 f is not in T_u: if w were the T_u-parent of z, then (z in W) the geodesic from u to w would start with e or w = u, so w would be in W or w = u, no; if z were the T_u-parent of w, the geodesic from u to w would contain the geodesic from u to z, which
 starts with e, and w would be in W, no. Likewise f is not in T_v. So u and v are in M_f (the set M of the segment f). Now use the segment f in place of e: e = uv is an edge inside M_f; the geodesic from w to v ends with u, v (w in U): u is the
 T_w-parent of v; the geodesic from z to u ends with v, u (z in W): v is the T_z-parent of u. So e is an anti edge for f, contradicting (4) for f.
**(6) Gates.** A vertex z of M either has exactly one neighbour in U and exactly one in W (then z is in Y, by definition), or has none in U and none in W. Proof. If the T_u-parent p of z is in M, then pz is in T_u, so in T_v by (3), with the same orientation by (4):
 p is the T_v-parent of z. By symmetry: the T_u-parent is in M iff the T_v-parent is in M. If both are in M, z has no neighbour in U or W by (1). Otherwise by (2) the T_u-parent is in U and the T_v-parent in W, and (1) says they are the only ones.
**(7) Counting.** Put a = |U|, b = |W|, A = number of edges of P inside U, B = the same for W, alpha = |N(u) & U|, beta = |N(v) & W|. By (5), (6): |Y| = ka-2A-1 = kb-2B-1 (the edges leaving U go to M, one to each vertex of Y, except e).
 Count the triples (w,y,z), w in U, z in W, y adjacent to both. The pair (u,v) is adjacent and has no such y; every other pair is not adjacent (5) and has exactly one. So there are ab-1 triples. If y is in M, then y is in Y, and each y in Y gives one.
 If y is in U, yz is an edge between U and W, so y = u, z = v, w in N(u) & U: alpha triples. If y is in W: beta triples. So ab-1 = |Y|+alpha+beta, that is
   **a(k-b) = 2A-alpha-beta,   b(k-a) = 2B-alpha-beta.**
**(8) a <= k and b <= k.** Suppose b >= k+1. U is connected, so A >= a-1; alpha <= a-1, beta <= k-1. So a(b-k) = alpha+beta-2A <= beta-(a-1) <= k-a, hence a(b-k+1) <= k. With b >= k+1: a <= k/2. With a >= 1: b <= 2k-1.
 The second equation gives 2B >= b(k-a) >= bk/2: the graph induced on W has average degree at least k/2. It has no triangles and no 4-cycles, so the number of its paths with two edges is at most the number of its non-adjacent pairs:
 sum over W of D(D-1)/2 <= b(b-1)/2 - B (D = degree inside W), so sum D^2 <= b(b-1), and by Cauchy-Schwarz (average degree)^2 <= b-1. Hence k^2/4 <= b-1 <= 2k-2, so k^2-8k+8 <= 0, false for k >= 7. By symmetry a <= k.
**(9) All turns are good.** Now vary e. Each T_s has n-1 edges, and |U_e|+|W_e| = number of s with e in T_s. So the sum of |U_e|+|W_e| over all nk/2 segments is n(n-1) = nk^2: the average of |U_e|+|W_e| is 2k. By (8) all |U_e| = |W_e| = k.
 Then (7) reads 0 = 2A-alpha-beta with A >= k-1, alpha <= k-1, beta <= k-1, so alpha = beta = k-1: every neighbour c of u other than v is in U, that is, the path v u c is the geodesic from v to c. This holds for every e = uv (and, exchanging
 u and v, for both ends): **every path of two successive segments is a geodesic.** Also U = {u} + (N(u)-v).

## Part III. Equal odd lengths
For an ordered pair of adjacent vertices u, v let g(u,v) be the constant value of h = d(.,u)-d(.,v) on M (4) (M is not empty: |M| = n-2k = (k-1)^2), and F(u,v) = x_uv+g(u,v). g(v,u) = -g(u,v).
**(10)** Let v u c b be a path in P with three edges. Then F(u,v) = F(c,b). Proof. c is in U by (9). b is not in U = {u}+(N(u)-v) (no triangles; b is not u), b is not v (no triangles), and b is not in N(v)-u (no 4-cycle): so b is in M, for e = uv.
 So g(u,v) = d(b,u)-d(b,v). Exchange the roles (path b c u v, segment cb): v is in M for the segment cb, so g(c,b) = d(v,c)-d(v,b). By (9) d(b,u) = x_bc+x_cu and d(v,c) = x_vu+x_uc. So F(u,v) = x_uv+x_bc+x_cu-d(b,v) = F(c,b).
**(11)** Fix u. If v, v' are neighbours of u, take a neighbour c of u different from both and b in N(c)-u: by (10) F(u,v) = F(c,b) = F(u,v'). So F(u,v) = F(u) depends on u only. If u, c are adjacent, (10) gives F(u) = F(c) (take v in N(u)-c, b in N(c)-u).
 P is connected, so F is constant: x_uv+g(u,v) = F for all ordered adjacent pairs. Adding this for (u,v) and (v,u): 2x_uv = 2F. **All segments have the same length F.**
**(12)** P has 5-cycles (a path s a w z with three edges has ends that are not adjacent and not equal, so they have a common neighbour b). In a 5-cycle s a w z b of P, w and z are at distance 2 from s, with geodesics s a w and s b z by (9), so wz is not in T_s, and by (P) F+2F+2F = 5F is odd: **F is odd.** The conditions (1), (2), (3) follow: (1) is (9), every 5-cycle has length 5F, odd, and every 6-cycle has length 6F. QED

## Scope (the theorem is machine-checked in lean/; this section and the controls are not)
With this theorem the necessity of the three conditions for d = 2 holds for k = 7 (a second proof, without computer, of the theorem in ../hoffman-singleton) and for k = 57 (if such a graph exists). k = 3 (Petersen) is a separate theorem (Lean 4, this repository).
Frasser's second statement concerns Moore graphs of diameter d and degree k >= 3 other than K_n, n >= 5: for d >= 3 there are none (Damerell; Bannai and Ito), for d = 2 the degree is 3, 7 or 57 (Hoffman and Singleton), for d = 1 only K4 remains, where Frasser and Vostrov
state the conditions as necessary and sufficient (their Theorem 2, after Stemple; not re-proved here).
Credit: the conditions and their sufficiency are Frasser and Vostrov's (arXiv 1611.01873). That lengths satisfying the conditions on the Hoffman-Singleton graph are all equal is due to NOELOO6 (unsolved-science PR 2124). A referee reports that (A) is known for geodetic blocks (Stemple, Ann. N.Y. Acad. Sci. 319, 1979); we could not check this.

## Controls (not part of the proof)
checks/lemma_check.py: (P)-(6) and the count (7) hold on the 70 geodetic subdivisions of the Petersen graph with lengths 1..3 (even lengths forming an edge cut), on 117 of K4 and on the uniform Hoffman-Singleton graph (lengths 1 and 3). checks/lemma_check2.py: steps (1)-(5), as far as they do not use
k >= 7, hold on about 10000 geodetic graphs (odd cycles, cacti, random) of which about 5100 do contain anti edges and U-W edges; 24 of 24 mutants are caught.
