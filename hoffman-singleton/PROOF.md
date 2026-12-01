# Geodetic subdivisions of the Hoffman-Singleton graph
STATUS (v2.2): computer-assisted (28 certified UNSAT steps, section 4); sections 1, 2, 3, 5 are by hand. Not peer reviewed; not in Lean. Reviewed by AI only: two hostile Claude referees (fresh, each with its own graph, encoder and
chain): ACCEPT; Gemini: round 1 REJECT (scripts missing from its packet, scope sentence; no mathematical error found), round 2 on the complete packet: ACCEPT. Degree 57 is NOT covered.

**Theorem HS.** Let G be homeomorphic to the Hoffman-Singleton graph HS (every edge e replaced by a path, "segment", of x_e >= 1 edges). If G is geodetic, then all x_e are equal to one odd number. Hence the three conditions of
Frasser (arXiv 2202.10663, section 3.A, second statement; d = 2) hold: (1) each path of two successive segments is a geodesic, (2) each cycle of five segments is odd, (3) all cycles of six segments have equal length.
(These conditions are known to be sufficient. That lengths satisfying them are all equal is also due to NOELOO6, unsolved-science PR 2124; new here is that they are necessary.)

## 1. Facts about a geodetic G
Notation: P = HS; d = distance in G; s,u,v,w,z = branch vertices; e = uv, f = wz segments. T_s = the set of segments on the geodesics from s to the other branch vertices. Such a geodesic consists of whole segments; subpaths of geodesics
are geodesics and geodesics are unique, so T_s is a spanning tree of P. The T_s-parent of u is the last branch vertex before u on the geodesic from s to u.
**(P)** f = wz is in T_s if and only if x_f+d(s,w)+d(s,z) is even. Proof. |d(s,w)-d(s,z)| <= x_f, with equality if and only if f is in T_s. If f is in T_s, the sum is 2d(s,z) or 2d(s,w). If f is not in T_s and the sum were even,
 t = (x_f+d(s,z)-d(s,w))/2 is an integer with 0 < t < x_f, and the point of f at distance t from w along f has two geodesics to s, one through w and one through z.
**(*)** Let e = uv, f = wz be different segments, e not in T_w, T_z and f not in T_u, T_v. Then d(u,w)+d(v,z) = d(u,z)+d(v,w). Proof. Suppose "<" (for ">" exchange w and z). Put A = (x_e+d(v,z)-d(u,z))/2 < B = (x_e+d(v,w)-d(u,w))/2.
 By (P) both are halves of odd integers, and both lie strictly between 0 and x_e, because e is in neither T_z nor T_w. So there is an integer i with A < i < B, 0 < i < x_e. The point p of e at distance i from u along e has a unique geodesic
 to w, which starts towards u (i < B), and a unique geodesic to z, which starts towards v (i > A); so d(p,w) = i+d(u,w) and d(p,z) = x_e-i+d(v,z). By (P) for f at u, x_f+d(u,w)+d(u,z) is even or odd as f is in T_u or not, so it is odd; likewise
 x_e+d(u,z)+d(v,z) is odd (e not in T_z). Adding, x_e+x_f+d(u,w)+d(v,z) is even, so x_f+d(p,z)-d(p,w) is even and j = (x_f+d(p,z)-d(p,w))/2 is an integer, 0 <= j <= x_f by the triangle inequality. Let q be the point of f at distance j from w
 along f. Then d(p,w)+j = d(p,z)+x_f-j = (d(p,w)+d(p,z)+x_f)/2. The walk p..w..q starts towards u, the walk p..z..q starts towards v. The point p is strictly inside e, so p is not on f; every path from p to q enters f through w or z, or (if p..q
 does not traverse f from outside) ends at q = w or q = z; in all cases d(p,q) = min(d(p,w)+j, d(p,z)+x_f-j), so both walks have length d(p,q), hence both are geodesics (in the boundary cases j = 0, j = x_f too). They are different: contradiction.
**(0)** A Moore graph P of diameter 2 and degree k >= 3 (girth 5) has no cut vertex. Remove c. Two other vertices a, b that are not adjacent and have no common neighbour but c are both adjacent to c. Take a' in N(a)-c and b' in N(b)-c (there
 are such: k >= 2). Neither is adjacent to c (no triangles), and a' is not b' (no 4-cycle a c b a'), so a' and b' are adjacent or have a common neighbour, which is not c. So a and b are still joined.
**(A)** Every segment is a geodesic (uses: P has minimum degree 3 and no cut vertex, see (0)). Proof. Suppose e = uv is not. Then e is in no T_s. Put h(s) = d(s,u)-d(s,v). Let f = wz be a segment other than e. Adding (P) for e at w and at z,
 d(w,u)+d(w,v)+d(z,u)+d(z,v) is even, so by (P) f is in T_u if and only if f is in T_v; e is in neither; hence T_u = T_v = T. If f (other than e) is not in T, (*) gives h(w) = h(z) [(*) allows e and f to share an end: only e != f is used].
 If f is in T but not on the T-path Q from u to v, both u and v reach f through the same vertex of Q, so h(w) = h(z). Along Q from u to v, h is strictly increasing. Q has at least two segments (P is simple and e is not in T), so C = Q+e is a cycle of P. Thus h is constant on each component of P - E(C) and takes
 different values at different vertices of C, hence each component contains at most one vertex of C. Take c on C and an edge cy not in C (c has degree >= 3). If y is on C, this contradicts the last sentence. Otherwise the component of y meets C
 only in c, so removing c separates y from C - c, but P has no cut vertex. Contradiction.
By (A), T_s contains the 7 segments at s and d(s,u) = x_su for adjacent s, u. "The turn a b c is good" (ab, bc edges of P): the path a b c is a geodesic, that is, the T_a-parent of c is b. Reading the path backwards, a b c is good iff c b a is.

## 2. Propositional encoding (hs_cert.py, parts 2, 3). Every clause is a consequence of section 1
Variables: H[s,u,a] (a is the T_s-parent of u; s, u at distance 2 in P, a adjacent to u); PAR[e] = parity of x_e; PHI[s,u] = parity of d(s,u) for s, u at distance 2; TV[s,e] = "e in T_s" for e with both ends at distance 2 from s.
Clauses: u has exactly one T_s-parent; if the parent a is a neighbour of s, the T_u-parent of s is a; if not, the T_u-parent of s is the T_a-parent of s (both are the first branch vertex from s towards a);
wz (w, z different from s) is in T_s iff one of w, z is the T_s-parent of the other, never both. If one end, say w, is adjacent to s, then z is at distance 2 from s (no triangles) and the T_s-parent of w is s, so wz is in T_s iff w is the T_s-parent of z. Finally (P).
Controls: HS itself (all x_e = 1) satisfies every clause used anywhere. petersen_control.py runs the same encoder on the Petersen graph: exactly 19 solutions on the variables H (the number found by three other programs), and all 70 geodetic
subdivisions with lengths 1 to 3 (68 of them non-uniform; found by BFS) satisfy every clause.

## 3. Symmetry (hs_cert.py, part 4)
Three permutations of the 50 vertices are verified, edge by edge, to be automorphisms: gT and gC fix 0 and act on its 7 neighbours as a transposition and a 7-cycle; gS exchanges 0 and a neighbour. They generate a vertex-transitive group in which the
stabiliser of a vertex induces S_7 on its neighbours (so a group of order at least 50*5040, hence all of Aut HS, which has order 252000). Every clause family (BASE, BL, L1, L2b, L3, L4) is verified to be mapped to itself by the three (BASE also by the two generators used for the stabiliser of the directed edge). So a local pattern refuted at one place is refuted at all its images.

## 4. The chain (hs_cert.py, parts 5-9): 28 UNSAT answers of CaDiCaL, each with an LRAT proof accepted by lrat-check and by cake_lpr (formally verified); log in hs_cert.log
gamma_u(v) = number of x in N(u)-v with v u x good; Gamma_u = the graph of good pairs on the 7 neighbours of u (so gamma_u(v) is the degree of v in Gamma_u).
 0. The boundary clauses BL of a directed edge follow from BASE (1008 clauses in 8 orbits under the stabiliser of the directed edge; one representative each, so with section 3 all of them).
 1. gamma_u(v) is not 0, 3, 4, 5. Hence it is 1, 2 or 6 for every directed edge (clauses L1).
 2. If gamma_u(v) = 6, then gamma_v(u) = 6 (clauses L2b). Every graph on 7 vertices with all degrees in {1,2,6} is K7 or one of 15 types (exhaustive check in part 7; by hand: with m vertices of degree 6, every degree is >= m, so m is 0, 1, 2 or 7).
    13 of the 15 are refuted for Gamma_u. Left: K7, K_{1,6} ("star+0"), K2 v 5K1 ("K2v5"). In each of them every edge has an end of degree 6 (clauses L3).
 3. K2 v 5K1 is refuted. So gamma_u(v) is 1 or 6 (clauses L4).
 4. K_{1,6} is refuted. So Gamma_u = K7 for every u: **all turns are good**, which is (1).

## 5. All turns good implies equal odd lengths (by hand; valid for every Moore graph P of diameter 2 and degree k >= 4)
Assume all turns are good. Then T_s consists of the paths with at most two segments from s, and d(s,u) = x_sc+x_cu for s, u at distance 2 with common neighbour c. A segment wz is in T_s iff s is at distance <= 1 from w or z.
(2): in a 5-cycle s a w z b the segment wz has both ends at distance 2 from s, so it is not in T_s, and the cycle has length x_wz+d(s,w)+d(s,z), which is odd by (P).
**(5.1)** Let uv be an edge, R(u,v) = the vertices at distance 2 from both u and v, and g_w(u,v) = d(u,w)-d(v,w) for w in R(u,v). If w, z in R(u,v) are adjacent, (*) applies to uv and wz (uv is not in T_w, T_z; wz is not in T_u, T_v): g_w(u,v) = g_z(u,v).
 R(u,v) induces a (k-2)-regular graph: w in R(u,v) has exactly one neighbour adjacent to u, exactly one adjacent to v, these differ (no triangles), and its other k-2 neighbours are in R(u,v). It is connected: otherwise its adjacency matrix has the
 eigenvalue k-2 at least twice, and by interlacing the second largest eigenvalue of P would be at least k-2; but that eigenvalue is (-1+sqrt(4k-3))/2 < k-2 for k >= 4 (for HS: 2 < 5). So g_w(u,v) does not depend on w: call it g(u,v). g(v,u) = -g(u,v).
**(5.2)** Let p0 p1 p2 p3 p4 be a 5-cycle. Then p_{i+3} is in R(p_i,p_{i+1}). Write y_i = x_{p_i p_{i+1}} (indices mod 5). With w = p_{i+3}: g(p_i,p_{i+1}) = y_{i-1}+y_{i-2}-y_{i+1}-y_{i+2}. For i = 2 and i = 4:
 g(p2,p3)+g(p4,p0) = (y1+y0-y3-y4)+(y3+y2-y0-y1) = y2-y4. Put F(a,b) = x_ab+g(a,b). Then y2-g(p2,p3) = y4+g(p4,p0) reads **F(p3,p2) = F(p4,p0)**.
**(5.3)** Let cd be an edge, b in N(c)-d, a in N(d)-c. Then b c d a is a path, b and a are not adjacent (no 4-cycles) and different (no triangles), so they have one common neighbour p1, which is not c or d (no triangles), and (p0,...,p4) = (a,p1,b,c,d)
 is a 5-cycle. By (5.2) F(c,b) = F(d,a). So for each edge cd: F(c,b) is the same number for all b in N(c)-d, and it equals F(d,a) for all a in N(d)-c. Since degrees are >= 3, any two neighbours b, b' of c avoid a third neighbour d, so F(c,b) =: F(c)
 is the same for all neighbours b of c; and F(c) = F(d) for adjacent c, d. P is connected, so F is constant: x_ab+g(a,b) = F for all ordered adjacent pairs. Adding this for (a,b) and (b,a): 2x_ab = 2F. **All segments have the same length F**, which gives (3).
 A 5-cycle has length 5F, odd by (2), so F is odd. QED
(Control, not needed: lin_check.py tests (5.1) and (5.2) on explicit data and finds rank 174 of 175 for the equations of (5.1) modulo 1000003.)

## 6. Scope
Frasser's second statement concerns Moore graphs of diameter d and degree k >= 3 other than K_n, n >= 5. For d >= 3 there are none (Damerell; Bannai and Ito); for d = 1 the only one is K4; for d = 2 the degree is 3 (Petersen), 7 (HS) or 57 (Hoffman and
Singleton; existence unknown). K4: Frasser and Vostrov state the conditions as necessary and sufficient, after Stemple (not re-checked here). Petersen: separate theorem, Lean proof at github.com/mrigankswork/geodetic-petersen-necessity. HS: this theorem.
Degree 57 is not covered by this proof (by section 5 only the proof that all turns are good is missing). It was covered later on 1 December 2026, with a proof for every degree k >= 7: see ../moore-diameter-two/PROOF.md.

## 7. Files
hs_cert.py (graph, encoding, automorphisms, types, chain; imports only the Python standard library), hs_cert.log (its output; the memory peaks there are sampled, so lower bounds), lin_check.py, petersen_control.py and their logs (controls,
not part of the proof). How to run everything: README.md in this folder.
