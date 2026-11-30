# Necessity (Petersen case)
**Theorem.** Let G be the Petersen graph P with every edge replaced by a path ("segment") of at least one edge. If G is geodetic (a unique shortest path between any
two vertices) then (1) each path composed of two successive segments is a geodesic, (2) each cycle containing five segments has odd length, (3) all cycles containing
six segments have equal length.

This is the necessity half of the first conjecture in section 3.A of C. E. Frasser, arXiv 2202.10663 (see also Frasser and Vostrov, arXiv 1611.01873, Remark 3). No computation
is used. The theorem is also proved in Lean 4 (folder `lean/`, theorem `GeodeticPetersen.necessity`). Letters s, u, v, w, z denote branch vertices.

```
Notation: d = distance in G; s,u,v,w,z = branch vertices (vertices of P). Geodesics between branch vertices are unions of whole segments; T_s = the
set of segments on geodesics from s. Subpaths of geodesics are geodesics and geodesics are unique, so T_s is a spanning tree of P.
(P) If f = wz is not in T_s, x_f+d(s,w)+d(s,z) is odd. Proof: |d(s,w)-d(s,z)| <= x_f, with equality only if f is in T_s. If the sum were even,
 t = (x_f+d(s,z)-d(s,w))/2 is an integer with 0 < t < x_f, and the point of f at distance t from w has two geodesics to s, through w and z.
 If f is in T_s the same sum is even, because then d(s,z) = d(s,w)+x_f or the reverse.
(*) Let e = uv, f = wz be different segments, e not in T_w, T_z and f not in T_u, T_v. Then d(u,w)+d(v,z) = d(u,z)+d(v,w).
 Suppose "<". Put A = (x_e+d(v,z)-d(u,z))/2 < B = (x_e+d(v,w)-d(u,w))/2. By (P) both are half of odd integers, and both lie in (0,x_e) because e is in
 neither T_z nor T_w. So an integer i with A < i < B exists. The point p of e at distance i from u has its geodesic to w through u (i < B) and
 to z through v (i > A). By (P) for f at u and for e at z, x_e+x_f+d(u,w)+d(v,z) is even, so j = (x_f+d(p,z)-d(p,w))/2 is an integer, and
 0 <= j <= x_f by the triangle inequality. The point of f at distance j from w has distance d(p,w)+j = d(p,z)+x_f-j from p, attained by one path
 starting towards u and one starting towards v. Contradiction. For ">" exchange w and z.
(A) Every segment is a geodesic. Suppose e = uv is not. Then e is in no T_s. Put h(s) = d(s,u)-d(s,v). For f = wz other than e, adding (P) for e at w
 and at z gives that d(w,u)+d(w,v)+d(z,u)+d(z,v) is even, so by (P) f is in T_u if and only if f is in T_v; hence T_u = T_v = T. If f is not in T,
 (*) gives h(w) = h(z). If f is in T but not on the T-path Q from u to v, both u and v reach f through the same vertex of Q, so h(w) = h(z). Along
 Q, h is strictly increasing. Let C = Q + e, a cycle. So h is constant on each component of P - E(C) and takes different values at different
 vertices of C, hence each component contains at most one vertex of C. Take c on C and the third edge cy at c. If y is on C this contradicts the
 last sentence. Otherwise the component of y meets C only in c, so removing c separates y from C - c, but P has no cut vertex (and every vertex of P has degree 3, so c has a third edge). Contradiction.

From here on (A) holds: T_s contains the three segments at s. "Turn abc" (a, c different neighbours of b in P) is GOOD if the path a b c is a geodesic, else
BAD. abc is good if and only if bc is in T_a, if and only if ab is in T_c. An edge ab of a geodesic path from s is in T_s. P has girth 5, two
non-adjacent vertices have exactly one common neighbour, and a 6-cycle of P together with a claw (centre c, leaves joined to opposite vertices) is P.
(R) For a cycle C of P, the number of edges of C not in T_s has the parity of the length of C (add (P) over C). T_s omits an edge of C. Hence for a
 5-cycle C and s on C: if C is even, T_s contains exactly ONE of the three edges of C not at s; if C is odd, T_s contains exactly ZERO or TWO of them.

## B1. No geodesic between branch vertices has four or more segments
Suppose one has. A subpath of it is a geodesic 0 1 2 3 4 with four segments. 0 and 4 are not adjacent by (A); let v be their common neighbour.
v is none of 1, 2, 3 (girth 5), so v 0 1 2 3 4 is a 6-cycle. Let q, q', t, c be the claw: q ~ 0,3; q' ~ 1,4; t ~ v,2; c ~ q,q',t. These are all ten vertices.
(a) The geodesics 0-3, 1-4, 0-4 are the subpaths of 01234, so turns 0q3, 1q'4, 0v4 are bad: 0q is not in T_3, 1q' is not in T_4, v0 is not in T_4.
(b) 0q is not in T_4: the geodesic 4-0 is 43210 and avoids q, so 0q in T_4 would give d(4,q) = x_34+d(3,0)+x_0q > x_34+x_3q, because 3q is the unique
 geodesic by (A). Contradiction. So 0q is in neither T_3 nor T_4; adding (P) for 0q at 3 and at 4 gives: 34 is in T_0 iff 34 is in T_q. It is in T_0.
 As d(q,3) = x_q3, this means that q34 is good. Reversing the path 01234 (0<->4, 1<->3, q<->q') gives that q'10 is good.
(c) T_3 contains 32, 21, 10, 3q and not 0q, so by (R) the cycle (q,0,1,2,3) is odd. By reversal (q',1,2,3,4) is odd. T_4 contains 43, 32, 21, 10, 4v and not v0,
 so the hexagon (v,0,1,2,3,4) is odd. Adding edge sets mod 2, (v,0,q,3,4) and (v,0,1,q',4) are even.
(d) Claim: v43 and v01 are good. In the even cycle (v,0,q,3,4): T_q contains 34, so by (R) it contains neither 0v nor v4; so turn v0q is bad and 0q is not in
 T_v. Suppose v43 is bad: 34 is not in T_v and 4v is not in T_3. By (R) T_v contains exactly one of 0q, q3, 34, so q3. T_3 contains exactly one of q0, 0v, v4, so
 0v (q0 is excluded by (a)). The geodesic 3-0 is 3210, so the geodesic 3-v is 3 2 1 0 v. It avoids q, so q3 in T_v means that the geodesic v-q
 is v 0 1 2 3 q. Its subpath 0 1 2 3 q is a geodesic, against (A) for the segment 0q. So v43 is good, and by reversal v01 is good.
(e) T_v contains v0, 01, v4, 43. The hexagon is odd, so by (R) T_v omits exactly one of 12, 23. Reversal exchanges them; assume 12 is in T_v and 23 is not.
 So the geodesic v-2 is v 0 1 2, turn vt2 is bad, T_v contains vt, v0, 01, 12 and not t2, and (t,v,0,1,2) is odd by (R). Adding the hexagon, (t,v,4,3,2) is even.
(f) In the even cycle (v,0,1,q',4), T_v contains 01, so neither 1q' nor q'4. The third edge at q' must be used: cq' is in T_v.
(g) In the even cycle (t,v,4,3,2): T_4 contains 32, so not tv: turn tv4 is bad. T_3 contains 4v by (d), so not t2: turn t23 is bad. So T_t contains neither v4 nor
 32, and by (R) it contains 34. Hence one of the geodesics t-3, t-4 extends the other.
 Case I: the geodesic t-4 passes 3 last. In T_t the parent of 3 is not 2 and not 4, so it is q; the parent of q is not 0, because 0q3 is bad, so it is c; the
  geodesic is t c q 3 4. Apply (a)-(d) to it: the common neighbour of t and 4 is v, the hexagon is (v,t,c,q,3,4), the vertex joined to c and 4 is q'. (c) gives that
  (v,t,c,q',4) is even, and (d) that vtc is good. So T_v contains tc, and by (R) it does not contain cq'. This contradicts (f).
 Case II: the geodesic t-3 passes 4 last. The parent of 4 in T_t is not v and not 3, so it is q'; the parent of q' is not 1, because 1q'4 is bad, so it is c; the
  geodesic is t c q' 4 3. Apply (a)-(c) to it: the common neighbour of t and 3 is 2, the hexagon is (2,t,c,q',4,3), the vertex joined to t and 4 is v, the vertex joined
  to c and 3 is q. (b) gives that qct is good, (c) that (v,t,c,q',4) and (q,c,q',4,3) are odd. With (v,0,q,3,4) even, adding mod 2, (v,t,c,q,0) is even.
  T_q contains ct, so by (R) it contains neither tv nor v0. By (d) T_q does not contain v4. No edge at v is in T_q. Contradiction.

## B2. Every 5-cycle is odd
Let v_0..v_4 be an even 5-cycle. By (R) for s = v_i, the turns at v_{i-1} and v_{i+1} (starting at v_i) are not both good. So the set of vertices with a good turn contains
no two at distance 2, hence is contained in some {v_j, v_{j+1}}, and for i = j+3 both turns are bad. By (R) the edge v_{i+2}v_{i+3} is in T_{v_i}. Say the geodesic
from v_i to v_{i+3} ends with v_{i+2}v_{i+3}. The geodesic from v_i to v_{i+2} is not the turn at v_{i+1} and there is no other 2-segment path, so it has at
least three segments, and the one to v_{i+3} at least four, against B1. The other direction is the same with indices reflected.

## B3. A bad turn forces an all-bad 5-cycle
Let uvw be bad. Its geodesic has exactly three segments u p q w (B1), so (v,u,p,q,w) is a 5-cycle, the WINNER of uvw. P has exactly one other 5-cycle Z = (v,u,p',q',w)
through uvw. All turns of Z are bad: T_u does not contain vw; if it contained the other two, wq' and q'p', the geodesic u-w would be u p' q' w, a different path. By (R)
it contains none, so up'q' is bad; exchanging u and w, wq'p' is bad. T_{q'} does not contain p'u; if it contained wv and vu, uvw would be good; so by (R) none, and q'wv is
bad; exchanging u and w, p'uv is bad. So: for every bad turn, of the two 5-cycles containing it one is the winner and the other is all-bad.

## B4. Contradiction: there is no bad turn
Suppose there is one. By B3 there is an all-bad 5-cycle v_0..v_4; let w_i be the third neighbour of v_i; then w_i ~ w_{i+2}, w_{i-2}. Put A = sum of the lengths of the v_i v_{i+1},
B = sum of the lengths of the w_i w_{i+2}, S = sum of the lengths of the v_i w_i. Indices mod 5.
(i) The winner of v_{i-1}v_iv_{i+1} is the other 5-cycle, so the geodesic v_{i-1}-v_{i+1} is v_{i-1} w_{i-1} w_{i+1} v_{i+1}. So all turns v_i w_i w_{i+2}, v_i w_i w_{i-2} are good.
(ii) All turns v_i v_{i+1} w_{i+1} and v_i v_{i-1} w_{i-1} are good. If v_i v_{i+1} w_{i+1} were bad, one of the two 5-cycles through it, (v_i,v_{i+1},w_{i+1},w_{i-1},v_{i-1}) or
 (v_i,v_{i+1},w_{i+1},w_{i+3},w_i), would be all-bad. The first contains w_{i+1}w_{i-1}v_{i-1}, the second v_{i+1}w_{i+1}w_{i+3}, both good by (i). The other claim is the mirror image.
(iii) A = 2S+B. Take e = v_0v_1, f = v_2v_3 in (*). e is not in T_{v_2} and f not in T_{v_1} (bad turns). T_{v_3} contains neither v_4v_0 nor v_1v_2 (bad turns), so by (R) not v_0v_1; in the
 same way T_{v_0} does not contain v_2v_3. So d(v_0,v_2)+d(v_1,v_3) = d(v_0,v_3)+d(v_1,v_2). Sum over the five rotations: with F = sum of the five distances d(v_i,v_{i+2}), 2F = F+A.
 By (i) F = 2S+B.
(iv) A = B. Take e = v_0v_4, f = w_1w_3 in (*). In the odd cycle (v_0,v_1,w_1,w_3,w_0) the turns v_0v_1w_1 and v_0w_0w_3 are good by (ii), (i), so T_{v_0} contains two of the three far
 edges and by (R) not w_1w_3. In the same way (cycle, turns): f is not in T_{v_4}: (v_4,v_3,w_3,w_1,w_4), v_4v_3w_3 and v_4w_4w_1; e is not in T_{w_1}: (w_1,v_1,v_0,v_4,w_4), w_1v_1v_0
 and w_1w_4v_4; e is not in T_{w_3}: (w_3,w_0,v_0,v_4,v_3), w_3w_0v_0 and w_3v_3v_4. So d(v_0,w_1)+d(v_4,w_3) = d(v_0,w_3)+d(v_4,w_1), that is
 x(v_0v_1)+x(v_1w_1)+x(v_4v_3)+x(v_3w_3) = x(v_0w_0)+x(w_0w_3)+x(v_4w_4)+x(w_4w_1). Sum over the five rotations: 2A+2S = 2S+2B.
From (iii) and (iv) S = 0, but S >= 5. So every turn is good.

## C. Conclusion of the necessity proof
(1) is "every turn is good". (2) is B2. (3): let e = uv, f = wz be opposite edges of a 6-cycle u v a w z b of P. u and v are at distance 2 from w and z in P (girth 5), so by (1) all four
geodesics have two segments. If e were in T_w, the geodesic from w to u or to v would
have e as its last segment, so w would be adjacent to v or to u, which it is not. So e is not in T_w, T_z and f not in T_u, T_v, and (*) gives d(u,w)+d(v,z) = d(u,z)+d(v,w). Here d(v,w) and d(u,z) run along the
6-cycle and d(u,w), d(v,z) along the other 6-cycle containing e and f, so these two 6-cycles have equal length. The ten 6-cycles, each with three opposite pairs, are
connected by these links: a 6-cycle is P - N[y] for a vertex y; its three links lead to the 6-cycles of the three neighbours of y (the other 6-cycle omits the claw
centred at a neighbour of y); P is connected. So all ten have equal length. QED
```
