# Sufficiency and the labelled count
A self-contained proof (no computation) that conditions (1), (2), (3) are sufficient, which is known (Frasser and Vostrov, arXiv 1611.01873, Corollary 3), and that the labelled
number of geodetic subdivisions of the Petersen graph of diameter d is C(d+3,5) (question 3.B.1 of arXiv 2202.10663). **This part is not formalized in Lean.**

```
P is the Petersen graph. Only this is used: P is 3-regular with 10 vertices and girth 5. G is P with each edge e replaced by a path of x_e >= 1 edges.
N[y] is y with its neighbours. A "turn" uvw is a path of two edges of P (two successive segments of G).

## 1. Facts about P
F0. Two non-adjacent vertices have exactly one common neighbour. The neighbours of y have 2 further neighbours each, all different (girth 5), which gives 1+3+6 = 10
 vertices, so every vertex outside N[y] has exactly one neighbour in N(y).
F1. Each path with three edges lies in exactly one 5-cycle: its ends are not adjacent (girth 5), so they have exactly one common neighbour, and it is not on the path. There are
 15*2*2 = 60 such paths and each 5-cycle contains five, so P has 12 five-cycles. Let Z be one. Z has no chord (a chord would give a cycle of length 3 or 4), so each vertex of Z has exactly one neighbour outside. A vertex outside has at most one
 neighbour in Z (two would give a cycle of length 3 or 4). So the five outside vertices each have exactly one neighbour in Z and two outside; a 2-regular graph on five
 vertices with girth 5 is a 5-cycle Z'. So the 12 five-cycles form six pairs {Z_m, Z'_m}, m = 1..6, on complementary vertex sets. Let M_m be the five edges
 between V(Z_m) and V(Z'_m). M_m is a perfect matching and an edge cut, and each side of the cut induces only a 5-cycle.
F2. Each edge e = uv lies in exactly two of M_1..M_6. Exactly four paths with three edges have e in the middle, and each 5-cycle through e contains exactly one of them, so
 four 5-cycles contain e (F1). They lie in four different pairs, since Z_m and Z'_m are disjoint. In these four pairs e is not in M_m; in the other two it is.
F3. A cycle C of P meets each M_m in an even number of edges, because M_m is a cut. This number is 0 only if C lies on one side, that is C = Z_m or C = Z'_m. So a
 5-cycle in the m-th pair misses M_m and meets every other M_n in at least 2 edges; by F2 the total is 5*2 = 10, so in exactly 2. A 6-cycle meets each M_m in at least 2
 edges; the total is 12, so in exactly 2. Every cycle with at least six edges meets each M_m in at least 2 edges.
F4. |M_m and M_n in common| = 1 for m different from n: Z_m and Z'_m meet M_n in two edges each (F3), and M_n has five edges, so one is left, and it is in M_m.
F5. A turn uvw lies in exactly two 5-cycles (u has two further neighbours p, and each path p u v w lies in one 5-cycle). They share v, so they belong to different pairs, the m-th and
 the n-th, m different from n. The edges uv, vw are in neither M_m nor M_n. Two edges with a common vertex are never in the same matching, so by F2 the four remaining
 matchings contain exactly one of uv, vw each. For given n, every turn of Z_n is an example, so every index occurs.
F6. The 6-cycles of P are exactly the graphs C_y = P - N[y], y in V(P). By F0 each of the six vertices outside N[y] has two neighbours outside N[y], and a 2-regular graph on six
 vertices with girth at least 5 is a 6-cycle. Conversely let c_0..c_5 be a 6-cycle. Opposite vertices are not adjacent (a 4-cycle would arise), their common neighbour is not on the cycle
 (a cycle of length at most 4 would arise), and the three common neighbours q_0, q_1, q_2 are different (two adjacent c_i with the same q would give a triangle). Each c_i
 has its third edge to a q_j. Of the 15 edges 6+6 are used, so 3 edges join q_0, q_1, q_2 and the last vertex y. No two q_j are adjacent (a 4-cycle would arise), so each
 q_j is adjacent to y, and the 6-cycle is P - N[y].
F7. Two different 6-cycles C_y, C_y' have exactly two common edges. If y, y' are adjacent, N[y] and N[y'] have 6 vertices together. Each of the 4 other vertices has one
 neighbour in N(y) and one in N(y') (F0); these are different, because y and y' have no common neighbour, and they are not y or y', because the vertex is outside N[y] and N[y']. So each has exactly one neighbour among the 4: two edges.
 If y, y' are not adjacent, with common neighbour z, N[y] and N[y'] have 7 vertices together. Let t be the third neighbour of z; it is outside, since t in N(y) or N(y')
 would give a triangle. Let r, r' be the two other vertices outside. The only neighbour of t in N(y) or N(y') is z, so t is adjacent to r and r'. r has one neighbour in N(y) and a different one in N(y') (a common one would be z, but z
 has the neighbours y, y', t), so r is adjacent to exactly one of t, r', which is t. The edges outside are t r and t r': two.
F8. The equations "all 6-cycles have equal x-length" have exactly the solutions x = sum of b_m 1_{M_m}, with unique real b. Let B be the 10 x 15 matrix of 6-cycles against edges.
 By F7 B B^T = 4 I + 2 J, which is positive definite, so B has rank 10, the differences of its rows have rank 9, and the solution space has dimension 6. Each 1_{M_m} is a solution (F3).
 They are independent: by F4 their Gram matrix is 4 I + J, positive definite. By F2 the sum of all six 1_{M_m} is the constant vector 2. Put b_m = a_m + 1/2:
 **(3) holds if and only if x_e = 1 + a_i + a_j for every edge e, where M_i, M_j are the two matchings containing e; the a_m are unique.**

## 2. (1), (2), (3) hold if and only if x_e = 1+a_i+a_j with integers a_m >= 0
Write S = a_1+..+a_6. By F3 a 5-cycle in the m-th pair has length 5+2(S-a_m), and a 6-cycle has length 6+2S.
"Only if". By F8 the a_m exist. By (2) all S-a_m are integers, so the a_m are congruent modulo 1; x_e is an integer, so 2a_m is an integer; if all a_m were half-odd, S-a_m (a sum of
 five of them) would be half-odd. So the a_m are integers. Let n be given and let uvw be a turn of Z_n, m the other index in F5. The turn has length 2+S-a_m-a_n, and the rest of the other
 5-cycle (in the m-th pair) has length 5+2(S-a_m)-(2+S-a_m-a_n) = 3+S-a_m+a_n. By (1) 2+S-a_m-a_n <= 3+S-a_m+a_n, so 2a_n >= -1, so a_n >= 0.
"If". (3) is F8. (2): 5+2(S-a_m) is odd. (1): let Q be another path of P from u to w. P has only one path with two edges from u to w and no edge uw, so Q has at least three edges.
 If M_k contains one of uv, vw, then u and w are on different sides of the cut M_k (the turn crosses it exactly once), so Q meets M_k. So by F5 the length of Q is at least
 3+S-a_m-a_n, more than the length 2+S-a_m-a_n of the turn. So the turn is the unique geodesic from u to w.

## 3. The diameter of G is 2+S (for x as in section 2)
A point of G is at distance i from u on some segment e = uv, 0 <= i <= x_e (branch vertices have i = 0 or i = x_e; each lies on three segments, and any one may be used).
Upper bound. Let p be on e = uv and q on f = wz. If e = f, or e and f share a vertex, or an edge joins them, then e and f lie on a common 5-cycle (F1), which has length 5+2(S-a_m), so
 d(p,q) <= 2+S-a_m <= 2+S. Otherwise u and v are at distance 2 from w and z in P. The path u..w of two edges, f, and the path z..u of two edges form a 5-cycle (the two middle vertices
 differ, since a vertex adjacent to w and z would give a triangle), and similarly with v, and, since a vertex adjacent to u and v would also give a triangle, with the roles of e and f exchanged; e, f and the paths u..w, v..z form a 6-cycle, and so do e, f, u..z,
 v..w (opposite segments; the middle vertices of u..w and v..z differ, and those of u..z and v..w, since a common one would be adjacent to u and v). By (1) the 2-edge paths are geodesics. With p at i from u and q at j from w put A = i+d(u,w)+j and C = i+d(u,z)+x_f-j. The 6-cycles have length
 6+2S. On a path from p to q let g be the first vertex in {u,v} and h the last vertex in {w,z}; the part before g lies on e, the part after h lies on f, and g comes before h. So d(p,q) = min(A, 6+2S-A, C, 6+2S-C), the four terms being the routes through (u,w), (v,z), (u,z), (v,w). This is at most 3+S, with equality only if A = C = 3+S. But
 A-C = 2j+d(u,w)-d(u,z)-x_f is odd, because the 5-cycle u..w z..u is odd. So d(p,q) <= 2+S.
Attained. Take opposite segments e, f of a 6-cycle; no end of e is adjacent to an end of f (a 3-cycle or a 4-cycle would arise), so they are in the case "Otherwise" above. x_f+d(u,z)-d(u,w) is odd, and lies in [0, 2x_f] by the triangle inequality, so in [1, 2x_f-1]; so some integer j in [0,x_f] has
 2j = x_f+d(u,z)-d(u,w)+1, that is A-C = 1. The number x_e+d(v,z)-d(u,z) is odd and in [1, 2x_e-1] for the same reason, and A+C = 2i+d(u,w)+d(u,z)+x_f, while
 6+2S = x_e+d(u,w)+x_f+d(v,z); so some integer i in [0,x_e] has 2i = x_e+d(v,z)-d(u,z)+1, that is A+C = 6+2S+1. Then A = 4+S, C = 3+S, and d(p,q) = 2+S.

## 4. Sufficiency: (1), (2), (3) imply that G is geodetic
Suppose two different geodesics R, R' join p and q. A vertex on both has the same distance from p on both. Let a be the last vertex of R before R and R' first differ, and b the first vertex of R
after a that lies on R'. The parts of R and R' from a to b are geodesics with the same ends, so both have length d(a,b) >= 1, and they share only a and b. They form a cycle C of G with
|C| = 2 d(a,b) (they are different paths, so d(a,b) >= 2). So |C| is even and |C| = 2 d(a,b) <= 2(2+S) by section 3. C consists of the segments of a cycle of P. If that cycle has five edges, |C| is odd
by (2). Otherwise it has at least six edges and by F3 and a_m >= 0 |C| >= 6+2S. Both are contradictions. (The distance between a and b is exactly |C|/2, because a and b lie on the common
geodesic R; no statement about other antipodal points is needed.) So every two vertices are joined by exactly one geodesic.

## 5. Corollary (question 3.B.1 of arXiv 2202.10663, labelled count)
By the necessity theorem, sections 2 and 4, the length vectors x of geodetic subdivisions of P are exactly x_e = 1+a_i+a_j with integers a_m >= 0, and distinct a give distinct x (F8). By section 3 those of
diameter d correspond to the a with a_1+..+a_6 = d-2. Their number is C(d+3,5) for every d >= 2.
(Inside the family of sufficient vectors this count is also in unsolved-science pull request 2124 by NOELOO6, earlier on 30 November 2026. The addition here is that, by
the necessity theorem, there are no other geodetic subdivisions.)
```
