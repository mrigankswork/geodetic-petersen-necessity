# Geodetic subdivisions of Moore graphs of diameter 2 and degree at least 7

**Theorem.** Let P be a Moore graph of diameter 2 and degree k >= 7, and let G be homeomorphic to P (every edge replaced by a path, a *segment*, of at least one edge). If G is geodetic, then all segments have one common odd length, and every path of two successive segments is a geodesic.
So the three conditions of C. E. Frasser ([arXiv 2202.10663](https://arxiv.org/abs/2202.10663), section 3.A, second statement) are necessary for the Hoffman-Singleton graph and for a Moore graph of degree 57, **if one exists** (this is a famous open problem, not touched here).

- Proof by hand, about two pages: [PROOF.md](PROOF.md). It uses only k^2+1 vertices, degree k, and that adjacent vertices have no common neighbour and other pairs exactly one; no eigenvalues.
- Lean 4: `GeodeticMoore.uniform` and `GeodeticMoore.necessity` in [lean/MMain.lean](lean/MMain.lean); `hs_uniform` and `degree57_uniform` in [lean/MHS.lean](lean/MHS.lean), where Robertson's pentagon-pentagram model is shown to be a Moore graph of degree 7.
  [lean/MSanity.lean](lean/MSanity.lean) shows that the hypotheses can be satisfied. Axioms: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`. Statement: `Geodetic`, `Sub` in [lean/MBase.lean](lean/MBase.lean), `IsMoore`, `Subdiv`, `Cond1`, `Cond2`, `Cond3` in `MMain.lean`.
- The theorem is **false for k = 3**: the Petersen graph with spokes of length 3 and both 5-cycles of length 1 is geodetic. The proof breaks exactly at step (4).
- [checks/](checks/): tests of the lemmas on explicit geodetic graphs (not part of the proof).

**Status: not peer reviewed.** Found and checked with AI assistance (Claude, Anthropic). Reviewed by AI only: one fresh Claude session as hostile referee of the hand proof, one for the Lean statement (it proved the definitions equivalent to the textbook ones and rebuilt everything), and Google Gemini (hand proof and Lean statement): all accept.
No human expert has read it yet. We know of no earlier proof; some literature was not accessible to us (Stemple 1974 and 1979, Parthasarathy and Srinivasan 1982 and 1984, Plesnik, Scapellato). Corrections and references are very welcome: please open an issue.

## What it settles
| Moore graph of diameter d, degree k >= 3, other than K_n with n >= 5 | necessity of the three conditions |
|---|---|
| K4 (d = 1) | Frasser and Vostrov, Theorem 2, after Stemple; not re-proved here |
| Petersen (d = 2, k = 3) | Lean 4, [this repository](../README.md) |
| Hoffman-Singleton (d = 2, k = 7) | this theorem (Lean 4); independently the [certificates](../hoffman-singleton/README.md) |
| degree 57 (d = 2), if it exists | this theorem (Lean 4) |
| anything else | no such graph: Hoffman and Singleton 1960, Damerell 1973, Bannai and Ito 1973 (cited, not re-proved) |

Together these settle the necessity conjecture of section 3.A. The sufficiency half is Frasser and Vostrov's and is not formalized here. Remark 3 of their 2016 paper states the conjecture without k >= 3; for k = 2 it fails (a 5-cycle with segment lengths 3, 3, 1, 1, 1 is geodetic, but condition (1) is false).

**Credit.** The conditions, their sufficiency and the conjecture: C. E. Frasser and G. N. Vostrov ([arXiv 1611.01873](https://arxiv.org/abs/1611.01873)). That the Hoffman-Singleton lengths *satisfying the conditions* are all equal and odd: NOELOO6
([unsolved-science pull request 2124](https://github.com/Okidoki9903/unsolved-science/pull/2124), 30 November 2026), which leaves necessity open.

## Reproduce
From the root of the repository: `lake exe cache get && lake build GeodeticMoore` (Lean and Mathlib v4.33.1). Checks: `python3 -I checks/lemma_check.py`, `python3 checks/lemma_check2.py` (standard library only, a few seconds).
