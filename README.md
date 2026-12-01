# Geodetic subdivisions of Moore graphs: Frasser's three conditions are necessary

| Moore graph | result | where |
|---|---|---|
| Petersen (degree 3) | necessity, Lean 4 | this page |
| **every Moore graph of diameter 2 and degree >= 7** (Hoffman-Singleton; degree 57 if it exists) | all segments have one common odd length, so necessity: two-page proof by hand and **Lean 4** (added 1 December 2026) | [moore-diameter-two/](moore-diameter-two/README.md) |
| Hoffman-Singleton (degree 7) | the same, independently: computer-assisted, 28 LRAT certificates | [hoffman-singleton/](hoffman-singleton/README.md) |

With K4 (Frasser and Vostrov, after Stemple) and the known non-existence theorems this settles the necessity conjecture of section 3.A of [arXiv 2202.10663](https://arxiv.org/abs/2202.10663) (Moore graphs of degree at least 3 other than K_n, n >= 5); details and caveats in
[moore-diameter-two/](moore-diameter-two/README.md). The rest of this page describes the Petersen graph.

A graph is *geodetic* if every two vertices are joined by exactly one shortest path. Let G be a graph homeomorphic to the Petersen graph (every edge replaced by
a path of at least one edge, a *segment*). C. E. Frasser ([arXiv 2202.10663](https://arxiv.org/abs/2202.10663), section 3.A, first statement) conjectured that three
conditions known to be sufficient for G to be geodetic are also necessary:

1. each path composed of two successive segments is a geodesic;
2. each cycle containing five segments has odd length;
3. all cycles containing six segments have equal length.

**We prove the necessity half for the Petersen graph, with a Lean 4 proof.** Together with sufficiency (known) this determines all geodetic subdivisions of the Petersen graph:
the segment lengths are exactly 1 + a_i + a_j, with non-negative integers a_1..a_6 attached to the six perfect matchings, where i and j are the two matchings containing the edge.
Their labelled number of diameter d is C(d+3,5) (question 3.B.1 of the same paper).

**Status: not peer reviewed.** The proof was found and checked with AI assistance (Claude, Anthropic; also reviewed by Google Gemini). No human expert has read it yet. We know of no earlier
proof, but some older literature was not accessible to us. Corrections and references are very welcome: please open an issue.

## What is checked, and how
| result | evidence |
|---|---|
| **Necessity** (the conjecture, Petersen case) | Lean 4: `GeodeticPetersen.necessity` in `lean/NecMain.lean` (statement in `lean/NecBase.lean` and `lean/NecDefs.lean`); human proof without computation: [proofs/necessity.md](proofs/necessity.md) |
| Sufficiency (known) and the labelled count C(d+3,5) | human proof without computation: [proofs/count.md](proofs/count.md). **Not in Lean** |
| Sanity of the Lean statement | `lean/Sanity.lean`: geodetic examples exist; each of the three conditions fails for some subdivision |
| Independent tests (not part of any proof) | `checks/`: a second, computer-assisted proof of the finite step (18 excluded systems with exact certificates, two separate programs), and tests of every finite fact |

The Lean proof uses only the axioms `propext`, `Classical.choice`, `Quot.sound`; there is no `sorry` and no `native_decide`. The Lean theorem is about the explicit models `Sub x` (edge e
receives x e new vertices), which represent every subdivision of the Petersen graph; that its `IsCyc` describes exactly the cycles with five or six segments was checked by hand, not in Lean.

## What is not claimed
- Whether a Moore graph of degree 57 exists is open; the theorem about it is conditional. K4 is quoted from Frasser and Vostrov, after Stemple (not re-proved here). Sufficiency is theirs and not in Lean.
- The number of isomorphism classes is not treated.

## Related work and credit
- C. E. Frasser and G. N. Vostrov, *Geodetic graphs homeomorphic to a given geodetic graph*, [arXiv 1611.01873](https://arxiv.org/abs/1611.01873): the conditions, their sufficiency
  (Corollary 3), the belief that they are necessary (Remark 3), and the tables for small diameter.
- F. Stober and A. Weiss, *Geodetic graphs: experiments and new constructions*, [arXiv 2308.08970](https://arxiv.org/abs/2308.08970): all geodetic graphs with at most 25 vertices; they note that
  characterizing the geodetic subdivisions of a given geodetic graph is open.
- NOELOO6, [unsolved-science pull request 2124](https://github.com/Okidoki9903/unsolved-science/pull/2124) (30 November 2026): the labelled count and the number of isomorphism classes *inside the family
  of sufficient vectors*, a counterexample to the formula for isomorphism classes in Remark 4 of Frasser and Vostrov, and that the Hoffman-Singleton lengths satisfying the conditions are all equal and odd. It calls the necessity conjecture "the remaining step".
  The count C(d+3,5) inside that family is theirs; the necessity theorem is what is added here.

## Reproduce
```
./verify.sh          # Python checks, then the Lean build (downloads the Mathlib cache; about 2.5 GB of memory, mostly mapped library files)
```
Lean 4 v4.33.1 and Mathlib v4.33.1 (pinned in `lake-manifest.json`).

## Layout
```
lean/        NecBase, NecDefs (statement), NecMetric, NecSys, NecA, NecRule, NecB1a, NecB1, NecB2, NecB4, NecMain (theorem), Sanity
proofs/      necessity.md, count.md
checks/      Python 3 standard library only
moore-diameter-two/ every Moore graph of diameter 2, degree >= 7: statement (README.md), proof (PROOF.md), Lean 4 (lean/), checks
hoffman-singleton/  statement and status (README.md), proof (PROOF.md), certificate script and log, controls
```
Licences: code MIT (`LICENSE`), text CC BY 4.0 (`LICENSE-docs.md`).
