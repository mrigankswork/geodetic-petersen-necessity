# Geodetic subdivisions of the Hoffman-Singleton graph

**Theorem.** Let G be homeomorphic to the Hoffman-Singleton graph (every edge replaced by a path, a *segment*, of at least one edge). If G is geodetic, then all segments have one common odd length.
Conversely, such a G is geodetic (known). So the three conditions of C. E. Frasser ([arXiv 2202.10663](https://arxiv.org/abs/2202.10663), section 3.A, second statement) are necessary for the Hoffman-Singleton graph.

Proof: [PROOF.md](PROOF.md). **Computer-assisted**: the step "every path of two segments is a geodesic" rests on 28 unsatisfiable propositional formulas, each refuted by CaDiCaL with an LRAT proof that is checked by
`lrat-check` and by the formally verified checker `cake_lpr`. Everything else (the lemmas behind the encoding, and the step from there to equal odd lengths, which works for every Moore graph of diameter 2 and degree at least 4) is a short proof by hand.

**Status: not peer reviewed; this proof is not in Lean (the theorem is, see below).** Found with AI assistance (Claude, Anthropic). Reviewed by AI only: two fresh Claude sessions acting as hostile referees, each with its own construction of the graph, its own encoding and its own
chain (both accept; the second found that the first version of the script used `assert`, which `python3 -O` skips: fixed), and Google Gemini (first round: reject, because scripts were missing from its packet and the sentence on the scope was too
broad; second round on the complete packet: accept). No human expert has read it yet. We know of no earlier proof; some literature was not accessible to us. Corrections and references are very welcome: please open an issue.

**Credit.** The conditions and their sufficiency: C. E. Frasser and G. N. Vostrov ([arXiv 1611.01873](https://arxiv.org/abs/1611.01873)). That the Hoffman-Singleton lengths *satisfying the conditions* are all equal and odd was shown earlier by
NOELOO6 ([unsolved-science pull request 2124](https://github.com/Okidoki9903/unsolved-science/pull/2124), 30 November 2026), which leaves open whether the conditions are necessary. New here is the necessity.

**Later on the same day** the theorem was proved by hand, without computer, and in Lean 4 for every Moore graph of diameter 2 and degree at least 7: [../moore-diameter-two/](../moore-diameter-two/README.md). The proof in this folder is independent of it in its main step and is kept as it was.

## Reproduce
Needs Python 3, [CaDiCaL](https://github.com/arminbiere/cadical) (3.1.0 was used), `lrat-check` from [drat-trim](https://github.com/marijnheule/drat-trim) (2e3b2dc) and [cake_lpr](https://github.com/tanyongkiam/cake_lpr) (033aad5). About 3 minutes, 1.7 GB of memory, 250 MB of disk.
```
DRY=1 python3 hs_cert.py                                                                    # builds all formulas, checks the symmetries and the list of types; no solver
CADICAL=cadical LRAT_CHECK=/path/lrat-check CAKE_LPR=/path/cake_lpr python3 hs_cert.py      # the whole chain; ends with ALL 28 STEPS VERIFIED
python3 lin_check.py; python3 petersen_control.py                                           # controls (the second one needs CaDiCaL)
```
The formulas do not depend on the solver: `hs_cert.py` prints the SHA-256 of each of the 28, to be compared with `hs_cert.log`.
