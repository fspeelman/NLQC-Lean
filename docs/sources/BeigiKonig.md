# Simplified instantaneous non-local quantum computation with applications to position-based cryptography

Beigi & König (NJP 2011) · [arXiv:1101.1065v3](https://arxiv.org/abs/1101.1065v3) · [Lean modules](../../NLQC/Papers/BeigiKonig/)

`lake build NLQCTests.Papers.BeigiKonig`

Section II and Appendix A cover port-based teleportation. Theorem III.1(ii) uses it to implement bipartite unitaries with simultaneous classical communication.

| Paper result | Lean declarations |
| --- | --- |
| Theorem II.1 and Corollary II.2 | [`theoremII1`](../../NLQC/Papers/BeigiKonig/PortBased.lean#L24), [`corollaryII2`](../../NLQC/Papers/BeigiKonig/PortBased.lean#L45) |
| Theorem III.1(ii), protocol, Schmidt rank and cost | [`logb_bkRank`](../../NLQC/Papers/BeigiKonig/UnitaryProtocol.lean#L38), [`hasApproxLOSCCEnv_bkProtocol_sqrt`](../../NLQC/Papers/BeigiKonig/UnitaryProtocol.lean#L57), [`unitaryBound_portBased`](../../NLQC/Papers/BeigiKonig/UnitaryProtocol.lean#L87) |

The displayed port count can be nonintegral. Rounding up can exceed the stated cost. The proof uses ⌈2^(8n+2)/ε²⌉ ports, which fit the cost bound at full diamond error ε. The general position-verification reduction is outside this proof.
