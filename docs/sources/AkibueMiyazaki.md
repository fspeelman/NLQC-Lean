# Localization of joint quantum measurements on ℂ^d ⊗ ℂ^d by entangled resources with Schmidt number at most d

Akibue & Miyazaki (PRA 2026) · [arXiv:2601.02660v2](https://arxiv.org/abs/2601.02660v2) · [Lean modules](../../NLQC/Papers/AkibueMiyazaki/)

`lake build NLQCTests.Papers.AkibueMiyazaki`

The results concern rank-one projective measurements with a stochastic referee. The resource can be mixed and its local registers can have arbitrary finite dimension.

| Paper result | Lean declarations |
| --- | --- |
| Reduction to a pure resource on equal-size registers | [`schmidtNumber_iff_equalSize`](../../NLQC/Papers/AkibueMiyazaki/SchmidtNumber.lean#L24) |
| Theorem 2, nice Bell bases and the partial Bell measurement | [`theoremTwo_schmidtNumber`](../../NLQC/Papers/AkibueMiyazaki/SchmidtNumber.lean#L50), [`pbsm_not_schmidtNumber_two`](../../NLQC/Papers/AkibueMiyazaki/SchmidtNumber.lean#L74) |
| Theorem 3, two-qubit classification | [`theoremThree`](../../NLQC/Papers/AkibueMiyazaki/TheoremThree.lean#L845), [`theoremThree_schmidtRank`](../../NLQC/Papers/AkibueMiyazaki/TheoremThree.lean#L854) |

Theorem 2 assumes a basis with an invertible matrix. The two-qubit converse uses a direct product-basis argument. The resource bound is on Schmidt number and does not give the same numerical bound on entropy.
