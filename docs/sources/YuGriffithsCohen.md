# Fast protocols for local implementation of bipartite nonlocal unitaries

Yu, Griffiths & Cohen (PRA 2012) · [arXiv:1109.5013v2](https://arxiv.org/abs/1109.5013v2) · [Lean modules](../../NLQC/Papers/YuGriffithsCohen/)

`lake build NLQCTests.Papers.YuGriffithsCohen`

The formalization constructs fast protocols for finite groups and checks the algebraic conditions on the matrices used in the protocols.

| Paper result | Lean declarations |
| --- | --- |
| Section II and Section III, Theorem 1 | [`section_two`](../../NLQC/Papers/YuGriffithsCohen/FastTheorems.lean#L303), [`theorem_one_a`](../../NLQC/Papers/YuGriffithsCohen/FastTheorems.lean#L39), [`theorem_one_b`](../../NLQC/Papers/YuGriffithsCohen/FastTheorems.lean#L81) |
| Theorems 2 and 3, including the protocol witnesses | [`theorem_two_protocol`](../../NLQC/Papers/YuGriffithsCohen/FastTheorems.lean#L136), [`theorem_three_protocol`](../../NLQC/Papers/YuGriffithsCohen/FastTheorems.lean#L270) |
| Examples 4 and 5(c) | [`hasExactLOSCC_exampleFour`](../../NLQC/Papers/YuGriffithsCohen/ExampleFour.lean#L143), [`hasExactLOSCC_exampleFiveC`](../../NLQC/Papers/YuGriffithsCohen/ExampleFive.lean#L292) |

The results give sufficient conditions and resource costs for these constructions. Theorem 4 and the general converse are outside the coverage.
