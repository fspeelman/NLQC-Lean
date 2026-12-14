# Probabilistic unitary synthesis with optimal accuracy

Akibue, Kato & Tani (2024) · [arXiv:2301.06307v2](https://arxiv.org/abs/2301.06307v2) · [Lean modules](../../NLQC/Papers/AkibueKatoTani/)

`lake build NLQCTests.Papers.AkibueKatoTani`

The main comparison relates a unitary cover to the best probabilistic mixture of its elements. Distances use half the diamond norm.

| Paper result | Lean declarations |
| --- | --- |
| Theorem 1, lower and upper estimates | [`lemma_lowerbound`](../../NLQC/Papers/AkibueKatoTani/Synthesis.lean#L58), [`lemma_upperbound`](../../NLQC/Papers/AkibueKatoTani/Synthesis.lean#L44), [`thm_main1`](../../NLQC/Papers/AkibueKatoTani/Synthesis.lean#L83) |
| Theorem 2, qubit support and quadratic bound | [`lemma_support`](../../NLQC/Papers/AkibueKatoTani/Support.lean#L20), [`thm_main2_quadratic`](../../NLQC/Papers/AkibueKatoTani/Support.lean#L44) |
| Appendix C, sharpness | [`appC_upper_sharp`](../../NLQC/Papers/AkibueKatoTani/Sharpness.lean#L34), [`appC_lower_sharp`](../../NLQC/Papers/AkibueKatoTani/Sharpness.lean#L70) |

The proof uses finite convex separation and an attained mixture minimum. In the proof of Theorem 2, the estimate with ε² + δ needs an upper bound. This change preserves the conclusion.
