# Orthogonality Broadcasting and Quantum Position Verification

George, Allerstorfer, Verduyn Lunel & Chitambar (NJP 2025) · [arXiv:2311.00677v3](https://arxiv.org/abs/2311.00677v3) · [Lean modules](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/)

`lake build NLQCTests.Papers.GeorgeOrthogonalityBroadcasting`

The formalization covers finite-dimensional broadcasting, discrimination with post-measurement information, and applications to position verification. The success criterion and prior matter for each bound.

| Paper result | Lean declarations |
| --- | --- |
| Classical broadcasting, two labels and the qutrit separation | [`classical_orthogonal_broadcasting`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/PostInformation.lean#L27), [`classical_broadcasting_equal_two`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/PostInformation.lean#L33), [`classical_broadcasting_separation`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/QutritSeparation.lean#L215) |
| Entangled outputs and product ensembles | [`no_sep_comm`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/EntangledOutput.lean#L292), [`losqc_loscc_separation`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/LOSQCSeparation.lean#L131), [`C2_Cd_LOSCC`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/LocalReductions.lean#L52) |
| Theorem 4 and Lemma 5, discrimination and product norms | [`discrimination_cond_sharp`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/DiscriminationBounds.lean#L29), [`not_prod_norm_source`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/DiscriminationBounds.lean#L72), [`prod_norm_corrected`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/DiscriminationBounds.lean#L62), [`shifts_average_error`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/DiscriminationBounds.lean#L356) |
| Theorems 5 and 6 and Lemma 6, explicit strategies | [`not_overlapping_BB84`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/QPVExamples.lean#L116), [`Overlapping_BB84_corrected`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/SDPBound.lean#L176), [`not_qq_lemma_bound`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/QPVExamples.lean#L248), [`not_qq_bound`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/QPVExamples.lean#L194) |
| Corollary 5 and Proposition 4 | [`not_LOSQC_BB84_source`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/DiscriminationBounds.lean#L181), [`rotatedBB84_losqcValue`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/RotatedBB84.lean#L325), [`not_SDP_unity_source`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/SDPBound.lean#L135) |
| Theorem 7 and Appendix A | [`not_generalized_UR_unnormalized`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/Uncertainty.lean#L87), [`not_transpose_trick_source`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/MoEExample.lean#L244), [`qpvValue_eq_pwin`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/QPVToMoE.lean#L161) |
| Qubit obstruction and qubit–qutrit example | [`twoBases_not_broadcastable`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/QubitNoGo.lean#L64), [`qubitQutrit_classicallyBroadcastable`](../../NLQC/Papers/GeorgeOrthogonalityBroadcasting/QubitQutritExample.lean#L66) |

The product-norm estimate needs density matrices. In the pairwise decomposition the constant is 1 instead of 1/2. A strategy achieves 3/4 for overlapping BB84, and 7091/8712 exceeds both printed upper bounds for the second ensemble. These counterexamples invalidate the proposed separation argument. They do not decide whether the two optima differ.

At θ = π/2 the printed rotated-BB84 error formula gives the success probability. The corrected uniform-prior success is (1 + √((1 + abs(cos θ))/2))/2. The uncertainty inequality involving D needs normalized vectors. The transpose identity includes 1/d, and the referee uses the complex-conjugate basis.
