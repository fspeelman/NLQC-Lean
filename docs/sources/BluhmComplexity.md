# A complexity theory for non-local quantum computation

Bluhm, Höfer, May, Stasiuk, Verduyn Lunel & Yuen (Quantum 2026) · [arXiv:2505.23893v3](https://arxiv.org/abs/2505.23893v3) · [Lean modules](../../NLQC/Papers/BluhmComplexity/)

`lake build NLQCTests.Papers.BluhmComplexity`

The reductions compare routing, measurement and conditional disclosure of quantum secrets (CDQS). The hypotheses specify the error and resource model for each direction.

| Paper result | Lean declarations |
| --- | --- |
| Theorem 1, Hadamard measurement and routing | [`thm_measureandroute`](../../NLQC/Papers/BluhmComplexity/Equivalence.lean#L122), [`cdqs_cycle`](../../NLQC/Papers/BluhmComplexity/Equivalence.lean#L139) |
| Reductions in both directions, with resource copy counts and error bounds | [`routing_cdqs_equivalence`](../../NLQC/Papers/BluhmComplexity/Equivalence.lean#L148), [`routing_measure_equivalence`](../../NLQC/Papers/BluhmComplexity/Equivalence.lean#L158) |
| Coherent tasks and the interchange reduction | [`cfswap_to_route`](../../NLQC/Papers/BluhmComplexity/Coherent.lean#L417), [`distinguish_success`](../../NLQC/Papers/BluhmComplexity/Interchange.lean#L522) |
| Pauli to CDQS, security bound and counterexample | [`thm_PaulitoCDQS`](../../NLQC/Papers/BluhmComplexity/PauliToCDQS.lean#L420), [`pauliCDQS_printed_security_false`](../../NLQC/Papers/BluhmComplexity/LeakageSharpness.lean#L520) |
| Approximate catalysis, a common environment | [`exists_uniform_final_env`](../../NLQC/Papers/BluhmComplexity/ApproxCatalysis.lean#L38) |
| CDQS amplification, linear overhead | [`cdqsAmplification`](../../NLQC/Papers/BluhmComplexity/CDQSAmplificationLinear.lean#L19), [`cdqsAmplificationFullNorm`](../../NLQC/Papers/BluhmComplexity/CDQSAmplificationLinear.lean#L81) |
| BB84 success probability for bounded workspaces | [`succeedsMeasure_iff_bb84Success`](../../NLQC/Papers/BluhmComplexity/BoundedWorkspaceSuccess.lean#L30) |
| Classical one-time pad for CDQS | [`cdqsPrime_arbitrary`](../../NLQC/Papers/BluhmComplexity/CDQSPrimeArbitrary.lean#L196) |
| Section 5, exact sign-rank bounds | [`exact_measure_signRank`](../../NLQC/Papers/BluhmComplexity/Simplifications.lean#L35), [`exact_cfswap_signRank`](../../NLQC/Papers/BluhmComplexity/Simplifications.lean#L48), [`exact_cfpauli_signRank`](../../NLQC/Papers/BluhmComplexity/Simplifications.lean#L57), [`exact_phase_signRank`](../../NLQC/Papers/BluhmComplexity/Simplifications.lean#L73) |

The Pauli extraction can leak information of order √ε. The printed linear security guarantee fails for this construction. The interchange proof uses one Bell pair and outputs XOR shares in a single exchange. Approximate catalysis needs one environment for all inputs. The amplification proof uses polarization and classical ramp codes, avoiding the cited quantum code's error threshold.
