# A complexity theory for non-local quantum computation

Bluhm, Höfer, May, Stasiuk, Verduyn Lunel & Yuen (Quantum 2026) · [arXiv:2505.23893v3](https://arxiv.org/abs/2505.23893v3) · [Lean modules](../../NLQC/Papers/BluhmComplexity/)

`lake build NLQCTests.Papers.BluhmComplexity`

The reductions compare routing, measurement and conditional disclosure of quantum secrets (CDQS). The hypotheses specify the error and resource model for each direction.

| Paper result | Lean declarations |
| --- | --- |
| Theorem 1, Hadamard measurement and routing | [`thm_measureandroute`](../../NLQC/Papers/BluhmComplexity/Equivalence.lean#L122), [`cdqs_cycle`](../../NLQC/Papers/BluhmComplexity/Equivalence.lean#L139) |
| Reductions in both directions, with resource copy counts and error bounds | [`routing_cdqs_equivalence`](../../NLQC/Papers/BluhmComplexity/Equivalence.lean#L148), [`routing_measure_equivalence`](../../NLQC/Papers/BluhmComplexity/Equivalence.lean#L158) |
| Routing and Hadamard measurement with explicit log Schmidt-rank budgets | [`routing_measure_budgets`](../../NLQC/Papers/BluhmComplexity/RankBudgets.lean#L33), [`exact_routing_iff_measure_rank_one`](../../NLQC/Papers/BluhmComplexity/RankBudgets.lean#L54) |
| Routing and perfectly private quantum disclosure with the same shared state | [`route_to_private_cdqs`](../../NLQC/Papers/BluhmComplexity/PerfectRouting.lean#L25), [`routing_iff_private_cdqs`](../../NLQC/Papers/BluhmComplexity/PerfectRouting.lean#L60) |
| Coherent tasks and the interchange reduction | [`cfswap_to_route`](../../NLQC/Papers/BluhmComplexity/Coherent.lean#L417), [`distinguish_success`](../../NLQC/Papers/BluhmComplexity/Interchange.lean#L522) |
| Pauli to CDQS, security bound and counterexample | [`thm_PaulitoCDQS`](../../NLQC/Papers/BluhmComplexity/PauliToCDQS.lean#L420), [`pauliCDQS_printed_security_false`](../../NLQC/Papers/BluhmComplexity/LeakageSharpness.lean#L520) |
| Approximate catalysis, a common environment | [`exists_uniform_final_env`](../../NLQC/Papers/BluhmComplexity/ApproxCatalysis.lean#L38) |
| CDQS amplification, linear overhead | [`cdqsAmplification`](../../NLQC/Papers/BluhmComplexity/CDQSAmplificationLinear.lean#L19), [`cdqsAmplificationFullNorm`](../../NLQC/Papers/BluhmComplexity/CDQSAmplificationLinear.lean#L81) |
| BB84 success probability for bounded workspaces | [`succeedsMeasure_iff_bb84Success`](../../NLQC/Papers/BluhmComplexity/BoundedWorkspaceSuccess.lean#L30) |
| Classical one-time pad for CDQS | [`cdqsPrime_arbitrary`](../../NLQC/Papers/BluhmComplexity/CDQSPrimeArbitrary.lean#L196) |
| Section 5, exact sign-rank bounds | [`exact_measure_signRank`](../../NLQC/Papers/BluhmComplexity/Simplifications.lean#L35), [`exact_cfswap_signRank`](../../NLQC/Papers/BluhmComplexity/Simplifications.lean#L48), [`exact_cfpauli_signRank`](../../NLQC/Papers/BluhmComplexity/Simplifications.lean#L57), [`exact_phase_signRank`](../../NLQC/Papers/BluhmComplexity/Simplifications.lean#L73) |

The Pauli extraction can leak information of order √ε. The printed linear security guarantee fails for this construction. The interchange proof uses one Bell pair and outputs XOR shares in a single exchange. Approximate catalysis needs one environment for all inputs. The amplification proof uses polarization and classical ramp codes, avoiding the cited quantum code's error threshold.

## Resource costs for routing

A budget $q$ permits a pure resource of Schmidt rank at most $2^q$. For
routing and Hadamard measurement, doubling $q$ suffices in either direction.
Both error functions vanish at zero, including when $q=0$.

For a finite nonempty secret register, the direct reduction sends Alice's
outgoing message and Bob's retained register to the referee. If routing to
Alice is perfect on false inputs, those two registers are independent of
the secret. Conversely, perfect privacy allows perfect recovery by Alice.
The two tasks have the same feasibility for each shared state, copy count
and true-input error. The four-copy qubit reduction above also allows
nonzero error on false inputs. Neither equivalence bounds message length.
