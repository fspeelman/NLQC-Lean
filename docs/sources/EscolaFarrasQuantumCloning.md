# A quantum cloning game with applications to quantum position verification

Escolà-Farràs, Colisson Palais & Speelman (TQC 2025) · [arXiv:2410.22157v1](https://arxiv.org/abs/2410.22157v1) · [Lean modules](../../NLQC/Papers/EscolaFarrasQuantumCloning/)

`lake build NLQCTests.Papers.EscolaFarrasQuantumCloning`

The routing application uses two different tests. The Bell test projects onto a maximally entangled pair. The prepare-and-measure test checks a returned BB84 qubit in its preparation basis.

| Paper result | Lean declarations |
| --- | --- |
| Cloning game, multiple parties and parallel repetition | [`thm_w_k_parties_EPR`](../../NLQC/Papers/EscolaFarrasQuantumCloning/KParty.lean#L24), [`thm_optimal2QCGparallel`](../../NLQC/Papers/EscolaFarrasQuantumCloning/Parallel.lean#L23) |
| One-round routing without pre-shared entanglement | [`thm_routing_3_4_bell`](../../NLQC/Papers/EscolaFarrasQuantumCloning/TwoParty.lean#L51), [`thm_routing_3_4_prepareMeasure_fails`](../../NLQC/Papers/EscolaFarrasQuantumCloning/TwoParty.lean#L60), [`thm_routing_3_4_prepareMeasure_value`](../../NLQC/Papers/EscolaFarrasQuantumCloning/TwoParty.lean#L73) |
| Parallel routing, operational counterexample and purified bound | [`thm_routing_n_parallel_false_two`](../../NLQC/Papers/EscolaFarrasQuantumCloning/RoutingParallelErratum.lean#L20), [`thm_routing_n_parallel_false`](../../NLQC/Papers/EscolaFarrasQuantumCloning/RoutingParallelErratum.lean#L31), [`thm_routing_n_parallel_purified`](../../NLQC/Papers/EscolaFarrasQuantumCloning/RoutingParallelErratum.lean#L42) |

The one-round Bell-test value is 3/4. The printed preparation test has value β = cos²(π/8). Two rounds admit an attack with success 457057/627264 > β². Combining it with single rounds refutes the preparation-test bound βⁿ for every n ≥ 2. The Bell-test upper bound survives. These results do not prove random-oracle security.
