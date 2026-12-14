# A single-qubit position verification protocol that is secure against multi-qubit attacks

Bluhm, Christandl & Speelman (Nature Physics 2022) · [arXiv:2104.06301v3](https://arxiv.org/abs/2104.06301v3) · [Lean modules](../../NLQC/Papers/BluhmChristandlSpeelman/)

`lake build NLQCTests.Papers.BluhmChristandlSpeelman`

The random-function estimates count qubits in each party's coherent workspace, including dilation registers. They cover routing and BB84 with a fixed function chosen before the strategy.

| Paper result | Lean declarations |
| --- | --- |
| Random-function results and the inner-product protocol | [`main_result_route_core`](../../NLQC/Papers/BluhmChristandlSpeelman/RandomRouting.lean#L40), [`second_main_result_bb84_core`](../../NLQC/Papers/BluhmChristandlSpeelman/RandomBB84.lean#L39), [`thm_intro_IP_lower_bounds`](../../NLQC/Papers/BluhmChristandlSpeelman/InnerProduct.lean#L111) |
| Conversion of routing tests and sequential repetition | [`prop_measurements_equivalent`](../../NLQC/Papers/BluhmChristandlSpeelman/PrepareMeasure.lean#L23), [`prop_repitition`](../../NLQC/Papers/BluhmChristandlSpeelman/Sequential.lean#L101), [`prop_repitition_avg`](../../NLQC/Papers/BluhmChristandlSpeelman/Sequential.lean#L157), [`thm_second_main_result`](../../NLQC/Papers/BluhmChristandlSpeelman/Sequential.lean#L130) |
| Counterexamples to the averaging and honest-noise steps | [`prop_repitition_counterexample`](../../NLQC/Papers/BluhmChristandlSpeelman/PrepareMeasure.lean#L113), [`noise_honest_printed_step_fails`](../../NLQC/Papers/BluhmChristandlSpeelman/Sequential.lean#L336) |
| Honest noise bound | [`thm_noise_robustness_honest`](../../NLQC/Papers/BluhmChristandlSpeelman/Sequential.lean#L293) |

The per-function repetition bound applies outside an exceptional set. Averaging over functions requires the exceptional probability as an extra term, as the constant-function example shows. A conditional tail bound replaces the binomial step in the honest-noise argument.
