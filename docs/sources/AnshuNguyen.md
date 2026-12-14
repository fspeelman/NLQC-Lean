# A simple proof of unitary parallelization via port-based teleportation

Anshu & Nguyen (2026) · [arXiv:2610.30761v1](https://arxiv.org/abs/2610.30761v1) · [Lean modules](../../NLQC/Papers/AnshuNguyen/)

`lake build NLQCTests.Papers.AnshuNguyen`

The formalization covers the reflection protocol and a register circuit for its coherent implementation.

| Paper result | Lean declarations |
| --- | --- |
| Section 2, Lemma 3, full diamond error at most 2(d²−1)/N | [`diamondNorm_reflectionChannel_sub_le`](../../NLQC/Core/PBT/PortBasedReflection.lean#L409) |
| Claim 3.3, spectrum of the transposition sum | [`exists_int_of_transpositionSum_mulVec`](../../NLQC/Math/TranspositionSum.lean#L281) |
| Lemma 4 and Theorem 1, circuit accuracy and depth | [`diamondError_pbtCircuitPBT_le`](../../NLQC/Core/PBT/PortBasedReflectionCircuit.lean#L487), [`circuitDepth_pbtReflCircuit_sampleExp`](../../NLQC/Core/PBT/PortBasedReflectionCircuit.lean#L552), [`circuitCostDepth_pbtReflCircuit_le`](../../NLQC/Core/PBT/PortBasedReflectionCircuit.lean#L526) |

The circuit counts register operations. The cost bound takes the depths of the primitives as inputs. Corollary 2 also needs preparation of the Choi states and a reduction to unitary parallelization. Those steps are outside the formalization.
