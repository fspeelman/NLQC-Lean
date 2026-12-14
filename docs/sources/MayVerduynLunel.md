# Quantum gate lower bounds for loss-tolerant position verification

May & Verduyn Lunel (2026) · [arXiv:2608.16495v1](https://arxiv.org/abs/2608.16495v1) · [Lean modules](../../NLQC/Papers/MayVerduynLunel/)

`lake build NLQCTests.Papers.MayVerduynLunel`

The gate lower bound reduces a lossy BB84 attack to entanglement-assisted simultaneous messages. The transcript records the operations before the exchange.

| Paper result | Lean declarations |
| --- | --- |
| Theorem 4, BB84 loss curve and attainment | [`optimal_lossy_bb84_bound`](../../NLQC/Papers/MayVerduynLunel/LossyMoE.lean#L23), [`optimal_lossy_bb84_bound_attained`](../../NLQC/Papers/MayVerduynLunel/LossyMoE.lean#L62) |
| Theorems 8 and 10, ideal and imperfect preparation | [`reduction`](../../NLQC/Papers/MayVerduynLunel/GateReduction.lean#L36), [`reduction_imperfect`](../../NLQC/Papers/MayVerduynLunel/GateReduction.lean#L136) |
| Counterexamples to strict error and to the printed bit budget | [`reduction_strict_false`](../../NLQC/Papers/MayVerduynLunel/GateReduction.lean#L280), [`printed_bit_budget_too_small`](../../NLQC/Papers/MayVerduynLunel/GateReduction.lean#L306) |
| Section 4, boundary of the ideal-input region | [`boundaryAttack_gate`](../../NLQC/Papers/MayVerduynLunel/BoundaryAttack.lean#L353) |

The error inequalities must allow equality for perfect attacks on constant functions. Encoding the operation type, interleaving and termination gives (⌈log₂ q⌉ + 2)(2G + M) bits. The boundary attack uses the stated wire-label semantics. The proof stops before the inner-product lower bound in Corollary 11.
