# Asymptotic performance of port-based teleportation

Christandl, Leditzky, Majenz, Smith, Speelman & Walter (CMP 2021) · [arXiv:1809.10751v2](https://arxiv.org/abs/1809.10751v2) · [Lean modules](../../NLQC/Papers/ChristandlLeditzkyMajenzSmithSpeelmanWalter/)

`lake build NLQCTests.Papers.ChristandlLeditzkyMajenzSmithSpeelmanWalter`

The formalization covers finite-dimensional ingredients for deterministic port-based teleportation.

| Paper result | Lean declarations |
| --- | --- |
| Singlet bound, eigenvalues on the Gram side | [`portGram_mul_gramBlock`](../../NLQC/Core/PBT/PortGram.lean#L720), [`gramEigen_eq`](../../NLQC/Core/PBT/PortGram.lean#L846) |
| Weighted protocols, achievable fidelity and covariance | [`scoreU_optPBT_ge`](../../NLQC/Core/PBT/OptimizedPBT.lean#L682), [`isUnitarilyCovariant_optPBT`](../../NLQC/Core/PBT/OptimizedPBTCovariance.lean#L304) |
| Covariant channels, normalized diamond error equals one minus entanglement fidelity | [`diamondError_eq_one_sub_scoreU_of_covariant`](../../NLQC/Core/Channels/CovariantChannelDiamondEq.lean#L33) |

The finite protocol bounds do not establish the asymptotic converse, the full optimization formula or the probabilistic case.
