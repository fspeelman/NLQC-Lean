# Optimal port-based teleportation

Mozrzymas, Studziński, Strelchuk & Horodecki (NJP 2018) · [arXiv:1707.08456v1](https://arxiv.org/abs/1707.08456v1) · [Lean modules](../../NLQC/Papers/MozrzymasStudzinskiStrelchukHorodecki/)

`lake build NLQCTests.Papers.MozrzymasStudzinskiStrelchukHorodecki`

Lean constructs a deterministic port-based teleportation protocol for a given vector of Young-diagram weights.

| Paper result | Lean declarations |
| --- | --- |
| Fidelity formula and spectrum of the signal Gram operator | [`scoreU_genChannel_opResource`](../../NLQC/Core/PBT/PortBasedOperatorResource.lean#L160), [`portGram_mul_gramBlock`](../../NLQC/Core/PBT/PortGram.lean#L720), [`gramEigen_eq`](../../NLQC/Core/PBT/PortGram.lean#L846) |
| Resource state, covariance and achievable fidelity in the first main theorem | [`isUnitVector_optResource`](../../NLQC/Core/PBT/OptimizedPBT.lean#L569), [`isUnitarilyCovariant_optPBT`](../../NLQC/Core/PBT/OptimizedPBTCovariance.lean#L304), [`scoreU_optPBT_ge`](../../NLQC/Core/PBT/OptimizedPBT.lean#L682) |

The quadratic form is a lower bound on achievable fidelity. The dual semidefinite program and the matching optimality proof are outside the formalization.
