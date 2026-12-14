# Asymptotic teleportation scheme as a universal programmable quantum processor

Ishizaka & Hiroshima (PRL 2008) · [arXiv:0807.4568v2](https://arxiv.org/abs/0807.4568v2) · [Lean modules](../../NLQC/Papers/IshizakaHiroshima/)

`lake build NLQCTests.Papers.IshizakaHiroshima`

The model uses maximally entangled ports and an arbitrary POVM on the sender's side.

| Paper result | Lean declarations |
| --- | --- |
| Equation (3), entanglement fidelity as a state discrimination score | [`entanglementFidelityFormula`](../../NLQC/Papers/IshizakaHiroshima/PortBased.lean#L24) |
| Upper bound F ≤ N/d² and the square-root measurement lower bound on average fidelity | [`fidelityUpperBound`](../../NLQC/Papers/IshizakaHiroshima/PortBased.lean#L33), [`averageFidelityBound`](../../NLQC/Papers/IshizakaHiroshima/PortBased.lean#L47) |

Lean defines average fidelity by (dF + 1)/(d + 1). The integral identity and the optimization over shared states are outside these results.
