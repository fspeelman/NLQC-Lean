# Lower bounds on non-local computation from controllable correlation

Cleve & May (2026) · [arXiv:2602.00255v4](https://arxiv.org/abs/2602.00255v4) · [Lean modules](../../NLQC/Papers/CleveMay/)

`lake build NLQCTests.Papers.CleveMay`

Theorem 15 bounds the shared entanglement by a difference of mutual informations. The formalization treats pure resources and entanglement of formation for mixed resources.

| Paper result | Lean declarations |
| --- | --- |
| Zero error and robust bounds | [`resourceEntropy_ge_controllableCorrelation`](../../NLQC/Papers/CleveMay/CleveMay.lean#L302), [`resourceEntropy_ge_controllableCorrelation_robust`](../../NLQC/Papers/CleveMay/CleveMayRobust.lean#L579), [`entanglementOfFormation_ge_controllableCorrelation_robust`](../../NLQC/Papers/CleveMay/CleveMayRobust.lean#L687) |
| Gate examples and local equivalence | [`iSWAP_entropy_sandwich`](../../NLQC/Papers/CleveMay/CleveMayGates.lean#L640), [`DCNOT_entropy_sandwich`](../../NLQC/Papers/CleveMay/CleveMayGates.lean#L654), [`resourceEntropy_ge_cartan_localEquiv`](../../NLQC/Papers/CleveMay/CleveMayLocal.lean#L188) |

The robust proof projects onto the pure target and gives an explicit continuity term. Theorem 18 on controllable entanglement and the numerical optimization of the gate table are outside these proofs.
