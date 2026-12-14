# Bounds on instantaneous nonlocal quantum computation

Gonzales & Chitambar (IEEE TIT 2020) · [arXiv:1810.00994v2](https://arxiv.org/abs/1810.00994v2) · [Lean modules](../../NLQC/Papers/GonzalesChitambar/)

`lake build NLQCTests.Papers.GonzalesChitambar`

Protocol U2 implements a two-qubit unitary using 8N + 1 Bell pairs. For N ≥ 1 the normalized diamond error is at most 1 − (1 − 2⁻ᴺ)³.

| Paper result | Lean declarations |
| --- | --- |
| Theorem 1, protocol success and error | [`gcProtocolU2_succWeight`](../../NLQC/Papers/GonzalesChitambar/U2Weights.lean#L605), [`twoQubitBound_U2`](../../NLQC/Papers/GonzalesChitambar/TheoremOneU2.lean#L57) |
| Corollary 1, exact implementation for dyadic angles | [`corollaryOne`](../../NLQC/Papers/GonzalesChitambar/ProtocolU2.lean#L566) |
| Theorems 2 and 3, Hermitian controlled gates and controlled-phase entropy | [`hasExactLOSCC_hermitianControlled`](../../NLQC/Papers/GonzalesChitambar/HermitianControlled.lean#L101), [`entropyLowerBound`](../../NLQC/Papers/GonzalesChitambar/EntropyLowerBound.lean#L163) |
| Cost remark, counterexample and corrected bound | [`gcCostRemark_counterexample`](../../NLQC/Papers/GonzalesChitambar/CostRemark.lean#L17), [`gcCostRemark_corrected`](../../NLQC/Papers/GonzalesChitambar/CostRemark.lean#L45) |
| Bell-pair cost at full diamond error ε for 0 < ε ≤ 2 | [`twoQubitBound_error`](../../NLQC/Papers/GonzalesChitambar/CostRemark.lean#L77) |
| Theorems 2 and 3, controlled-Z | [`controlledZ_entropy_optimal`](../../NLQC/Papers/GonzalesChitambar/ControlledZ.lean#L46) |
| Lemma 1, the locally Clifford class | [`classL_iff_locally_clifford`](../../NLQC/Papers/GonzalesChitambar/LemmaOne.lean#L640) |

The conditional failure probability in steps 2 and 3 depends on earlier outcomes. Averaging gives the stated total success probability. Integer rounding invalidates the advertised additive constant 22 in the cost remark. The corrected bound uses 30 at full diamond error ε.
