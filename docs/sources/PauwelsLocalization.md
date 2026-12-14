# Classification of joint quantum measurements based on entanglement cost of localization

Pauwels, Pozas-Kerstjens, Del Santo & Gisin (PRX 2025) · [arXiv:2408.00831v2](https://arxiv.org/abs/2408.00831v2) · [Lean modules](../../NLQC/Papers/PauwelsLocalization/)

For the Clark scheme alone, run `lake build NLQC.Papers.PauwelsLocalization.ClarkScheme`.
The full classification checks the Vaidman certificates with `lake build NLQCTests.Papers.PauwelsLocalization`.

Theorems 1 and 2 classify two-qubit measurements within the finite blind-teleportation protocol family. The certificates concern this family, without a converse for arbitrary localization protocols.

| Paper result | Lean declarations |
| --- | --- |
| One- and three-ebit classifications | [`theorem_one`](../../NLQC/Papers/PauwelsLocalization/Classification.lean#L136), [`theorem_two`](../../NLQC/Papers/PauwelsLocalization/Classification.lean#L152) |
| Equivalence and Gram matrices | [`printed_equivalence_collapses`](../../NLQC/Papers/PauwelsLocalization/Classification.lean#L185), [`app_gram`](../../NLQC/Papers/PauwelsLocalization/Properties.lean#L314), [`e2_gram_erratum`](../../NLQC/Papers/PauwelsLocalization/Properties.lean#L329) |
| Three-qubit appendix, M₉₈ in the supplement | [`app3qubit_m98Supp_eq_local_mul`](../../NLQC/Papers/PauwelsLocalization/ThreeQubitSupplement.lean#L578), [`app3qubit_m98Supp_isoEntangled`](../../NLQC/Papers/PauwelsLocalization/ThreeQubitSupplement.lean#L675) |
| Clark scheme, indexing and cost | [`clark_failures`](../../NLQC/Papers/PauwelsLocalization/ClarkScheme.lean#L46), [`printedChainCost_single`](../../NLQC/Papers/PauwelsLocalization/ClarkScheme.lean#L220), [`chainCost_single`](../../NLQC/Papers/PauwelsLocalization/ClarkScheme.lean#L223) |
| Twisted Bell measurement in dimension d, uniqueness and the two-qubit case | [`tbsmQuditMeas_threeEbit`](../../NLQC/Papers/PauwelsLocalization/TwistedBellIntertwiner.lean#L812), [`tbsmQuditMeas_unique`](../../NLQC/Papers/PauwelsLocalization/TwistedBellUniqueness.lean#L125), [`tbsmQuditMeas_two_eq`](../../NLQC/Papers/PauwelsLocalization/TwistedBellUniqueness.lean#L380) |

Local unitaries act on the left of the basis matrix. Placing them on the right identifies the Bell and product classes. Entry (4,1) of the E₂ Gram matrix is −1/4. The fourth Alice Bloch vector of the twisted Bell basis has length 1/√2. The supplement's M₉₈ differs from the printed matrix by local S and T gates. A single Clark chain costs 2D + 1 in the formalized convention.
