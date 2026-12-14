# Equivalence of non-local computation tasks beyond Clifford operations

Bluhm, Höfer, May, Speelman & Verduyn Lunel (2026) · [arXiv:2606.26354v2](https://arxiv.org/abs/2606.26354v2) · [Lean modules](../../NLQC/Papers/BluhmBeyondClifford/)

`lake build NLQCTests.Papers.BluhmBeyondClifford`

The results concern reductions between tasks given oracle access. Distinct unitary matrices can describe the same measurement basis, so nontriviality is a condition on the bases.

| Paper result | Lean declarations |
| --- | --- |
| Theorem 2, approximate equivalence of nontrivial single-qubit measurements | [`fmeasureEquivalence`](../../NLQC/Papers/BluhmBeyondClifford/MeasureEquivalence.lean#L345) |
| Bell measurement and the Clifford reductions | [`fBB84_to_fBell`](../../NLQC/Papers/BluhmBeyondClifford/FMeasureBell.lean#L112), [`fBell_to_fBB84`](../../NLQC/Papers/BluhmBeyondClifford/FMeasureBell.lean#L205), [`fBell_to_cliffordMeasure`](../../NLQC/Papers/BluhmBeyondClifford/CliffordMeasure.lean#L273), [`fBell_to_cliffordUnitary`](../../NLQC/Papers/BluhmBeyondClifford/CliffordUnitary.lean#L538) |
| Theorem 4, Clifford–diagonal–Clifford targets and the routing corollary | [`fBB84_to_beyondClifford`](../../NLQC/Papers/BluhmBeyondClifford/MeasureEquivalence.lean#L405), [`fBB84_to_route`](../../NLQC/Papers/BluhmBeyondClifford/RouteCorollary.lean#L167) |

The decoder for the reduction from the Bell task to BB84 reads the second bit for both function values. The Lean error is half the paper's diamond norm.
