# On sums of projections

Kruglyak, Rabanovich & Samoilenko (2002) · [DOI:10.1023/A:1020193804109](https://doi.org/10.1023/A:1020193804109) · [Lean modules](../../NLQC/Papers/KruglyakRabanovichSamoilenko/)

`lake build NLQCTests.Papers.KruglyakRabanovichSamoilenko`

For K ≥ 5 and rational α between (K − √(K² − 4K))/2 and (K + √(K² − 4K))/2, there are K orthogonal projections on a nonzero finite-dimensional space whose sum is α times the identity.

| Paper result | Lean declarations |
| --- | --- |
| Theorem 6, finite-dimensional rational case | [`projectionSumIntervalRat`](../../NLQC/Math/ProjectionSumInterval.lean#L235), [`projectionSumIntervalRatFromFive`](../../NLQC/Math/ProjectionSumInterval.lean#L239) |

The construction uses spectral tetris, complements and Naimark dilation. The full classification of possible sums is outside this proof.
