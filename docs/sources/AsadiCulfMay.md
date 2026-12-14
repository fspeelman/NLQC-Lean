# Rank lower bounds on non-local quantum computation

Asadi, Culf & May (ITCS 2025) · [arXiv:2402.18647v4](https://arxiv.org/abs/2402.18647v4) · [Lean modules](../../NLQC/Papers/AsadiCulfMay/)

`lake build NLQCTests.Papers.AsadiCulfMay`

The routing bounds use Schmidt rank and a root-fidelity condition. The communication model for quantum nondeterminism charges the output bit.

| Paper result | Lean declarations |
| --- | --- |
| Routing and BB84 rank bounds | [`rankBound`](../../NLQC/Papers/AsadiCulfMay/RankBound.lean#L78), [`fBB84_nondetRank_bound`](../../NLQC/Papers/AsadiCulfMay/RankBound.lean#L199) |
| CDS-to-routing reduction used in the rank bounds, including the perfect case | [`exists_route_bit`](../../NLQC/Core/CDQS/CDSRoute.lean#L74), [`perfect_route_of_cds`](../../NLQC/Core/CDQS/CDSRoute.lean#L185) |
| CDS and asymptotic class inclusions | [`ppCDS_nondetRank`](../../NLQC/Papers/AsadiCulfMay/CDSBounds.lean#L36), [`pcCDS_nondetRank`](../../NLQC/Papers/AsadiCulfMay/CDSBounds.lean#L43), [`pCDS_subset`](../../NLQC/Papers/AsadiCulfMay/ClassInclusion.lean#L71), [`pFR_subset`](../../NLQC/Papers/AsadiCulfMay/ClassInclusion.lean#L91) |
| Section 5, greater-than and its negation | [`rank_notGtPattern_ge`](../../NLQC/Papers/AsadiCulfMay/Applications.lean#L50), [`rank_notGt_le`](../../NLQC/Papers/AsadiCulfMay/Applications.lean#L66), [`FRone_gt`](../../NLQC/Papers/AsadiCulfMay/Applications.lean#L204) |
| Nondeterministic rank and communication cost | [`qnp_eq_ite`](../../NLQC/Math/QuantumNondetLower.lean#L1020), [`qnp_andBit`](../../NLQC/Math/QuantumNondetLower.lean#L765) |
| Appendix, constant entanglement lower bound | [`appendixOmegaOne_holds`](../../NLQC/Papers/AsadiCulfMay/RoutingOmegaOne.lean#L641) |

The negated greater-than pattern has minimum rank N−1. For a zero row and a zero column the charged-output formula uses ⌈log₂(rank + 1)⌉ + 1. AND witnesses the difference. The appendix mutual information uses the dimension of the input Q in 2 log₂ d_Q. The class inclusions survive these corrections.
