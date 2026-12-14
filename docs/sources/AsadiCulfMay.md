# Rank lower bounds on non-local quantum computation

Asadi, Culf & May (ITCS 2025) · [arXiv:2402.18647v4](https://arxiv.org/abs/2402.18647v4) · [Lean modules](../../NLQC/Papers/AsadiCulfMay/)

`lake build NLQCTests.Papers.AsadiCulfMay`

The routing bounds use Schmidt rank and a root-fidelity condition. The communication model for quantum nondeterminism charges the output bit.

| Paper result | Lean declarations |
| --- | --- |
| Routing and BB84 rank bounds | [`rankBound`](../../NLQC/Papers/AsadiCulfMay/RankBound.lean#L78), [`fBB84_nondetRank_bound`](../../NLQC/Papers/AsadiCulfMay/RankBound.lean#L199) |
| CDS-to-routing reduction used in the rank bounds, including the perfect case | [`exists_route_bit`](../../NLQC/Core/CDQS/CDSRoute.lean#L74), [`perfect_route_of_cds`](../../NLQC/Core/CDQS/CDSRoute.lean#L185) |
| CDS and asymptotic class inclusions | [`ppCDS_nondetRank`](../../NLQC/Papers/AsadiCulfMay/CDSBounds.lean#L36), [`pcCDS_nondetRank`](../../NLQC/Papers/AsadiCulfMay/CDSBounds.lean#L43), [`pCDS_subset`](../../NLQC/Papers/AsadiCulfMay/ClassInclusion.lean#L71), [`pFR_subset`](../../NLQC/Papers/AsadiCulfMay/ClassInclusion.lean#L91) |
| Quantum CDS consequences of the routing rank bound | [`cdqs_support_matrix`](../../NLQC/Papers/AsadiCulfMay/QuantumCDS.lean#L25), [`cdqs_eq_bits`](../../NLQC/Papers/AsadiCulfMay/QuantumCDS.lean#L49), [`cdqs_disjointness`](../../NLQC/Papers/AsadiCulfMay/QuantumCDS.lean#L57) |
| Section 5, greater-than and its negation | [`rank_notGtPattern_ge`](../../NLQC/Papers/AsadiCulfMay/Applications.lean#L50), [`rank_notGt_le`](../../NLQC/Papers/AsadiCulfMay/Applications.lean#L66), [`FRone_gt`](../../NLQC/Papers/AsadiCulfMay/Applications.lean#L204) |
| Nondeterministic rank and communication cost | [`qnp_eq_ite`](../../NLQC/Math/QuantumNondetLower.lean#L1020), [`qnp_andBit`](../../NLQC/Math/QuantumNondetLower.lean#L765) |
| Appendix, constant entanglement lower bound | [`appendixOmegaOne_holds`](../../NLQC/Papers/AsadiCulfMay/RoutingOmegaOne.lean#L641) |

The negated greater-than pattern has minimum rank N−1. For a zero row and a zero column the charged-output formula uses ⌈log₂(rank + 1)⌉ + 1. AND witnesses the difference. The appendix mutual information uses the dimension of the input Q in 2 log₂ d_Q. The class inclusions survive these corrections.

## Quantum disclosure

For a perfectly private qubit disclosure protocol with correctness error
below $1/2$ in half diamond norm, the routing reduction gives a nonnegative
matrix supported exactly on the true inputs. Its rank is at most $D^4$ for
resource Schmidt rank $D$. For equality and disjointness on $n$ bits, the
matrix has rank $2^n$, so $\log_2 D \ge n/4$. This corollary concerns a
pure shared state and allows arbitrary finite message dimensions.
