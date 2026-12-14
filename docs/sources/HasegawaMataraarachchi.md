# New lower bounds for CDS and f-routing

Hasegawa & Mataraarachchi (2026) · [arXiv:2609.24291v1](https://arxiv.org/abs/2609.24291v1) · [Lean modules](../../NLQC/Papers/HasegawaMataraarachchi/)

`lake build NLQCTests.Papers.HasegawaMataraarachchi`

The formalization gives sign-rank bounds for routing and BB84 and lower bounds on the randomness of classical conditional disclosure of secrets.

| Paper result | Lean declarations |
| --- | --- |
| Routing and BB84 | [`thm_main_zero`](../../NLQC/Papers/HasegawaMataraarachchi/SignRankRouting.lean#L50), [`thm_main_one`](../../NLQC/Papers/HasegawaMataraarachchi/SignRankRouting.lean#L56), [`thm_main_exact`](../../NLQC/Papers/HasegawaMataraarachchi/SignRankRouting.lean#L62), [`fBB84_logb_signRank_le`](../../NLQC/Papers/HasegawaMataraarachchi/FBB84SignRank.lean#L115) |
| Section 3 and the CDS corollary | [`thm_cds_randomness_lower_bound`](../../NLQC/Papers/HasegawaMataraarachchi/RandomnessLowerBound.lean#L362), [`cor_cds_upp_pp`](../../NLQC/Papers/HasegawaMataraarachchi/CDSAndUPP.lean#L128) |
| Logarithmic lower bound and the equality case | [`thm_cds_randomness_lower_bound_log`](../../NLQC/Papers/HasegawaMataraarachchi/RandomnessLowerBound.lean#L426), [`cds_randomness_equality`](../../NLQC/Papers/HasegawaMataraarachchi/RandomnessLowerBound.lean#L500) |
| Appendix A, equality | [`prop_eq_upper`](../../NLQC/Papers/HasegawaMataraarachchi/EqualityCDS.lean#L212) |

The proof handles constant functions separately where the printed minimum would be over an empty set. The equality upper bound uses polynomial fingerprints.
