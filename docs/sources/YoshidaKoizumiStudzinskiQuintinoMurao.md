# One-to-one correspondence between deterministic port-based teleportation and unitary estimation

Yoshida, Koizumi, Studziński, Quintino & Murao (IEEE TIT 2026) · [arXiv:2408.11902v3](https://arxiv.org/abs/2408.11902v3) · [Lean modules](../../NLQC/Papers/YoshidaKoizumiStudzinskiQuintinoMurao/)

`lake build NLQCTests.Papers.YoshidaKoizumiStudzinskiQuintinoMurao`

For the Young-diagram incidence matrix R, the two score matrices are RᵀR/d² and RRᵀ/d².

| Paper result | Lean declarations |
| --- | --- |
| Lemmas 10 and 11, achievable teleportation fidelity and estimation matrix entries | [`scoreU_optPBT_ge`](../../NLQC/Core/PBT/OptimizedPBT.lean#L682), [`youngIncidence_mul_transpose_apply`](../../NLQC/Math/YoungIncidence.lean#L95) |
| Appendix D, transfer of Rayleigh quotients between the two Gram matrices | [`dotProduct_mul_transpose_mulVec_le_gramTransferVec`](../../NLQC/Math/GramRayleighTransfer.lean#L71) |
| Corollary 3, finite trial weights and a protocol bound | [`exists_pbtTrialVec_le_sq`](../../NLQC/Math/YoungTrialWeights.lean#L606), [`exists_optPBT_fullDiamond_le`](../../NLQC/Core/PBT/OptimizedPBTBound.lean#L22) |

The matrix comparison works in both directions. Theorem 1 also requires optimality over physical protocols, which is outside the proof. The Lean transfer handles zero denominators separately.
