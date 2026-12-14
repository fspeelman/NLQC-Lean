# Arbitrarily Loss-Tolerant Quantum Position Verification in a Single Execution

Escolà-Farràs, Škorić & Speelman (2026) · [arXiv:2606.25037v2](https://arxiv.org/abs/2606.25037v2) · [Lean modules](../../NLQC/Papers/EscolaFarrasSkoricSpeelman/)

`lake build NLQCTests.Papers.EscolaFarrasSkoricSpeelman`

The main theorem concerns parallel BB84 with commitments. The strategy model uses finite classical records and a bounded quantum workspace.

| Paper result | Lean declarations |
| --- | --- |
| Strategy reduction and normal form | [`lem_strategy_form`](../../NLQC/Papers/EscolaFarrasSkoricSpeelman/CommittedParallel.lean#L37), [`eq_acceptance_normal_form`](../../NLQC/Papers/EscolaFarrasSkoricSpeelman/CommittedParallel.lean#L50) |
| Committed parallel protocol, including the mixed-state and shared-randomness case | [`thm_main`](../../NLQC/Papers/EscolaFarrasSkoricSpeelman/CommittedParallel.lean#L261), [`thm_main_mixed`](../../NLQC/Papers/EscolaFarrasSkoricSpeelman/CommittedParallel.lean#L304) |
| Sequential commitment and conditional soundness | [`lem_seq_one_round`](../../NLQC/Papers/EscolaFarrasSkoricSpeelman/Sequential.lean#L45), [`thm_seq_soundness`](../../NLQC/Papers/EscolaFarrasSkoricSpeelman/Sequential.lean#L54) |

The finite-outcome proof uses reweighting to retain the commitments, register splits and final measurements. The sequential bound conditions on the history.
