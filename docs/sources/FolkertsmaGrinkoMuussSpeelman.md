# Perfect non-local quantum computation is impossible

Folkertsma, Grinko, Muuss & Speelman (2026) · [arXiv:2609.40228](https://arxiv.org/abs/2609.40228) · [repo](https://github.com/fspeelman/NLQC) · [Lean modules](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/)

`lake build NLQCTests.Papers.FolkertsmaGrinkoMuussSpeelman`

The exact paper and the [robust companion](https://github.com/fspeelman/NLQC) cover finite-resource protocols with one simultaneous exchange. The source labels are available in the namespaces `NLQC.Results.ExactPaper` and `NLQC.Results.RobustPaper`.

| Paper result | Lean declarations |
| --- | --- |
| Exact paper, almost-everywhere impossibility for unitaries and projective measurements | [`thm_badHaarNull_ae`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/ExactPaper.lean#L56), [`thm_measHaarNull_ii_ae`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/ExactPaper.lean#L113) |
| Existence of a unitary with no finite exact implementation | [`exists_unitary_no_finite_exact_implementation`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Exact/ScalarCriticalValues.lean#L564) |
| Orbit finiteness, algebraic invariants and the explicit controlled phase | [`lem_finiteunionoforbits`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/ExactPaper.lean#L85), [`lem_algebraic_values`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/ExactPaper.lean#L90), [`thm_explicit_gate`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/ExactPaper.lean#L100) |
| Exact localization | [`cor_localizable`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/ExactPaper.lean#L132) |
| Companion Theorem A, Haar measure and resource bounds | [`thm_haar_fraction`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/RobustPaper.lean#L40), [`thm_haar_fraction_pvm`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/RobustPaper.lean#L42), [`cor_almost_every`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/RobustPaper.lean#L52) |
| Theorem B, universal approximation and the near-SWAP and near-Bell regions | [`thm_swap_haar`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/RobustPaper.lean#L60), [`cor_universal_d2`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/RobustPaper.lean#L63), [`cor_universal_pvm_explicit`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/RobustPaper.lean#L97) |
| Theorem C, free classical communication | [`lem_free_classical_compression`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/RobustPaper.lean#L113), [`cor_free_classical_haar`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/RobustPaper.lean#L141) |
| Appendix C, algebraic angles and the special case of angle one | [`thm_explicit_protocol`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/RobustPaper.lean#L199), [`thm_explicit_one_quantum_tradeoff`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/RobustPaper.lean#L282), [`thm_explicit_one_loscc_qubits`](../../NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/Results/RobustPaper.lean#L297) |

The orbit proof uses separating polynomial invariants. The exact paper's connected-component and path lemmas are also proved. The companion distinguishes the charged footprint from the quantum footprint when classical records are free. Its almost-everywhere precision bounds allow a target-dependent threshold.
