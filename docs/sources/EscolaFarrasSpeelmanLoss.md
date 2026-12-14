# Single-qubit loss-tolerant quantum position verification protocol secure against entangled attackers

Escolà-Farràs & Speelman (PRL 2023) · [arXiv:2212.03674v3](https://arxiv.org/abs/2212.03674v3) · [Lean modules](../../NLQC/Papers/EscolaFarrasSpeelmanLoss/)

`lake build NLQCTests.Papers.EscolaFarrasSpeelmanLoss`

For response probability η between 1/2 and 1, the optimal mean correctness in the two-basis game is βη + (1−β)(1−η), where β = cos²(π/8). A flag strategy attains it without mismatched answers.

| Paper result | Lean declarations |
| --- | --- |
| Section 2 and the conditional error estimate | [`result_section_two`](../../NLQC/Papers/EscolaFarrasSpeelmanLoss/LossyBB84.lean#L22), [`cond_wrong_gt_wrong`](../../NLQC/Papers/EscolaFarrasSpeelmanLoss/LossyBB84.lean#L163), [`lemma_D_ge_two_eta_Delta`](../../NLQC/Papers/EscolaFarrasSpeelmanLoss/LossyBB84.lean#L102) |
| Sequential repetition without pre-shared entanglement and a direct random-function bound | [`thm_sequential_repetition_noPE`](../../NLQC/Papers/EscolaFarrasSpeelmanLoss/Sequential.lean#L90), [`theorem_q_le_n_half_direct`](../../NLQC/Papers/EscolaFarrasSpeelmanLoss/RandomLoss.lean#L32) |
| Multi-basis zero-error bounds and the (5,3,2) protocol | [`pans_le_inv_m_of_perr_zero_le_five`](../../NLQC/Papers/EscolaFarrasSpeelmanLoss/MBasisFive.lean#L22), [`five_three_two_secure`](../../NLQC/Papers/EscolaFarrasSpeelmanLoss/MBasisFive.lean#L35) |
| Sign of the rounding exponent for the two parameter examples | [`holds_on_less_than_beta_exponent_pos_three`](../../NLQC/Papers/EscolaFarrasSpeelmanLoss/MBasis.lean#L253), [`holds_on_less_than_beta_exponent_pos_five`](../../NLQC/Papers/EscolaFarrasSpeelmanLoss/MBasis.lean#L267) |
| Multi-basis random-function protocol, direct bound | [`theorem_q_le_n_half_m_basis_direct`](../../NLQC/Papers/EscolaFarrasSpeelmanLoss/RandomMBasis.lean#L17) |

Conditional error divides by the response probability. The distance proof gives D ≥ 2ηΔ. The two positive exponents make the printed probability estimate vacuous in those examples. The direct bound uses a mean-response hypothesis and its own workspace budget. See also [May and Verduyn Lunel, Theorem 4](MayVerduynLunel.md).
