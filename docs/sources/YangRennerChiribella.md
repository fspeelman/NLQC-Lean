# Optimal universal programming of unitary gates

Yang, Renner & Chiribella (PRL 2020) · [arXiv:2007.10363v3](https://arxiv.org/abs/2007.10363v3) · [Lean modules](../../NLQC/Papers/YangRennerChiribella/)

`lake build NLQCTests.Papers.YangRennerChiribella`

The formalization covers a one-parameter lower bound on pure-program dimension and the finite matrix estimates in Appendix B.

| Paper result | Lean declarations |
| --- | --- |
| Equation (3), exponent 1/2 for all d ≥ 2 | [`programDim_ge`](../../NLQC/Papers/YangRennerChiribella/ProgramCost.lean#L37), [`logb_programDim_ge`](../../NLQC/Papers/YangRennerChiribella/ProgramCost.lean#L49) |
| Theorem 2, trial vector and score matrix | [`exists_yrcTrialVec`](../../NLQC/Math/YoungTrialWeights.lean#L714), [`yrcScoreMatrix_eq`](../../NLQC/Math/YoungIncidence.lean#L335) |
| Appendix B, boundary case for the sine weights | [`sineTrialWeight_one`](../../NLQC/Math/SineTrialWeights.lean#L93) |

Theorem 1 is stated as `TheoremOne`. Its full exponent (d²−1)/2 is unproved here. At grid size one, the printed weight is 2 and fails normalization. The sine construction requires at least two grid points. The matrix estimate alone does not construct the measure-and-operate channel.
