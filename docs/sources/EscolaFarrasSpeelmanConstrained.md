# Lossy-and-Constrained Extended Non-Local Games with Applications to Quantum Cryptography

Escolà-Farràs & Speelman (Quantum 2025) · [arXiv:2405.13717v2](https://arxiv.org/abs/2405.13717v2) · [Lean modules](../../NLQC/Papers/EscolaFarrasSpeelmanConstrained/)

These targets skip the large SDP certificates. Choose the one you need.

```sh
lake build NLQC.Papers.EscolaFarrasSpeelmanConstrained.ThreeBases
lake build NLQC.Papers.EscolaFarrasSpeelmanConstrained.LocalGuessing
lake build NLQC.Core.Games.LossBB84Game
```

The exact upper bound requires the large six-state certificates. To check the entire paper, run `lake build NLQCTests.Papers.EscolaFarrasSpeelmanConstrained`.

For 1/3 ≤ η ≤ 1, the optimal three-basis success probability is the piecewise-linear curve through (1/3, 1/3), (2/3, (1 + 1/√2)/3) and (1, (1 + 1/√3)/2).

| Paper result | Lean declarations |
| --- | --- |
| Three-basis game, upper bound and attainment | [`result_3_bases_holds`](../../NLQC/Papers/EscolaFarrasSpeelmanConstrained/ThreeBasesExact.lean#L83), [`result_3_bases_attained`](../../NLQC/Papers/EscolaFarrasSpeelmanConstrained/ThreeBases.lean#L97), [`result_3_bases_value`](../../NLQC/Papers/EscolaFarrasSpeelmanConstrained/ThreeBasesExact.lean#L91) |
| First semidefinite relaxation at η = 3/4 | [`level_one_value_three_quarters`](../../NLQC/Papers/EscolaFarrasSpeelmanConstrained/ThreeBasesLevels.lean#L57), [`level_one_exceeds_curve`](../../NLQC/Papers/EscolaFarrasSpeelmanConstrained/ThreeBasesLevels.lean#L82) |
| Local guessing | [`prop_bound_local_guess`](../../NLQC/Papers/EscolaFarrasSpeelmanConstrained/LocalGuessing.lean#L18) |
| Two-basis game with response and error constraints | [`isLossConstrainedBound_lossConstrainedValue`](../../NLQC/Core/Games/LossBB84Game.lean#L736) |

The first relaxation has value 5/8 at η = 3/4, strictly above the game curve. The paper's formula for the game holds. Lean checks the upper bound with exact certificates. The local guessing proof pairs complementary masks to repair the overlap argument.
