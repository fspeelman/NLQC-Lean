# Complexity of causal order structure in distributed quantum information processing and its trade-off with entanglement

Wakakuwa, Soeda & Murao (2019) · [arXiv:1810.08447v2](https://arxiv.org/abs/1810.08447v2) · [Lean modules](../../NLQC/Papers/WakakuwaSoedaMurao/)

`lake build NLQCTests.Papers.WakakuwaSoedaMurao`

The model counts the entropy of pure shared resources in one round of simultaneous classical communication. Asymptotic rates allow vanishing error.

| Paper result | Lean declarations |
| --- | --- |
| Choi-state protocol for generalized Clifford gates | [`cliffordUpper`](../../NLQC/Papers/WakakuwaSoedaMurao/ChoiCost.lean#L30) |
| Asymptotic lower bound for arbitrary unitaries and equality for generalized Clifford gates | [`asymptoticChoiLowerBound`](../../NLQC/Papers/WakakuwaSoedaMurao/ChoiAsymptotic.lean#L18), [`asymptoticCostLOSCC_cliffordForm`](../../NLQC/Papers/WakakuwaSoedaMurao/ChoiAsymptotic.lean#L67) |
| Supplement, success and failure branches of protocol (P1) | [`wsmP1Branch_success`](../../NLQC/Papers/WakakuwaSoedaMurao/TradeOff.lean#L56), [`wsmP1Branch_failure`](../../NLQC/Papers/WakakuwaSoedaMurao/TradeOff.lean#L139), [`wsmP1Branch_failure_ne`](../../NLQC/Papers/WakakuwaSoedaMurao/TradeOff.lean#L157), [`wsmP1_success_prob`](../../NLQC/Papers/WakakuwaSoedaMurao/TradeOff.lean#L189) |

The failure branch implements the negative angle −θ′. The correction in (P2) therefore uses θ + θ′. The success probability is unchanged. The full trade-off between different numbers of LOCC rounds is outside the model.
