# A Monogamy-of-Entanglement Game With Applications to Device-Independent Quantum Cryptography

Tomamichel, Fehr, Kaniewski & Wehner (NJP 2013) · [arXiv:1210.4359v3](https://arxiv.org/abs/1210.4359v3) · [Lean modules](../../NLQC/Papers/TomamichelFehrKaniewskiWehner/)

`lake build NLQCTests.Papers.TomamichelFehrKaniewskiWehner`

For the BB84 monogamy game the winning probability in n parallel rounds is exactly βⁿ, where β = cos²(π/8). The upper bound allows mixed states and POVMs. A product Breidbart strategy attains it.

| Paper result | Lean declarations |
| --- | --- |
| Section III, perfect guessing and the orthonormal-basis case | [`th_perfect_single`](../../NLQC/Papers/TomamichelFehrKaniewskiWehner/BB84.lean#L41), [`th_perfect`](../../NLQC/Papers/TomamichelFehrKaniewskiWehner/Parallel.lean#L21), [`th_gen_orthonormal`](../../NLQC/Papers/TomamichelFehrKaniewskiWehner/Parallel.lean#L32) |
| Separate error budgets and a common answer | [`th_gen_bb84_errors`](../../NLQC/Papers/TomamichelFehrKaniewskiWehner/Parallel.lean#L46), [`th_gen_bb84_common_errors`](../../NLQC/Papers/TomamichelFehrKaniewskiWehner/Parallel.lean#L61) |
| Overlap estimate in the proof of the general bound | [`th_gen_display_typo`](../../NLQC/Papers/TomamichelFehrKaniewskiWehner/Parallel.lean#L74) |
| Parallel BB84 position verification, reduction and tight bound | [`splitSuccess_eq_choi`](../../NLQC/Papers/TomamichelFehrKaniewskiWehner/BB84QPV.lean#L35), [`splitSuccess_le`](../../NLQC/Papers/TomamichelFehrKaniewskiWehner/BB84QPV.lean#L59), [`splitSuccess_attained`](../../NLQC/Papers/TomamichelFehrKaniewskiWehner/BB84QPV.lean#L121) |

The displayed overlap bound needs c^(t/2) in place of c^t. The final theorem already uses the correct exponent.

For position verification, a single channel splits the incoming qubits before the bases are known. Two local measurements then try to recover the entire string. The optimum is again βⁿ. This model allows joint operations across rounds and excludes a separate pre-shared resource between attackers. The proof does not model spacetime or bound attacks with pre-shared entanglement.
