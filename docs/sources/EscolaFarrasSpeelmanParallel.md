# Quantum position verification in one shot: parallel repetition of the f-BB84 and f-routing protocols

Escolà-Farràs & Speelman (2025) · [arXiv:2503.09544v1](https://arxiv.org/abs/2503.09544v1) · [Lean modules](../../NLQC/Papers/EscolaFarrasSpeelmanParallel/)

`lake build NLQCTests.Papers.EscolaFarrasSpeelmanParallel`

The bounds concern random functions and bounded coherent workspaces. The BB84 result uses a common answer. The two routing results differ in the verifier's test.

| Paper result | Lean declarations |
| --- | --- |
| One round and the parallel BB84 estimate | [`lemma_w_FS_single`](../../NLQC/Papers/EscolaFarrasSpeelmanParallel/SingleRound.lean#L90), [`coro_1_round_direct`](../../NLQC/Papers/EscolaFarrasSpeelmanParallel/RandomOneRound.lean#L20), [`thm_main_bb84_parallel_direct`](../../NLQC/Papers/EscolaFarrasSpeelmanParallel/Parallel.lean#L144) |
| Explicit 3.6% error tolerance for common-answer f-BB84 | [`bb84_error_patterns_036`](../../NLQC/Papers/EscolaFarrasSpeelmanParallel/ErrorTolerance.lean#L42), [`parallel_bb84_036`](../../NLQC/Papers/EscolaFarrasSpeelmanParallel/ErrorTolerance.lean#L78) |
| Parallel routing with a purified Bell test | [`thm_main_routing_parallel_direct`](../../NLQC/Papers/EscolaFarrasSpeelmanParallel/Parallel.lean#L154) |
| Printed prepare-and-measure test, all rounds correct | [`thm_main_routing_prepareMeasure_parallel_direct`](../../NLQC/Papers/EscolaFarrasSpeelmanParallel/PrepareMeasure.lean#L29) |
| Counting step in the parallel proof | [`rounding_count_step_fails`](../../NLQC/Papers/EscolaFarrasSpeelmanParallel/Parallel.lean#L166) |

The set of good inputs can depend on the function. Counting it as fixed misses a union over choices. Lean bounds whole score tables directly, with explicit budget and probability conditions. The Bell-test estimate cannot be substituted for the printed test. See the [cloning game counterexample](EscolaFarrasQuantumCloning.md).

## A concrete error rate

With $m$ rounds and at most $r$ errors, $250r \le 9m$ suffices for
$|B_r|\cos^{2m}(\pi/8) \le (499/500)^m$. The proof weights error patterns
by independent flips of probability $1/27$ and uses an exact rational comparison.

For uniform random functions from two $n$-bit inputs to $m$ basis bits,
assume $1125 \le m \le n$, $m \le 100k$ and $2q+k+1 \le n$.
The fraction of functions for which a $q$-qubit workspace strategy succeeds
with probability greater than $16(499/500)^m$ is at most
$\exp(-4^n \cdot 4(499/500)^m)$. The attackers must return identical
strings. This rate concerns f-BB84 only.
