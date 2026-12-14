# Position-based cryptography

Chandran, Goyal, Moriarty & Ostrovsky (CRYPTO 2009) · [DOI:10.1007/978-3-642-03356-8_23](https://doi.org/10.1007/978-3-642-03356-8_23) · [Lean modules](../../NLQC/Papers/ChandranGoyalMoriartyOstrovsky/)

`lake build NLQCTests.Papers.ChandranGoyalMoriartyOstrovsky`

The classical impossibility result [R-001](https://github.com/alexmay28/NLQC_QPV/blob/main/results/R-001.md)
is formalized for a finite nonempty set of stationary verifiers in a real
normed space. Each verifier is away from the claimed position. Signals travel
at unit speed. The attackers can copy and store classical messages, share a
random tape and compute without delay.

| Result | Lean declarations |
| --- | --- |
| Place one interceptor on each path to the claimed position | [`relay_positions`](../../NLQC/Papers/ChandranGoyalMoriartyOstrovsky/ClassicalRelay.lean#L49) |
| Reproduce every reply at the same verifier and time | [`classical_relay`](../../NLQC/Papers/ChandranGoyalMoriartyOstrovsky/ClassicalRelay.lean#L74) |

An interceptor at distance $r$ from the claimed position sees each incoming
message $r$ time units early. The distance between interceptors is at most
$2r$. Each can therefore simulate a reply $r$ time units late and still
deliver it on time, since its return path is $r$ shorter.

The theorem equates the honest and relayed response functions on all
challenge streams, including silence. A reply can depend on the full
received history. The equality holds for each fixed prover tape, so any
verifier using only these timed replies sees the same transcript. The
bounded-storage protocols in the paper are outside this model.
