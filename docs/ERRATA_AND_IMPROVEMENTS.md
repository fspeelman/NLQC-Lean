# Corrections and changes to proofs

Each link gives the paper version, the scope of the result and the Lean declarations.
A counterexample can rule out a particular construction or an intermediate claim while leaving the main theorem open.

## Counterexamples and their scope

| Paper | What fails | What remains |
| --- | --- | --- |
| [Quantum cloning game](sources/EscolaFarrasQuantumCloning.md) | The preparation test exceeds 3/4 in one round and βⁿ for every n ≥ 2, where β = cos²(π/8). | The Bell-test bounds hold. |
| [Constrained monogamy games](sources/EscolaFarrasSpeelmanConstrained.md) | At response rate 3/4 the first relaxation gives 5/8, above the three-basis game value. | Exact certificates prove the game formula. |
| [Orthogonality broadcasting](sources/GeorgeOrthogonalityBroadcasting.md) | Explicit strategies exceed the claimed upper bounds. | Whether the two optima differ remains open here. |
| [Controlled unitaries](sources/YuControlled.md) | The product order misses a rotation. Lemma 2 fails even after correcting the order. | The general conclusion of Theorem 2 remains open here. |
| [Pauli orbits](sources/PauwelsPauliOrbits.md) | The angle π/3 fails at every finite level. | The angle criterion requires a dyadic multiple of π. |
| [Complexity of non-local computation](sources/BluhmComplexity.md) | The proposed Pauli extraction can leak information of order √ε. | The reduction uses a different security bound. |
| [Routing and rank](sources/AsadiCulfMay.md) | AND violates the printed cost formula when output is charged. | The amended rank formula preserves the class inclusions. |

## Proof changes, conventions and boundary cases

| Paper | Change in the formalization |
| --- | --- |
| [Beigi and König](sources/BeigiKonig.md) | Choose an integer port count that fits the resource bound. |
| [Gonzales and Chitambar](sources/GonzalesChitambar.md) | Average conditional failure probabilities and allow for integer rounding. The additive cost constant becomes 30. |
| [Wakakuwa, Soeda and Murao](sources/WakakuwaSoedaMurao.md) | The failure angle is −θ′, so the correction uses θ + θ′. |
| [Akibue, Kato and Tani](sources/AkibueKatoTani.md) | Reverse the estimate involving ε² + δ in the proof of Theorem 2. |
| [Yang, Renner and Chiribella](sources/YangRennerChiribella.md) | The sine weights require at least two grid points for normalization. |
| [Beyond Clifford](sources/BluhmBeyondClifford.md) | Decode the second bit for both function values. |
| [BB84 monogamy game](sources/TomamichelFehrKaniewskiWehner.md) | The overlap estimate uses c^(t/2). The theorem already uses this exponent. |
| [Position verification](sources/BluhmChristandlSpeelman.md) | Include the exceptional set when averaging the repetition bound over functions. |
| [Lossy position verification](sources/EscolaFarrasSpeelmanLoss.md) | Normalize error by the response probability and keep the response and workspace assumptions explicit. |
| [Parallel repetition](sources/EscolaFarrasSpeelmanParallel.md) | The good inputs depend on the function. Bound complete score tables to account for this dependence. |
| [May and Verduyn Lunel](sources/MayVerduynLunel.md) | Allow equality in the error inequalities and encode operation types, order and termination. |
| [Measurement localization](sources/PauwelsLocalization.md) | Local unitaries act on the left. The guide also lists corrected matrix entries and resource counts. |
