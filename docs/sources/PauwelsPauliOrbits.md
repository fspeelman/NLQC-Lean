# Symmetric Localizable Multipartite Quantum Measurements from Pauli Orbits

Pauwels, Branciard, Pozas-Kerstjens & Gisin (PRA 2026) · [arXiv:2509.01851v2](https://arxiv.org/abs/2509.01851v2) · [Lean modules](../../NLQC/Papers/PauwelsPauliOrbits/)

`lake build NLQCTests.Papers.PauwelsPauliOrbits`

The formalization covers tetrahedral orbit bases, Clifford levels, and localization in the specified teleportation schemes.

| Paper result | Lean declarations |
| --- | --- |
| Two-qubit family and Table 1 | [`orbitU_cyrilVec_mem_iff_dyadic`](../../NLQC/Papers/PauwelsPauliOrbits/TwoQubit.lean#L284), [`orbitU_cyrilVec_pi_div_three_not_mem`](../../NLQC/Papers/PauwelsPauliOrbits/TwoQubit.lean#L310), [`tableOne_exact`](../../NLQC/Papers/PauwelsPauliOrbits/TwoQubit.lean#L507) |
| Localization and three-qubit examples | [`orbitBasis_localizes_one`](../../NLQC/Papers/PauwelsPauliOrbits/Localizability.lean#L134), [`orbitBasis_localizes_two`](../../NLQC/Papers/PauwelsPauliOrbits/Localizability.lean#L159), [`regular_exactLevel`](../../NLQC/Papers/PauwelsPauliOrbits/ThreeQubit.lean#L161) |
| Qudit construction | [`czartowski_orthonormal_iff`](../../NLQC/Papers/PauwelsPauliOrbits/Qudit.lean#L179) |
| Bloch vectors of the two-qubit family | [`bloch_cyrilVec`](../../NLQC/Papers/PauwelsPauliOrbits/BlochVectors.lean#L298) |

The angle condition for a finite level is dyadic θ/π. The rational example θ = π/3 fails at every level. The composition argument uses the diagonal subgroup of each level. The qudit Fourier matrix includes the normalization 1/√d.
