# NLQC-Lean

This Lean 4 library formalizes selected results from 31 papers on non-local
quantum computation (NLQC), quantum position verification (QPV),
port-based teleportation and measurement localization.

- **Find a theorem** in the [NLQC/QPV results index](docs/RESULTS.md), or choose a paper below. The guides link directly to the statements and identify changes in assumptions or conclusions.
- **Check a correction** in the [corrections guide](docs/ERRATA_AND_IMPROVEMENTS.md). It distinguishes counterexamples to statements from gaps in proofs.
- **Compare resource bounds** using the [guide to protocols, error and entanglement](docs/CONVENTIONS.md).

## Build one result or paper

Install [Elan](https://github.com/leanprover/elan) and Git. From the repository
root, run `lake exe mathlib/cache get` once to download prebuilt Mathlib files.
Lean and Mathlib are pinned to v4.36.0.

**Start with the file you want.** Lake builds its imports automatically. A bare
`lake build` builds the whole library, including the slow SDP certificates.

```sh
# One theorem file, using its path from the results index
lake build NLQC/Papers/TomamichelFehrKaniewskiWehner/BB84QPV.lean

# One paper, including axiom checks for its linked declarations
lake build NLQCTests.Papers.GonzalesChitambar
```

Each paper guide below has its own build command. Only the
[constrained games](docs/sources/EscolaFarrasSpeelmanConstrained.md) paper
test needs the large six-state SDP certificates. For that paper, the attaining
strategy alone builds with `lake build NLQC.Papers.EscolaFarrasSpeelmanConstrained.ThreeBases`.
The [measurement classification guide](docs/sources/PauwelsLocalization.md)
also gives a smaller target that skips the Vaidman certificates.

## Use a theorem in Lean

Gonzales and Chitambar give a protocol for an arbitrary two-qubit unitary.
For every integer $N \geq 1$, it uses $8N+1$ Bell pairs and has normalized
diamond error at most $1-(1-2^{-N})^3$. The definition
[`TwoQubitBound`](NLQC/Papers/GonzalesChitambar/TheoremOneU2.lean#L21) states the
bound. The theorem `twoQubitBound_U2` proves it.

In a Lean file, import the module that contains the result. The following
commands display the proposition, the type of its proof and its axiom dependencies.

```lean
import NLQC.Papers.GonzalesChitambar.TheoremOneU2

#print NLQC.Papers.GonzalesChitambar.TwoQubitBound
#check NLQC.Papers.GonzalesChitambar.twoQubitBound_U2
#print axioms NLQC.Papers.GonzalesChitambar.twoQubitBound_U2
```

## Build the library and tests

```sh
lake build NLQC NLQCTests
python3 scripts/check_links.py
```

A full build checks large certificates. Allow about 30 GB of free space for
the toolchain, dependencies and build files. On machines with limited memory,
use `LEAN_NUM_THREADS=2 lake build NLQC NLQCTests`.

The Python script (Python 3.9+) checks local documentation links and confirms
that the [paper tests](NLQCTests/Papers/) cover the linked declarations. The
library includes the certificate data and their Lean proofs. No search
software or numerical solver is needed to verify them.

The [paper modules](NLQC/Papers/) use shared [quantum-information definitions
and proofs](NLQC/Core/) and [mathematical lemmas](NLQC/Math/).
Import individual modules directly. The root module `NLQC` has no imports.

## Papers and theorem maps (31)

### Impossibility & Low-Error NLQC Lower Bounds (1)
| Paper | Reference | Code | Theorems |
|---|---|---|---|
| **Folkertsma, Grinko, Muuss & Speelman (2026)** — *Perfect non-local quantum computation is impossible* (+ robust companion) | [arXiv:2609.40228](https://arxiv.org/abs/2609.40228) · [repo](https://github.com/fspeelman/NLQC) | [Lean](NLQC/Papers/FolkertsmaGrinkoMuussSpeelman/) | [Guide](docs/sources/FolkertsmaGrinkoMuussSpeelman.md) |

### NLQC Upper Bounds, Controlled Unitaries & Port-Based Teleportation (9)
| Paper | Reference | Code | Theorems |
|---|---|---|---|
| **Ishizaka & Hiroshima (PRL 2008)** — *Asymptotic teleportation scheme as a universal programmable quantum processor* | [arXiv:0807.4568v2](https://arxiv.org/abs/0807.4568v2) | [Lean](NLQC/Papers/IshizakaHiroshima/) | [Guide](docs/sources/IshizakaHiroshima.md) |
| **Beigi & König (NJP 2011)** — *Simplified instantaneous non-local quantum computation with applications to position-based cryptography* | [arXiv:1101.1065v3](https://arxiv.org/abs/1101.1065v3) | [Lean](NLQC/Papers/BeigiKonig/) | [Guide](docs/sources/BeigiKonig.md) |
| **Yu, Griffiths & Cohen (PRA 2012)** — *Fast protocols for local implementation of bipartite nonlocal unitaries* | [arXiv:1109.5013v2](https://arxiv.org/abs/1109.5013v2) | [Lean](NLQC/Papers/YuGriffithsCohen/) | [Guide](docs/sources/YuGriffithsCohen.md) |
| **Yu (PRA 2013)** — *Fast controlled unitary protocols using group or quasigroup structures* | [arXiv:1112.0307v3](https://arxiv.org/abs/1112.0307v3) | [Lean](NLQC/Papers/YuControlled/) | [Guide](docs/sources/YuControlled.md) |
| **Mozrzymas, Studziński, Strelchuk & Horodecki (NJP 2018)** — *Optimal port-based teleportation* | [arXiv:1707.08456v1](https://arxiv.org/abs/1707.08456v1) | [Lean](NLQC/Papers/MozrzymasStudzinskiStrelchukHorodecki/) | [Guide](docs/sources/MozrzymasStudzinskiStrelchukHorodecki.md) |
| **Christandl, Leditzky, Majenz, Smith, Speelman & Walter (CMP 2021)** — *Asymptotic performance of port-based teleportation* | [arXiv:1809.10751v2](https://arxiv.org/abs/1809.10751v2) | [Lean](NLQC/Papers/ChristandlLeditzkyMajenzSmithSpeelmanWalter/) | [Guide](docs/sources/ChristandlLeditzkyMajenzSmithSpeelmanWalter.md) |
| **Akibue, Kato & Tani (2024)** — *Probabilistic unitary synthesis with optimal accuracy* | [arXiv:2301.06307v2](https://arxiv.org/abs/2301.06307v2) | [Lean](NLQC/Papers/AkibueKatoTani/) | [Guide](docs/sources/AkibueKatoTani.md) |
| **Yoshida, Koizumi, Studziński, Quintino & Murao (IEEE TIT 2026)** — *One-to-one correspondence between deterministic port-based teleportation and unitary estimation* | [arXiv:2408.11902v3](https://arxiv.org/abs/2408.11902v3) | [Lean](NLQC/Papers/YoshidaKoizumiStudzinskiQuintinoMurao/) | [Guide](docs/sources/YoshidaKoizumiStudzinskiQuintinoMurao.md) |
| **Anshu & Nguyen (2026)** — *A simple proof of unitary parallelization via port-based teleportation* | [arXiv:2610.30761v1](https://arxiv.org/abs/2610.30761v1) | [Lean](NLQC/Papers/AnshuNguyen/) | [Guide](docs/sources/AnshuNguyen.md) |

### NLQC Complexity, Task Equivalences & Entanglement Lower Bounds (8)
| Paper | Reference | Code | Theorems |
|---|---|---|---|
| **Wakakuwa, Soeda & Murao (2019)** — *Complexity of causal order structure in distributed quantum information processing and its trade-off with entanglement* | [arXiv:1810.08447v2](https://arxiv.org/abs/1810.08447v2) | [Lean](NLQC/Papers/WakakuwaSoedaMurao/) | [Guide](docs/sources/WakakuwaSoedaMurao.md) |
| **Gonzales & Chitambar (IEEE TIT 2020)** — *Bounds on instantaneous nonlocal quantum computation* | [arXiv:1810.00994v2](https://arxiv.org/abs/1810.00994v2) | [Lean](NLQC/Papers/GonzalesChitambar/) | [Guide](docs/sources/GonzalesChitambar.md) |
| **Yang, Renner & Chiribella (PRL 2020)** — *Optimal universal programming of unitary gates* | [arXiv:2007.10363v3](https://arxiv.org/abs/2007.10363v3) | [Lean](NLQC/Papers/YangRennerChiribella/) | [Guide](docs/sources/YangRennerChiribella.md) |
| **Asadi, Culf & May (ITCS 2025)** — *Rank lower bounds on non-local quantum computation* | [arXiv:2402.18647v4](https://arxiv.org/abs/2402.18647v4) | [Lean](NLQC/Papers/AsadiCulfMay/) | [Guide](docs/sources/AsadiCulfMay.md) |
| **Bluhm, Höfer, May, Stasiuk, Verduyn Lunel & Yuen (Quantum 2026)** — *A complexity theory for non-local quantum computation* | [arXiv:2505.23893v3](https://arxiv.org/abs/2505.23893v3) | [Lean](NLQC/Papers/BluhmComplexity/) | [Guide](docs/sources/BluhmComplexity.md) |
| **Cleve & May (2026)** — *Lower bounds on non-local computation from controllable correlation* | [arXiv:2602.00255v4](https://arxiv.org/abs/2602.00255v4) | [Lean](NLQC/Papers/CleveMay/) | [Guide](docs/sources/CleveMay.md) |
| **Bluhm, Höfer, May, Speelman & Verduyn Lunel (2026)** — *Equivalence of non-local computation tasks beyond Clifford operations* | [arXiv:2606.26354v2](https://arxiv.org/abs/2606.26354v2) | [Lean](NLQC/Papers/BluhmBeyondClifford/) | [Guide](docs/sources/BluhmBeyondClifford.md) |
| **Hasegawa & Mataraarachchi (2026)** — *New lower bounds for CDS and f-routing* | [arXiv:2609.24291v1](https://arxiv.org/abs/2609.24291v1) | [Lean](NLQC/Papers/HasegawaMataraarachchi/) | [Guide](docs/sources/HasegawaMataraarachchi.md) |

### QPV, Monogamy-of-Entanglement, Loss Tolerance & Cloning Games (9)
| Paper | Reference | Code | Theorems |
|---|---|---|---|
| **Chandran, Goyal, Moriarty & Ostrovsky (CRYPTO 2009)** — *Position-based cryptography* | [DOI:10.1007/978-3-642-03356-8_23](https://doi.org/10.1007/978-3-642-03356-8_23) | [Lean](NLQC/Papers/ChandranGoyalMoriartyOstrovsky/) | [Guide](docs/sources/ChandranGoyalMoriartyOstrovsky.md) |
| **Tomamichel, Fehr, Kaniewski & Wehner (NJP 2013)** — *A Monogamy-of-Entanglement Game With Applications to Device-Independent Quantum Cryptography* | [arXiv:1210.4359v3](https://arxiv.org/abs/1210.4359v3) | [Lean](NLQC/Papers/TomamichelFehrKaniewskiWehner/) | [Guide](docs/sources/TomamichelFehrKaniewskiWehner.md) |
| **Bluhm, Christandl & Speelman (Nature Physics 2022)** — *A single-qubit position verification protocol that is secure against multi-qubit attacks* | [arXiv:2104.06301v3](https://arxiv.org/abs/2104.06301v3) | [Lean](NLQC/Papers/BluhmChristandlSpeelman/) | [Guide](docs/sources/BluhmChristandlSpeelman.md) |
| **Escolà-Farràs & Speelman (PRL 2023)** — *Single-qubit loss-tolerant quantum position verification protocol secure against entangled attackers* | [arXiv:2212.03674v3](https://arxiv.org/abs/2212.03674v3) | [Lean](NLQC/Papers/EscolaFarrasSpeelmanLoss/) | [Guide](docs/sources/EscolaFarrasSpeelmanLoss.md) |
| **Escolà-Farràs & Speelman (Quantum 2025)** — *Lossy-and-Constrained Extended Non-Local Games with Applications to Quantum Cryptography* | [arXiv:2405.13717v2](https://arxiv.org/abs/2405.13717v2) | [Lean](NLQC/Papers/EscolaFarrasSpeelmanConstrained/) | [Guide](docs/sources/EscolaFarrasSpeelmanConstrained.md) |
| **Escolà-Farràs, Colisson Palais & Speelman (TQC 2025)** — *A quantum cloning game with applications to quantum position verification* | [arXiv:2410.22157v1](https://arxiv.org/abs/2410.22157v1) | [Lean](NLQC/Papers/EscolaFarrasQuantumCloning/) | [Guide](docs/sources/EscolaFarrasQuantumCloning.md) |
| **Escolà-Farràs & Speelman (2025)** — *Quantum position verification in one shot: parallel repetition of the f-BB84 and f-routing protocols* | [arXiv:2503.09544v1](https://arxiv.org/abs/2503.09544v1) | [Lean](NLQC/Papers/EscolaFarrasSpeelmanParallel/) | [Guide](docs/sources/EscolaFarrasSpeelmanParallel.md) |
| **Escolà-Farràs, Škorić & Speelman (2026)** — *Arbitrarily Loss-Tolerant Quantum Position Verification in a Single Execution* | [arXiv:2606.25037v2](https://arxiv.org/abs/2606.25037v2) | [Lean](NLQC/Papers/EscolaFarrasSkoricSpeelman/) | [Guide](docs/sources/EscolaFarrasSkoricSpeelman.md) |
| **May & Verduyn Lunel (2026)** — *Quantum gate lower bounds for loss-tolerant position verification* | [arXiv:2608.16495v1](https://arxiv.org/abs/2608.16495v1) | [Lean](NLQC/Papers/MayVerduynLunel/) | [Guide](docs/sources/MayVerduynLunel.md) |

### Measurement Localization & Orthogonality Broadcasting (4)
| Paper | Reference | Code | Theorems |
|---|---|---|---|
| **George, Allerstorfer, Verduyn Lunel & Chitambar (NJP 2025)** — *Orthogonality Broadcasting and Quantum Position Verification* | [arXiv:2311.00677v3](https://arxiv.org/abs/2311.00677v3) | [Lean](NLQC/Papers/GeorgeOrthogonalityBroadcasting/) | [Guide](docs/sources/GeorgeOrthogonalityBroadcasting.md) |
| **Pauwels, Pozas-Kerstjens, Del Santo & Gisin (PRX 2025)** — *Classification of joint quantum measurements based on entanglement cost of localization* | [arXiv:2408.00831v2](https://arxiv.org/abs/2408.00831v2) | [Lean](NLQC/Papers/PauwelsLocalization/) | [Guide](docs/sources/PauwelsLocalization.md) |
| **Pauwels, Branciard, Pozas-Kerstjens & Gisin (PRA 2026)** — *Symmetric Localizable Multipartite Quantum Measurements from Pauli Orbits* | [arXiv:2509.01851v2](https://arxiv.org/abs/2509.01851v2) | [Lean](NLQC/Papers/PauwelsPauliOrbits/) | [Guide](docs/sources/PauwelsPauliOrbits.md) |
| **Akibue & Miyazaki (PRA 2026)** — *Localization of joint quantum measurements on ℂ^d ⊗ ℂ^d by entangled resources with Schmidt number at most d* | [arXiv:2601.02660v2](https://arxiv.org/abs/2601.02660v2) | [Lean](NLQC/Papers/AkibueMiyazaki/) | [Guide](docs/sources/AkibueMiyazaki.md) |

## Bonus results in pure mathematics

The library also includes the following standalone theorems.

| Paper | Reference | Code | Theorems |
|---|---|---|---|
| **Marshall Hall Jr. (Annals of Math. 1947)** — *On the sum and product of continued fractions*, Thm. 3.1 | Annals of Math. 48(4), 966–993 | [Lean](NLQC/Papers/Hall1947/) | [Guide](docs/sources/Hall1947.md) |
| **Kruglyak, Rabanovich & Samoilenko (2002)** — *On sums of projections*, Thm. 6 | [DOI:10.1023/A:1020193804109](https://doi.org/10.1023/A:1020193804109) | [Lean](NLQC/Papers/KruglyakRabanovichSamoilenko/) | [Guide](docs/sources/KruglyakRabanovichSamoilenko.md) |
| **Mohan Ravichandran (2016)** — *Principal submatrices, restricted invertibility, and a quantitative Gauss–Lucas theorem*, Thm. 1.7 | [arXiv:1609.04187](https://arxiv.org/abs/1609.04187) | [Lean](NLQC/Papers/Ravichandran2016/) | [Guide](docs/sources/Ravichandran2016.md) |

---

## Citation and metadata

[CITATION.cff](CITATION.cff) gives citation details.
[formalization.yaml](formalization.yaml) lists sources, dependencies and review status.

## License

All Lean sources (`NLQC/`, `NLQCTests/`), build files and documentation are licensed under the [Apache License, Version 2.0](LICENSE). Vendored slices under [`NLQC/Vendor/`](NLQC/Vendor/) retain their upstream Apache-2.0 licenses and attribution notices.
