# Hermite–Lindemann theorem

[Phase transcendence](../../Math/Arithmetic/PhaseTranscendence.lean) uses four files from
[Mathlib PR 28013](https://github.com/leanprover-community/mathlib4/pull/28013)
at `5a0057ccc26b13a4e361f503f5f765bf56a8d353`. The [manifest](SOURCE_MANIFEST.json)
records the original paths and SHA-256 hashes.

The port adapts imports, module visibility and polynomial lemmas to the pinned
Mathlib version. The final declarations use the namespace
`NLQC.Vendor.HermiteLindemann`. The [Lean test](../../../NLQCTests/FolkertsmaGrinkoMuussSpeelman/HermiteLindemannAudit.lean)
checks their statements and axiom dependencies.

[Apache License 2.0](LICENSE)
