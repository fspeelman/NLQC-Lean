# Semialgebraic projection

[ProjectionTheorem.lean](../../Math/Semialgebraic/ProjectionTheorem.lean)
uses the Tarski–Seidenberg projection proof from
[sundogcert](https://github.com/humiliati/sundogcert/tree/c5c8d2b21cc118a2f1be1138b9800a991b57e084/Sundogcert)
at `c5c8d2b21cc118a2f1be1138b9800a991b57e084`.

[SemialgebraicProjection.lean](SemialgebraicProjection.lean) contains
`sadef_sign_char` and `sadef_proj` from `SemialgebraicStructure.lean`.
The other files retain their original names. The port adapts imports, module
visibility and proofs to the pinned Mathlib version, shortens comments and
omits the tameness corollary from `PolySignPartition.lean`.
The [Lean test](../../../NLQCTests/FolkertsmaGrinkoMuussSpeelman/SundogProjectionAudit.lean)
checks the definition of `SADef`, the projection statement and its axiom dependencies.

[Apache License 2.0](LICENSE)
