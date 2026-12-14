# Fast controlled unitary protocols using group or quasigroup structures

Yu (PRA 2013) · [arXiv:1112.0307v3](https://arxiv.org/abs/1112.0307v3) · [Lean modules](../../NLQC/Papers/YuControlled/)

`lake build NLQCTests.Papers.YuControlled`

The exact group construction and the approximate right-quasigroup construction have separate hypotheses.

| Paper result | Lean declarations |
| --- | --- |
| Section II, controlled projective representations and examples | [`controlledProjectiveGroup_hasExactLOSCC`](../../NLQC/Papers/YuControlled/ControlledGroup.lean#L91), [`exampleOne_hasExactLOSCC`](../../NLQC/Papers/YuControlled/Examples.lean#L83), [`exampleTwo_hasExactLOSCC`](../../NLQC/Papers/YuControlled/Examples.lean#L92) |
| Theorem 1, approximate protocol | [`subsetControlledUnitary_quasigroup_theoremOne`](../../NLQC/Papers/YuControlled/Quasigroup.lean#L35), [`redundantControlledQuasigroup_hasApproxLOSCC`](../../NLQC/Papers/YuControlled/Quasigroup.lean#L57) |
| Section IV, Lemma 1 and the corrected order of the rotations | [`not_lemmaOne_three`](../../NLQC/Papers/YuControlled/SectionFour.lean#L225), [`exists_yuCorrFamily_near`](../../NLQC/Papers/YuControlled/GivensOrder.lean#L262) |
| Lemma 2, obstruction in dimension three | [`yuCorrFamily_three_rep_bound`](../../NLQC/Papers/YuControlled/LemmaTwoFailure.lean#L587), [`not_lemmaTwoCorrected`](../../NLQC/Papers/YuControlled/LemmaTwoFailure.lean#L639) |

The printed product stays at operator distance at least one from a particular rotation in dimension three. Reversing the inner order repairs the covering argument. Even with this correction, Lemma 2 fails for η = δ = 1/40. The resulting gap in the proof leaves the general conclusion of Theorem 2 unresolved here.
