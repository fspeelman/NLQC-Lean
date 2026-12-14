module

public import NLQC.Core.Protocols.SixStateExactCheckBPBase
public import NLQC.Core.Protocols.SixStateExactCheckBP0
public import NLQC.Core.Protocols.SixStateExactCheckBP1
public import NLQC.Core.Protocols.SixStateExactCheckBP2
public import NLQC.Core.Protocols.SixStateExactCheckBP3

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: positive semidefiniteness

The pivots, row sums, and sixteen face-matrix chunks (split across
`SixStateExactCheckBPBase` and `SixStateExactCheckBP0`–`BP3`); with the kernel
identities (`SixStateExactCheckBK`), `exactB_psdOk`.
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000

/-- **`N ⪰ 0` for `exactB`.** -/
theorem exactB_psdOk : exactB.PsdOk := by
  refine ⟨exactB_shape00, exactB_shape10, exactB_shape01, exactB_shape11, exactB_ker, exactB_piv,
    exactB_rowSum, ?_⟩
  rw [exactB_m]
  refine PsdCert.checkRows_of_chunks _ _ _ _ _ 8 16 exactB_faceHead (by norm_num) fun k hk => ?_
  interval_cases k
  exacts [exactB_face0, exactB_face1, exactB_face2, exactB_face3, exactB_face4, exactB_face5,
    exactB_face6, exactB_face7, exactB_face8, exactB_face9, exactB_face10, exactB_face11,
    exactB_face12, exactB_face13, exactB_face14, exactB_face15]

end NLQC.Core.SixStateLevelTwo
