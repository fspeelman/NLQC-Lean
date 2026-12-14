module

public import NLQC.Core.Protocols.SixStateExactCheckBPBase

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: face chunks (1/4, chunks 0–3)
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactB_face0 : exactBFaceChunk 0 = true := by decide +kernel
theorem exactB_face1 : exactBFaceChunk 1 = true := by decide +kernel
theorem exactB_face2 : exactBFaceChunk 2 = true := by decide +kernel
theorem exactB_face3 : exactBFaceChunk 3 = true := by decide +kernel

end NLQC.Core.SixStateLevelTwo
