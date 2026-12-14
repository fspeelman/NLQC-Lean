module

public import NLQC.Core.Protocols.SixStateExactCheckBPBase

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: face chunks (2/4, chunks 4–7)
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactB_face4 : exactBFaceChunk 4 = true := by decide +kernel
theorem exactB_face5 : exactBFaceChunk 5 = true := by decide +kernel
theorem exactB_face6 : exactBFaceChunk 6 = true := by decide +kernel
theorem exactB_face7 : exactBFaceChunk 7 = true := by decide +kernel

end NLQC.Core.SixStateLevelTwo
