module

public import NLQC.Core.Protocols.SixStateExactCheckBPBase

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: face chunks 8–9
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactB_face8 : exactBFaceChunk 8 = true := by decide +kernel
theorem exactB_face9 : exactBFaceChunk 9 = true := by decide +kernel

end NLQC.Core.SixStateLevelTwo
