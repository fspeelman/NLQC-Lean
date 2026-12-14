module

public import NLQC.Core.Protocols.SixStateExactCheckBPBase

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: face chunk 15
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactB_face15 : exactBFaceChunk 15 = true := by decide +kernel

end NLQC.Core.SixStateLevelTwo
