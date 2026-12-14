module

public import NLQC.Core.Protocols.SixStateExactCheckBPHalf

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: face half-chunk 24
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactB_face12a : exactBFaceHalf 24 = true := by decide +kernel

end NLQC.Core.SixStateLevelTwo
