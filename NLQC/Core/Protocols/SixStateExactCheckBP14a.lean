module

public import NLQC.Core.Protocols.SixStateExactCheckBPHalf

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: face half-chunk 28
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactB_face14a : exactBFaceHalf 28 = true := by decide +kernel

end NLQC.Core.SixStateLevelTwo
