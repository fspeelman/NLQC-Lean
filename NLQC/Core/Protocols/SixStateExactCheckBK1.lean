module

public import NLQC.Core.Protocols.SixStateExactCheckBKBase

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: kernel identities (2/5, chunks 12–23)
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactB_ker12 : exactBKerChunk 12 = true := by decide +kernel
theorem exactB_ker13 : exactBKerChunk 13 = true := by decide +kernel
theorem exactB_ker14 : exactBKerChunk 14 = true := by decide +kernel
theorem exactB_ker15 : exactBKerChunk 15 = true := by decide +kernel
theorem exactB_ker16 : exactBKerChunk 16 = true := by decide +kernel
theorem exactB_ker17 : exactBKerChunk 17 = true := by decide +kernel
theorem exactB_ker18 : exactBKerChunk 18 = true := by decide +kernel
theorem exactB_ker19 : exactBKerChunk 19 = true := by decide +kernel
theorem exactB_ker20 : exactBKerChunk 20 = true := by decide +kernel
theorem exactB_ker21 : exactBKerChunk 21 = true := by decide +kernel
theorem exactB_ker22 : exactBKerChunk 22 = true := by decide +kernel
theorem exactB_ker23 : exactBKerChunk 23 = true := by decide +kernel

end NLQC.Core.SixStateLevelTwo
