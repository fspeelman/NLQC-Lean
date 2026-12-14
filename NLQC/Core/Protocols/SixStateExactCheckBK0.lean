module

public import NLQC.Core.Protocols.SixStateExactCheckBKBase

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: kernel identities (1/5, chunks 0–11)
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactB_ker0 : exactBKerChunk 0 = true := by decide +kernel
theorem exactB_ker1 : exactBKerChunk 1 = true := by decide +kernel
theorem exactB_ker2 : exactBKerChunk 2 = true := by decide +kernel
theorem exactB_ker3 : exactBKerChunk 3 = true := by decide +kernel
theorem exactB_ker4 : exactBKerChunk 4 = true := by decide +kernel
theorem exactB_ker5 : exactBKerChunk 5 = true := by decide +kernel
theorem exactB_ker6 : exactBKerChunk 6 = true := by decide +kernel
theorem exactB_ker7 : exactBKerChunk 7 = true := by decide +kernel
theorem exactB_ker8 : exactBKerChunk 8 = true := by decide +kernel
theorem exactB_ker9 : exactBKerChunk 9 = true := by decide +kernel
theorem exactB_ker10 : exactBKerChunk 10 = true := by decide +kernel
theorem exactB_ker11 : exactBKerChunk 11 = true := by decide +kernel

end NLQC.Core.SixStateLevelTwo
