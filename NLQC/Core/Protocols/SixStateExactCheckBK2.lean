module

public import NLQC.Core.Protocols.SixStateExactCheckBKBase

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: kernel identities (3/5, chunks 24–35)
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactB_ker24 : exactBKerChunk 24 = true := by decide +kernel
theorem exactB_ker25 : exactBKerChunk 25 = true := by decide +kernel
theorem exactB_ker26 : exactBKerChunk 26 = true := by decide +kernel
theorem exactB_ker27 : exactBKerChunk 27 = true := by decide +kernel
theorem exactB_ker28 : exactBKerChunk 28 = true := by decide +kernel
theorem exactB_ker29 : exactBKerChunk 29 = true := by decide +kernel
theorem exactB_ker30 : exactBKerChunk 30 = true := by decide +kernel
theorem exactB_ker31 : exactBKerChunk 31 = true := by decide +kernel
theorem exactB_ker32 : exactBKerChunk 32 = true := by decide +kernel
theorem exactB_ker33 : exactBKerChunk 33 = true := by decide +kernel
theorem exactB_ker34 : exactBKerChunk 34 = true := by decide +kernel
theorem exactB_ker35 : exactBKerChunk 35 = true := by decide +kernel

end NLQC.Core.SixStateLevelTwo
