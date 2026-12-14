module

public import NLQC.Core.Protocols.SixStateExactCheckBKBase

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: kernel identities (5/5, chunks 48–60)
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactB_ker48 : exactBKerChunk 48 = true := by decide +kernel
theorem exactB_ker49 : exactBKerChunk 49 = true := by decide +kernel
theorem exactB_ker50 : exactBKerChunk 50 = true := by decide +kernel
theorem exactB_ker51 : exactBKerChunk 51 = true := by decide +kernel
theorem exactB_ker52 : exactBKerChunk 52 = true := by decide +kernel
theorem exactB_ker53 : exactBKerChunk 53 = true := by decide +kernel
theorem exactB_ker54 : exactBKerChunk 54 = true := by decide +kernel
theorem exactB_ker55 : exactBKerChunk 55 = true := by decide +kernel
theorem exactB_ker56 : exactBKerChunk 56 = true := by decide +kernel
theorem exactB_ker57 : exactBKerChunk 57 = true := by decide +kernel
theorem exactB_ker58 : exactBKerChunk 58 = true := by decide +kernel
theorem exactB_ker59 : exactBKerChunk 59 = true := by decide +kernel
theorem exactB_ker60 : exactBKerChunk 60 = true := by decide +kernel

end NLQC.Core.SixStateLevelTwo
