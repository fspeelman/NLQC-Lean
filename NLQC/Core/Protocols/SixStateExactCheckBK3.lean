module

public import NLQC.Core.Protocols.SixStateExactCheckBKBase

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: kernel identities (4/5, chunks 36–47)
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactB_ker36 : exactBKerChunk 36 = true := by decide +kernel
theorem exactB_ker37 : exactBKerChunk 37 = true := by decide +kernel
theorem exactB_ker38 : exactBKerChunk 38 = true := by decide +kernel
theorem exactB_ker39 : exactBKerChunk 39 = true := by decide +kernel
theorem exactB_ker40 : exactBKerChunk 40 = true := by decide +kernel
theorem exactB_ker41 : exactBKerChunk 41 = true := by decide +kernel
theorem exactB_ker42 : exactBKerChunk 42 = true := by decide +kernel
theorem exactB_ker43 : exactBKerChunk 43 = true := by decide +kernel
theorem exactB_ker44 : exactBKerChunk 44 = true := by decide +kernel
theorem exactB_ker45 : exactBKerChunk 45 = true := by decide +kernel
theorem exactB_ker46 : exactBKerChunk 46 = true := by decide +kernel
theorem exactB_ker47 : exactBKerChunk 47 = true := by decide +kernel

end NLQC.Core.SixStateLevelTwo
