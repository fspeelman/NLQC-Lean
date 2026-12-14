module

public import NLQC.Core.Protocols.SixStateExactCheckBKBase
public import NLQC.Core.Protocols.SixStateExactCheckBK0
public import NLQC.Core.Protocols.SixStateExactCheckBK1
public import NLQC.Core.Protocols.SixStateExactCheckBK2
public import NLQC.Core.Protocols.SixStateExactCheckBK3
public import NLQC.Core.Protocols.SixStateExactCheckBK4

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: the kernel identities

`N K = 0` for the exact kernel `K` of `N = N₀₀ + √2 N₁₀ + √3 N₀₁ + √6 N₁₁`
(`NLQC.Math.PsdCertSqrtTwoThree.kerOk4`), split across `SixStateExactCheckBK0`–`BK4`.
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000

theorem exactB_ker :
    PsdCertSqrtTwoThree.kerOk4 (2 * exactB.c00.m) exactB.c00.rowsZ exactB.c10.rowsZ exactB.c01.rowsZ
      exactB.c11.rowsZ exactB.face = true := by
  simp only [PsdCertSqrtTwoThree.kerOk4, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩, ?_⟩
  refine PsdCertSqrtTwo.all_range_of_chunks _ _ 2 61 (by rw [exactB_m])
    fun k hk => ?_
  interval_cases k
  exacts [exactB_ker0, exactB_ker1, exactB_ker2, exactB_ker3, exactB_ker4, exactB_ker5,
    exactB_ker6, exactB_ker7, exactB_ker8, exactB_ker9, exactB_ker10, exactB_ker11, exactB_ker12,
    exactB_ker13, exactB_ker14, exactB_ker15, exactB_ker16, exactB_ker17, exactB_ker18,
    exactB_ker19, exactB_ker20, exactB_ker21, exactB_ker22, exactB_ker23, exactB_ker24,
    exactB_ker25, exactB_ker26, exactB_ker27, exactB_ker28, exactB_ker29, exactB_ker30,
    exactB_ker31, exactB_ker32, exactB_ker33, exactB_ker34, exactB_ker35, exactB_ker36,
    exactB_ker37, exactB_ker38, exactB_ker39, exactB_ker40, exactB_ker41, exactB_ker42,
    exactB_ker43, exactB_ker44, exactB_ker45, exactB_ker46, exactB_ker47, exactB_ker48,
    exactB_ker49, exactB_ker50, exactB_ker51, exactB_ker52, exactB_ker53, exactB_ker54,
    exactB_ker55, exactB_ker56, exactB_ker57, exactB_ker58, exactB_ker59, exactB_ker60]

end NLQC.Core.SixStateLevelTwo
