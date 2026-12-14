module

public import NLQC.Core.Protocols.SixStateExactDataB1

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: the kernel identities

`N K = 0` for the exact kernel `K` of `N = N₀₀ + √2 N₁₀ + √3 N₀₁ + √6 N₁₁`
(`NLQC.Math.PsdCertSqrtTwoThree.kerOk4`), in chunks of `2` rows; shapes and symmetry of the four
parts.
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactB_m : exactB.c00.m = 61 := by decide +kernel

theorem exactB_shape00 :
    PsdCertSqrtTwo.shapeOk (2 * exactB.c00.m) exactB.c00.rowsZ = true := by
  decide +kernel

theorem exactB_shape10 :
    PsdCertSqrtTwo.shapeOk (2 * exactB.c00.m) exactB.c10.rowsZ = true := by
  decide +kernel

theorem exactB_shape01 :
    PsdCertSqrtTwo.shapeOk (2 * exactB.c00.m) exactB.c01.rowsZ = true := by
  decide +kernel

theorem exactB_shape11 :
    PsdCertSqrtTwo.shapeOk (2 * exactB.c00.m) exactB.c11.rowsZ = true := by
  decide +kernel

/-- The kernel identities of the rows `2k, …, 2k + 1` of `exactB`. -/
abbrev exactBKerChunk (k : ℕ) : Bool :=
  (List.range' (2 * k) 2).all fun i => PsdCertSqrtTwoThree.kerRow4 (exactB.c00.rowsZ.getD i [])
    (exactB.c10.rowsZ.getD i []) (exactB.c01.rowsZ.getD i []) (exactB.c11.rowsZ.getD i [])
    exactB.face.k00 exactB.face.k10 exactB.face.k01 exactB.face.k11


end NLQC.Core.SixStateLevelTwo
