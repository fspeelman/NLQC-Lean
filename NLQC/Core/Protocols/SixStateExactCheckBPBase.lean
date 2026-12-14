module

public import NLQC.Core.Protocols.SixStateExactCheckBK

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactB`: positive semidefiniteness

The pivots, the row sums against the margin, and the face matrix by the row-list checker in
sixteen chunks of `8` rows (`NLQC.Math.PsdCertSqrtTwoThree`); with the kernel identities
(`NLQC.Core.SixStateExactCheckBK`), `exactB_psdOk`.
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactB_piv : PsdCertSqrtTwoThree.pivOk4 (2 * exactB.c00.m) exactB.face = true := by
  decide +kernel

theorem exactB_rowSum :
    PsdCertSqrtTwoThree.rowSumOk4 exactB.c10.rowsZ exactB.c01.rowsZ exactB.c11.rowsZ exactB.face =
      true := by
  decide +kernel

/-- The rows of the face matrix of `exactB`. -/
abbrev exactBFaceRows : List (List ℤ) :=
  PsdCertSqrtTwoThree.aRows4 exactB.face.qs exactB.face.b exactB.face.a2 exactB.face.a3
    exactB.face.a6 exactB.face.c 0 exactB.c00.rowsZ exactB.c10.rowsZ exactB.c01.rowsZ
    exactB.c11.rowsZ

/-- The row checks of chunk `k` of the face matrix of `exactB`. -/
abbrev exactBFaceChunk (k : ℕ) : Bool :=
  PsdCert.rowsOkR exactB.face.psd.t (exactB.face.psd.d.map PsdCert.zz)
    (exactB.face.psd.w.map (List.map PsdCert.zz)) (8 * k) ((exactBFaceRows.drop (8 * k)).take 8)
    (((exactB.face.psd.w.map (List.map PsdCert.zz)).drop (8 * k)).take 8)


theorem exactB_faceHead :
    (decide (0 < exactB.face.psd.t) &&
      (exactB.face.psd.d.map PsdCert.zz).all (fun x => decide (0 ≤ x)) &&
      decide ((exactB.face.psd.w.map (List.map PsdCert.zz)).length = 122) &&
      decide (exactBFaceRows.length = 122) &&
      exactBFaceRows.all (fun r => decide (r.length = 122)) &&
      decide (PsdCert.transposeR 122 exactBFaceRows = exactBFaceRows)) = true := by
  decide +kernel

end NLQC.Core.SixStateLevelTwo
