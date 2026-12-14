module

public import NLQC.Core.Protocols.SixStateExactCheckAK

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactA`: positive semidefiniteness of `N₀ + √2 N₁`

The pivots, the row sums against the margin, and the face matrix by the row-list checker in
sixteen chunks of `8` rows (`NLQC.Math.PsdCertSqrtTwo`); with the kernel identities
(`NLQC.Core.SixStateExactCheckAK`), `exactA_psdOk`.
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactA_piv : PsdCertSqrtTwo.pivOk (2 * exactA.c0.m) exactA.face = true := by
  decide +kernel

theorem exactA_rowSum : PsdCertSqrtTwo.rowSumOk exactA.c1.rowsZ exactA.face = true := by
  decide +kernel

/-- The rows of the face matrix of `exactA`. -/
abbrev exactAFaceRows : List (List ℤ) :=
  PsdCertSqrtTwo.aRows exactA.face.qs exactA.face.a exactA.face.b exactA.face.c 0
    exactA.c0.rowsZ exactA.c1.rowsZ

/-- The row checks of chunk `k` of the face matrix of `exactA`. -/
abbrev exactAFaceChunk (k : ℕ) : Bool :=
  PsdCert.rowsOkR exactA.face.psd.t (exactA.face.psd.d.map PsdCert.zz)
    (exactA.face.psd.w.map (List.map PsdCert.zz)) (8 * k) ((exactAFaceRows.drop (8 * k)).take 8)
    (((exactA.face.psd.w.map (List.map PsdCert.zz)).drop (8 * k)).take 8)

theorem exactA_face0 : exactAFaceChunk 0 = true := by decide +kernel
theorem exactA_face1 : exactAFaceChunk 1 = true := by decide +kernel
theorem exactA_face2 : exactAFaceChunk 2 = true := by decide +kernel
theorem exactA_face3 : exactAFaceChunk 3 = true := by decide +kernel
theorem exactA_face4 : exactAFaceChunk 4 = true := by decide +kernel
theorem exactA_face5 : exactAFaceChunk 5 = true := by decide +kernel
theorem exactA_face6 : exactAFaceChunk 6 = true := by decide +kernel
theorem exactA_face7 : exactAFaceChunk 7 = true := by decide +kernel
theorem exactA_face8 : exactAFaceChunk 8 = true := by decide +kernel
theorem exactA_face9 : exactAFaceChunk 9 = true := by decide +kernel
theorem exactA_face10 : exactAFaceChunk 10 = true := by decide +kernel
theorem exactA_face11 : exactAFaceChunk 11 = true := by decide +kernel
theorem exactA_face12 : exactAFaceChunk 12 = true := by decide +kernel
theorem exactA_face13 : exactAFaceChunk 13 = true := by decide +kernel
theorem exactA_face14 : exactAFaceChunk 14 = true := by decide +kernel
theorem exactA_face15 : exactAFaceChunk 15 = true := by decide +kernel

theorem exactA_faceHead :
    (decide (0 < exactA.face.psd.t) &&
      (exactA.face.psd.d.map PsdCert.zz).all (fun x => decide (0 ≤ x)) &&
      decide ((exactA.face.psd.w.map (List.map PsdCert.zz)).length = 122) &&
      decide (exactAFaceRows.length = 122) &&
      exactAFaceRows.all (fun r => decide (r.length = 122)) &&
      decide (PsdCert.transposeR 122 exactAFaceRows = exactAFaceRows)) = true := by
  decide +kernel

/-- **`N₀ + √2 N₁ ⪰ 0` for `exactA`.** -/
theorem exactA_psdOk : exactA.PsdOk := by
  refine ⟨exactA_shape0, exactA_shape1, exactA_ker, exactA_piv, exactA_rowSum, ?_⟩
  rw [exactA_m]
  refine PsdCert.checkRows_of_chunks _ _ _ _ _ 8 16 exactA_faceHead (by norm_num) fun k hk => ?_
  interval_cases k
  exacts [exactA_face0, exactA_face1, exactA_face2, exactA_face3, exactA_face4, exactA_face5,
    exactA_face6, exactA_face7, exactA_face8, exactA_face9, exactA_face10, exactA_face11,
    exactA_face12, exactA_face13, exactA_face14, exactA_face15]

end NLQC.Core.SixStateLevelTwo
