module

public import NLQC.Core.Protocols.SixStateExactCheckBPBase

@[expose] public section

/-!
# Half-chunk (4-row) helper for `exactB` face checks
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

/-- Half-chunk (4 rows) of the face-matrix check for `exactB`. -/
abbrev exactBFaceHalf (j : ℕ) : Bool :=
  PsdCert.rowsOkR exactB.face.psd.t (exactB.face.psd.d.map PsdCert.zz)
    (exactB.face.psd.w.map (List.map PsdCert.zz)) (4 * j) ((exactBFaceRows.drop (4 * j)).take 4)
    (((exactB.face.psd.w.map (List.map PsdCert.zz)).drop (4 * j)).take 4)

theorem exactBFaceChunk_of_halves (k : ℕ)
    (h0 : exactBFaceHalf (2 * k) = true) (h1 : exactBFaceHalf (2 * k + 1) = true) :
    exactBFaceChunk k = true := by
  have hlen : exactBFaceRows.length = (exactB.face.psd.w.map (List.map PsdCert.zz)).length := by
    have h := exactB_faceHead
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  refine PsdCert.rowsOkR_of_chunks _ _ _ 4 2 (8 * k) _ _ (by simp [hlen])
    (by simp) fun j hj => ?_
  have hdrop : ∀ (l : List (List ℤ)) (a : ℕ),
      ((l.drop (8 * k)).take 8).drop a = (l.drop (8 * k + a)).take (8 - a) := by
    intro l a
    rw [List.drop_take, List.drop_drop]
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simpa [exactBFaceHalf, hdrop, List.take_take, show 8 * k = 4 * (2 * k) by omega] using h0
  · simpa [exactBFaceHalf, hdrop, List.take_take, show 8 * k + 4 = 4 * (2 * k + 1) by omega] using h1

end NLQC.Core.SixStateLevelTwo
