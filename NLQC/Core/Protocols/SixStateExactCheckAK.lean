module

public import NLQC.Core.Protocols.SixStateExactDataA1

@[expose] public section

/-!
# Kernel checks of the exact certificate `exactA`: the kernel identities

`N K = 0` for the exact kernel `K` of `N = N₀ + √2 N₁` (`NLQC.Math.PsdCertSqrtTwo.kerOk`), in
sixteen chunks of `8` rows; shapes and symmetry of `N₀`, `N₁`.
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math

set_option maxRecDepth 100000
set_option Elab.async false

theorem exactA_m : exactA.c0.m = 61 := by decide +kernel

theorem exactA_shape0 :
    PsdCertSqrtTwo.shapeOk (2 * exactA.c0.m) exactA.c0.rowsZ = true := by
  decide +kernel

theorem exactA_shape1 :
    PsdCertSqrtTwo.shapeOk (2 * exactA.c0.m) exactA.c1.rowsZ = true := by
  decide +kernel

/-- The kernel identities of the rows `8k, …, 8k + 7` of `exactA`. -/
abbrev exactAKerChunk (k : ℕ) : Bool :=
  (List.range' (8 * k) 8).all fun i => PsdCertSqrtTwo.kerRow (exactA.c0.rowsZ.getD i [])
    (exactA.c1.rowsZ.getD i []) exactA.face.k0 exactA.face.k1

theorem exactA_ker0 : exactAKerChunk 0 = true := by decide +kernel
theorem exactA_ker1 : exactAKerChunk 1 = true := by decide +kernel
theorem exactA_ker2 : exactAKerChunk 2 = true := by decide +kernel
theorem exactA_ker3 : exactAKerChunk 3 = true := by decide +kernel
theorem exactA_ker4 : exactAKerChunk 4 = true := by decide +kernel
theorem exactA_ker5 : exactAKerChunk 5 = true := by decide +kernel
theorem exactA_ker6 : exactAKerChunk 6 = true := by decide +kernel
theorem exactA_ker7 : exactAKerChunk 7 = true := by decide +kernel
theorem exactA_ker8 : exactAKerChunk 8 = true := by decide +kernel
theorem exactA_ker9 : exactAKerChunk 9 = true := by decide +kernel
theorem exactA_ker10 : exactAKerChunk 10 = true := by decide +kernel
theorem exactA_ker11 : exactAKerChunk 11 = true := by decide +kernel
theorem exactA_ker12 : exactAKerChunk 12 = true := by decide +kernel
theorem exactA_ker13 : exactAKerChunk 13 = true := by decide +kernel
theorem exactA_ker14 : exactAKerChunk 14 = true := by decide +kernel
theorem exactA_ker15 : exactAKerChunk 15 = true := by decide +kernel

theorem exactA_ker :
    PsdCertSqrtTwo.kerOk (2 * exactA.c0.m) exactA.c0.rowsZ exactA.c1.rowsZ exactA.face =
      true := by
  simp only [PsdCertSqrtTwo.kerOk, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, ?_⟩
  refine PsdCertSqrtTwo.all_range_of_chunks _ _ 8 16 (by rw [exactA_m]; norm_num) fun k hk => ?_
  interval_cases k
  exacts [exactA_ker0, exactA_ker1, exactA_ker2, exactA_ker3, exactA_ker4, exactA_ker5,
    exactA_ker6, exactA_ker7, exactA_ker8, exactA_ker9, exactA_ker10, exactA_ker11, exactA_ker12,
    exactA_ker13, exactA_ker14, exactA_ker15]

end NLQC.Core.SixStateLevelTwo
