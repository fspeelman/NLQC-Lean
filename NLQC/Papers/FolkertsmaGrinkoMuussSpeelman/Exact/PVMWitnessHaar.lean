/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NLQC.Math.Geometry.RankDeficientHaarNull
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.PVMExactWitness

@[expose] public section

/-!
# Exactly reachable PVM basis lifts are Haar-null
-/

namespace NLQC

open Matrix MeasureTheory

/-- For `d ≥ 2` and every budget `K`, the basis unitaries reachable with PVM score
one by a pure protocol of footprint at most `K` form a Haar-null set. -/
theorem unitaryHaar_purePVMReachable_zero {d : ℕ} (hd : 2 ≤ d) (K : ℕ) :
    unitaryHaar (Fin d × Fin d) (purePVMReachable d K 0) = 0 := by
  have hd0 : 0 < d := by omega
  by_cases hfloor : d ^ 2 ≤ 4 * K
  · exact unitaryHaar_eq_zero_of_rankDeficient_cover (ι := PVMReverseShape d K)
      (fun _ => pvmOutputDecoding d)
      (fun s => (PVMReverseBlocks.coordinateOverlapPolynomial s hd0 hfloor (PVMReverseShape.admissibleBudget_full s hd0 hfloor)).eval)
      (fun s => (PVMReverseBlocks.witnessFormat s hd0 hfloor (PVMReverseShape.admissibleBudget_full s hd0 hfloor) 0).source)
      (fun s => PVMReverseBlocks.contDiff_coordinateOverlapPolynomial_eval s hd0 hfloor)
      (fun s _ hy =>
        PVMReverseBlocks.finrank_range_fderiv_coordinateOverlapPolynomial_le s hd0 hfloor hd hy)
      (pvmWitnessRank_add_card_sq_lt hd) (measurableSet_purePVMReachable d K 0)
      (exists_exact_pvm_witness_of_mem_purePVMReachable_zero hd0 hfloor)
  · rw [purePVMReachable_zero_eq_empty_of_not_floor hd0 hfloor]
    exact measure_empty

/-- For `d ≥ 2` and every budget `K`, the basis unitaries reachable with PVM score
one by a finite mixed resource with common local maps and footprint at most `K`
form a Haar-null set. -/
theorem unitaryHaar_mixedPVMReachable_zero {d : ℕ} (hd : 2 ≤ d) (K : ℕ) :
    unitaryHaar (Fin d × Fin d) (mixedPVMReachable d K 0) = 0 := by
  rw [mixedPVMReachable_eq_purePVMReachable]
  exact unitaryHaar_purePVMReachable_zero hd K

end NLQC
