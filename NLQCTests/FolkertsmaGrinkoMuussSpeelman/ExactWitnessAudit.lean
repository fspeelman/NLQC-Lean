/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.UnitaryExactWitness
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.PVMExactWitness

@[expose] public section

/-!
# Exact zero-error witness audit
-/

set_option format.width 120

namespace NLQCTests

open Matrix
open scoped _root_.ContDiff
open NLQC

/-! ## Unitary exact witnesses -/

theorem reference_unitary_exact_witness {d K : ℕ} (hd : 0 < d) :
    ∀ U ∈ pureReachable d K 0, ∃ s : ReverseShape d K,
      ∃ x ∈ (ReverseBlocks.witnessFormat s hd 0).source,
        (overlapOutputCoordinates d).symm ((ReverseBlocks.coordinateOverlapPolynomial s hd).eval x) =
          (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  exists_exact_witness_of_mem_pureReachable_zero hd

theorem reference_unitary_exact_witness_mixed {d K : ℕ} (hd : 0 < d) :
    ∀ U ∈ mixedReachable d K 0, ∃ s : ReverseShape d K,
      ∃ x ∈ (ReverseBlocks.witnessFormat s hd 0).source,
        (overlapOutputCoordinates d).symm ((ReverseBlocks.coordinateOverlapPolynomial s hd).eval x) =
          (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  exists_exact_witness_of_mem_mixedReachable_zero hd

/-- The zero budget is covered; no `1 ≤ K` premise is present. -/
theorem reference_unitary_exact_witness_zero_budget {d : ℕ} (hd : 0 < d) :
    ∀ U ∈ pureReachable d 0 0, ∃ s : ReverseShape d 0,
      ∃ x ∈ (ReverseBlocks.witnessFormat s hd 0).source,
        (overlapOutputCoordinates d).symm ((ReverseBlocks.coordinateOverlapPolynomial s hd).eval x) =
          (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  exists_exact_witness_of_mem_pureReachable_zero hd

theorem reference_unitary_exact_rank {d K : ℕ} (hd : 0 < d) (hd2 : 2 ≤ d)
    (s : ReverseShape d K) :
    ∀ x ∈ (ReverseBlocks.witnessFormat s hd 0).source,
      Module.finrank ℝ
          (LinearMap.range (fderiv ℝ (ReverseBlocks.coordinateOverlapPolynomial s hd).eval x).toLinearMap) ≤
        4 * d ^ 2 - 3 :=
  fun _ hx => ReverseBlocks.finrank_range_fderiv_coordinateOverlapPolynomial_le s hd hd2 hx

/-- The rank statement is about the full derivative, viewed through the
coercion of a continuous linear map to a linear map. -/
example {d K : ℕ} (hd : 0 < d) (hd2 : 2 ≤ d) (s : ReverseShape d K)
    {x : RealEuclidean (witnessCoordinateBudget d K)}
    (hx : x ∈ (ReverseBlocks.witnessFormat s hd 0).source) :
    Module.finrank ℝ
        (LinearMap.range
          (fderiv ℝ (ReverseBlocks.coordinateOverlapPolynomial s hd).eval x :
            RealEuclidean (witnessCoordinateBudget d K) →ₗ[ℝ] RealEuclidean (2 * d ^ 4))) ≤
      4 * d ^ 2 - 3 :=
  ReverseBlocks.finrank_range_fderiv_coordinateOverlapPolynomial_le s hd hd2 hx

theorem reference_unitary_contDiff {d K : ℕ} (s : ReverseShape d K) (hd : 0 < d) :
    ContDiff ℝ ∞ (ReverseBlocks.coordinateOverlapPolynomial s hd).eval :=
  ReverseBlocks.contDiff_coordinateOverlapPolynomial_eval s hd

theorem reference_unitary_rank_count {d : ℕ} (hd : 2 ≤ d) :
    4 * d ^ 2 - 3 + Fintype.card (Fin d × Fin d) ^ 2 < 2 * Fintype.card (Fin d × Fin d) ^ 2 :=
  unitaryWitnessRank_add_card_sq_lt hd

example (d K : ℕ) : Finite (ReverseShape d K) := inferInstance

/-! ## PVM exact witnesses -/

theorem reference_pvm_output_decoding (d : ℕ) (v : RealEuclidean (2 * d ^ 4)) :
    pvmOutputDecoding d v = ((overlapOutputCoordinates d).symm v)ᴴ :=
  pvmOutputDecoding_apply d v

theorem reference_pvm_exact_witness {d K : ℕ} (hd : 0 < d) (hfloor : d ^ 2 ≤ 4 * K) :
    ∀ M ∈ purePVMReachable d K 0, ∃ s : PVMReverseShape d K,
      ∃ y ∈ (PVMReverseBlocks.witnessFormat s hd hfloor (PVMReverseShape.admissibleBudget_full s hd hfloor) 0).source,
        pvmOutputDecoding d ((PVMReverseBlocks.coordinateOverlapPolynomial s hd hfloor (PVMReverseShape.admissibleBudget_full s hd hfloor)).eval y) =
          (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  exists_exact_pvm_witness_of_mem_purePVMReachable_zero hd hfloor

theorem reference_pvm_exact_witness_mixed {d K : ℕ} (hd : 0 < d) (hfloor : d ^ 2 ≤ 4 * K) :
    ∀ M ∈ mixedPVMReachable d K 0, ∃ s : PVMReverseShape d K,
      ∃ y ∈ (PVMReverseBlocks.witnessFormat s hd hfloor (PVMReverseShape.admissibleBudget_full s hd hfloor) 0).source,
        pvmOutputDecoding d ((PVMReverseBlocks.coordinateOverlapPolynomial s hd hfloor (PVMReverseShape.admissibleBudget_full s hd hfloor)).eval y) =
          (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  exists_exact_pvm_witness_of_mem_mixedPVMReachable_zero hd hfloor

theorem reference_pvm_below_floor {d K : ℕ} (hd : 0 < d) (hK : ¬ d ^ 2 ≤ 4 * K) :
    purePVMReachable d K 0 = ∅ :=
  purePVMReachable_zero_eq_empty_of_not_floor hd hK

/-- With `d ≥ 1`, the zero budget is below the floor, so nothing is exactly reachable. -/
example {d : ℕ} (hd : 0 < d) : purePVMReachable d 0 0 = ∅ :=
  purePVMReachable_zero_eq_empty_of_not_floor hd (by
    have : 0 < d ^ 2 := pow_pos hd 2
    omega)

theorem reference_pvm_exact_rank {d K : ℕ} (hd : 0 < d) (hfloor : d ^ 2 ≤ 4 * K) (hd2 : 2 ≤ d)
    (s : PVMReverseShape d K) :
    ∀ y ∈ (PVMReverseBlocks.witnessFormat s hd hfloor (PVMReverseShape.admissibleBudget_full s hd hfloor) 0).source,
      Module.finrank ℝ
          (LinearMap.range
            (fderiv ℝ (PVMReverseBlocks.coordinateOverlapPolynomial s hd hfloor (PVMReverseShape.admissibleBudget_full s hd hfloor)).eval y).toLinearMap) ≤
        3 * d ^ 2 - 2 :=
  fun _ hy => PVMReverseBlocks.finrank_range_fderiv_coordinateOverlapPolynomial_le s hd hfloor hd2 hy

theorem reference_pvm_contDiff {d K : ℕ} (s : PVMReverseShape d K) (hd : 0 < d)
    (hfloor : d ^ 2 ≤ 4 * K) :
    ContDiff ℝ ∞ (PVMReverseBlocks.coordinateOverlapPolynomial s hd hfloor (PVMReverseShape.admissibleBudget_full s hd hfloor)).eval :=
  PVMReverseBlocks.contDiff_coordinateOverlapPolynomial_eval s hd hfloor

theorem reference_pvm_rank_count {d : ℕ} (hd : 2 ≤ d) :
    3 * d ^ 2 - 2 + Fintype.card (Fin d × Fin d) ^ 2 < 2 * Fintype.card (Fin d × Fin d) ^ 2 :=
  pvmWitnessRank_add_card_sq_lt hd

example (d K : ℕ) : Finite (PVMReverseShape d K) := inferInstance

/-! ## Full types -/

#check @NLQC.ReverseBlocks.contDiff_coordinateOverlapPolynomial_eval
#check @NLQC.ReverseBlocks.finrank_range_fderiv_coordinateOverlapPolynomial_le
#check @NLQC.exists_exact_witness_of_mem_pureReachable_zero
#check @NLQC.exists_exact_witness_of_mem_mixedReachable_zero
#check @NLQC.coe_pureReachable_zero_subset_iUnion_witnessImage
#check @NLQC.unitaryWitnessRank_add_card_sq_lt
#check @NLQC.conjTransposeRealLinearEquiv
#check @NLQC.pvmOutputDecoding
#check @NLQC.pvmOutputDecoding_apply
#check @NLQC.pvmOutputDecoding_overlapOutputCoordinates_conjTranspose
#check @NLQC.PVMReverseBlocks.contDiff_coordinateOverlapPolynomial_eval
#check @NLQC.PVMReverseBlocks.finrank_range_fderiv_coordinateOverlapPolynomial_le
#check @NLQC.floor_of_mem_purePVMReachable
#check @NLQC.purePVMReachable_eq_empty_of_not_floor
#check @NLQC.purePVMReachable_zero_eq_empty_of_not_floor
#check @NLQC.exists_exact_pvm_witness_of_mem_purePVMReachable_zero
#check @NLQC.exists_exact_pvm_witness_of_mem_mixedPVMReachable_zero
#check @NLQC.coe_purePVMReachable_zero_subset_iUnion_witnessImage
#check @NLQC.pvmWitnessRank_add_card_sq_lt

/-! ## Guarded axioms

Each printout must list exactly the standard logical axioms. -/

/-- info: 'NLQC.ReverseBlocks.contDiff_coordinateOverlapPolynomial_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ReverseBlocks.contDiff_coordinateOverlapPolynomial_eval
/-- info: 'NLQC.ReverseBlocks.finrank_range_fderiv_coordinateOverlapPolynomial_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ReverseBlocks.finrank_range_fderiv_coordinateOverlapPolynomial_le
/-- info: 'NLQC.exists_exact_witness_of_mem_pureReachable_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_exact_witness_of_mem_pureReachable_zero
/-- info: 'NLQC.exists_exact_witness_of_mem_mixedReachable_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_exact_witness_of_mem_mixedReachable_zero
/-- info: 'NLQC.coe_pureReachable_zero_subset_iUnion_witnessImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.coe_pureReachable_zero_subset_iUnion_witnessImage
/-- info: 'NLQC.unitaryWitnessRank_add_card_sq_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.unitaryWitnessRank_add_card_sq_lt
/-- info: 'NLQC.conjTransposeRealLinearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.conjTransposeRealLinearEquiv
/-- info: 'NLQC.pvmOutputDecoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.pvmOutputDecoding
/-- info: 'NLQC.pvmOutputDecoding_overlapOutputCoordinates_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.pvmOutputDecoding_overlapOutputCoordinates_conjTranspose
/-- info: 'NLQC.PVMReverseBlocks.contDiff_coordinateOverlapPolynomial_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PVMReverseBlocks.contDiff_coordinateOverlapPolynomial_eval
/-- info: 'NLQC.PVMReverseBlocks.finrank_range_fderiv_coordinateOverlapPolynomial_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PVMReverseBlocks.finrank_range_fderiv_coordinateOverlapPolynomial_le
/-- info: 'NLQC.floor_of_mem_purePVMReachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.floor_of_mem_purePVMReachable
/-- info: 'NLQC.purePVMReachable_eq_empty_of_not_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.purePVMReachable_eq_empty_of_not_floor
/-- info: 'NLQC.purePVMReachable_zero_eq_empty_of_not_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.purePVMReachable_zero_eq_empty_of_not_floor
/-- info: 'NLQC.exists_exact_pvm_witness_of_mem_purePVMReachable_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_exact_pvm_witness_of_mem_purePVMReachable_zero
/-- info: 'NLQC.exists_exact_pvm_witness_of_mem_mixedPVMReachable_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_exact_pvm_witness_of_mem_mixedPVMReachable_zero
/-- info: 'NLQC.coe_purePVMReachable_zero_subset_iUnion_witnessImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.coe_purePVMReachable_zero_subset_iUnion_witnessImage
/-- info: 'NLQC.pvmWitnessRank_add_card_sq_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.pvmWitnessRank_add_card_sq_lt

end NLQCTests
