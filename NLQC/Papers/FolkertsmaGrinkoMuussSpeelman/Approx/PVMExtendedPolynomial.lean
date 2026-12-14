module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Approx.PVMExtendedWitness
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Approx.PVMPolynomialCoverage

@[expose] public section

/-!
# Fixed-format cubic PVM witness map
-/

namespace NLQC
open Matrix
open scoped Matrix.Norms.Frobenius

namespace PVMReverseBlocks
variable {a d K D : ℕ} {s : PVMReverseShape d K}

namespace PolynomialDegreeLE
variable {f : RealEuclidean a → PVMReverseBlocks s}

theorem cubic (hf : PolynomialDegreeLE D f) :
    PolynomialDegreeLE (3 * D) (fun x => normalizedCubicBlocks (f x)) :=
  ⟨polynomialDegree_cubicSphere hf.1,
    fun i => polynomialDegree_rescaledCubicSphere (hf.2.1 i) _,
    hf.2.2.1.rescaledCubicStiefel _, hf.2.2.2.1.rescaledCubicStiefel _,
    hf.2.2.2.2.1.rescaledCubicStiefel _, hf.2.2.2.2.2.rescaledCubicStiefel _⟩
end PolynomialDegreeLE

variable (s : PVMReverseShape d K) (hd : 0 < d) (hfloor : d ^ 2 ≤ 4 * K) {P : ℕ} (hP : PVMReverseShape.AdmissibleBudget s P)

theorem polynomialDegree_extendedOverlap :
    MatrixPolynomialDegreeLE 18 (fun x => extendedOverlap (decodeCoordinates s hd hfloor hP x)) :=
  (PolynomialDegreeLE.linear (decodeCoordinates s hd hfloor hP)).cubic.rescale.overlap

theorem polynomialDegree_coordinateOverlap (j : Fin (2 * d ^ 4)) :
    RealPolynomialDegreeLE 18 (fun x => coordinateOverlap s hd hfloor hP x j) :=
  polynomialDegree_overlapOutputCoordinates (polynomialDegree_extendedOverlap s hd hfloor hP) j

/-- The globally defined cubic overlap map in the fixed polynomial format. -/
noncomputable def coordinateOverlapPolynomial :
    BoundedPolynomialMap (P) (2 * d ^ 4) where
  coordinates j := Classical.choose (polynomialDegree_coordinateOverlap s hd hfloor hP j)
  degree_le j := (Classical.choose_spec (polynomialDegree_coordinateOverlap s hd hfloor hP j)).1.trans (by decide)

theorem coordinateOverlapPolynomial_degree_le (j : Fin (2 * d ^ 4)) :
    ((coordinateOverlapPolynomial s hd hfloor hP).coordinates j).totalDegree ≤ 18 :=
  (Classical.choose_spec (polynomialDegree_coordinateOverlap s hd hfloor hP j)).1

theorem coordinateOverlapPolynomial_eval (x : RealEuclidean P) :
    (coordinateOverlapPolynomial s hd hfloor hP).eval x = coordinateOverlap s hd hfloor hP x := by
  ext j
  exact (Classical.choose_spec (polynomialDegree_coordinateOverlap s hd hfloor hP j)).2 x

theorem coordinateOverlapPolynomial_eq_raw_of_mem {δ : ℝ}
    {x : RealEuclidean P}
    (hx : x ∈ (witnessFormat s hd hfloor hP δ).source) :
    (coordinateOverlapPolynomial s hd hfloor hP).eval x =
      (coordinateRawOverlapPolynomial s hd hfloor hP).eval x := by
  rw [coordinateOverlapPolynomial_eval, coordinateRawOverlapPolynomial_eval]
  exact coordinateOverlap_eq_raw s hd hfloor hP ((mem_witnessFormat_source_iff s hd hfloor hP δ x).mp hx).1

/-- The geometry map's ambient derivative obeys the budget at every
point of its exact polynomial source. -/
theorem witnessFormat_ambient_norm_le (hd2 : 2 ≤ d) {δ : ℝ}
    {x : RealEuclidean P}
    (hx : x ∈ (witnessFormat s hd hfloor hP δ).source) :
    ‖fderiv ℝ (coordinateOverlapPolynomial s hd hfloor hP).eval x‖ ≤
      (P : ℝ) := by
  have he : (coordinateOverlapPolynomial s hd hfloor hP).eval = coordinateOverlap s hd hfloor hP :=
    funext (coordinateOverlapPolynomial_eval s hd hfloor hP)
  rw [he]
  exact norm_fderiv_coordinateOverlap_le_budget s hd hfloor hP hd2
    ((mem_witnessFormat_source_iff s hd hfloor hP δ x).mp hx).1

/-- Raw witnesses enter the same source and are unchanged by the cubic. -/
theorem exists_mem_extended_witnessFormat_source (δ : ℝ) {x : PVMReverseBlocks s}
    (hx : IsValid x) (hdef : (d : ℝ) ^ 2 - ‖overlap x‖ ^ 2 ≤ (d : ℝ) ^ 2 * δ ^ 2) :
    ∃ y ∈ (witnessFormat s hd hfloor hP δ).source,
      (coordinateOverlapPolynomial s hd hfloor hP).eval y = overlapOutputCoordinates d (overlap x) := by
  obtain ⟨y, hy, he⟩ := exists_mem_witnessFormat_source s hd hfloor hP δ hx hdef
  exact ⟨y, hy, (coordinateOverlapPolynomial_eq_raw_of_mem s hd hfloor hP hy).trans he⟩

end PVMReverseBlocks

section PhysicalCoverage

variable {d : ℕ} {ρA ρB κA κB μA μB eA eB : Type*}
variable [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
variable [Fintype μA] [Fintype μB] [Fintype eA] [Fintype eB]
variable [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA] [DecidableEq κB]
variable [DecidableEq μA] [DecidableEq μB] [DecidableEq eA] [DecidableEq eB]

/-- The physical cover also uses the cubic polynomial map, without extra premises. -/
theorem PureProtocol.exists_pvm_extended_polynomial_witness
    (P : PureProtocol (Fin d) (Fin d) ρA ρB κA κB μA μB
      (Fin d × Fin d) (Fin d × Fin d) eA eB)
    (hd : 0 < d) {K : ℕ} {ε : ℝ}
    (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hM : IsIsometry M) (hK : NLQC.HasFootprint K P.resource μA μB)
    (hε : 0 ≤ ε ∧ ε ≤ 1 / 2)
    (hscore : 1 - ε ≤ scorePVM M P.operationalChannel) :
    ∃ hfloor : d ^ 2 ≤ 4 * K, ∃ s : PVMReverseShape d K,
      ∃ y ∈ (PVMReverseBlocks.witnessFormat s hd hfloor (PVMReverseShape.admissibleBudget_full s hd hfloor) (2 * Real.sqrt ε)).source,
        ‖(PVMReverseBlocks.coordinateOverlapPolynomial s hd hfloor (PVMReverseShape.admissibleBudget_full s hd hfloor)).eval y -
            overlapOutputCoordinates d Mᴴ‖ ≤ 2 * (d : ℝ) * Real.sqrt ε := by
  obtain ⟨hfloor, s, y, hy, he⟩ := P.exists_pvm_polynomial_witness hd M hM hK hε hscore
  refine ⟨hfloor, s, y, hy, ?_⟩
  rw [PVMReverseBlocks.coordinateOverlapPolynomial_eq_raw_of_mem s hd hfloor (PVMReverseShape.admissibleBudget_full s hd hfloor) hy]
  exact he

/-- The physical cover also uses the cubic polynomial map, without extra premises. -/
theorem MixedResource.exists_pvm_extended_polynomial_witness
    {n : ℕ} (m : MixedResource ρA ρB n)
    (VA : Matrix (κA × μA) (Fin d × ρA) ℂ)
    (VB : Matrix (κB × μB) (Fin d × ρB) ℂ)
    (DA : Matrix ((Fin d × Fin d) × eA) (κA × μB) ℂ)
    (DB : Matrix ((Fin d × Fin d) × eB) (κB × μA) ℂ)
    (hVA : IsIsometry VA) (hVB : IsIsometry VB)
    (hDA : IsIsometry DA) (hDB : IsIsometry DB)
    (hd : 0 < d) {K R : ℕ} {ε : ℝ}
    (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (hM : IsIsometry M)
    (hR : m.schmidtNumberLE R)
    (hK : R * Fintype.card μA * Fintype.card μB ≤ K)
    (hε : 0 ≤ ε ∧ ε ≤ 1 / 2)
    (hscore : 1 - ε ≤ scorePVM M (m.mixedChannel VA VB DA DB)) :
    ∃ hfloor : d ^ 2 ≤ 4 * K, ∃ s : PVMReverseShape d K,
      ∃ y ∈ (PVMReverseBlocks.witnessFormat s hd hfloor (PVMReverseShape.admissibleBudget_full s hd hfloor) (2 * Real.sqrt ε)).source,
        ‖(PVMReverseBlocks.coordinateOverlapPolynomial s hd hfloor (PVMReverseShape.admissibleBudget_full s hd hfloor)).eval y -
            overlapOutputCoordinates d Mᴴ‖ ≤ 2 * (d : ℝ) * Real.sqrt ε := by
  obtain ⟨hfloor, s, y, hy, he⟩ := m.exists_pvm_polynomial_witness VA VB DA DB hVA hVB hDA hDB hd M hM hR hK hε hscore
  refine ⟨hfloor, s, y, hy, ?_⟩
  rw [PVMReverseBlocks.coordinateOverlapPolynomial_eq_raw_of_mem s hd hfloor (PVMReverseShape.admissibleBudget_full s hd hfloor) hy]
  exact he

end PhysicalCoverage
end NLQC
