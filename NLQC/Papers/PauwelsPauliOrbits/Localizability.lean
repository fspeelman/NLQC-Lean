module

public import NLQC.Papers.PauwelsPauliOrbits.TetraBasis
public import NLQC.Core.Localization.CliffordVaidman

@[expose] public section

/-!
# Pauwels et al.: Clifford level and localizability of tetrahedral orbit bases
-/

namespace NLQC.Papers.PauwelsPauliOrbits

open Matrix NLQC.Math NLQC.Core NLQC

variable {d n : ℕ} [NeZero d]

/-- **Theorem `lem:localizability`, as an equivalence**: for paper level `k + 2 ≥ 2`,
`V = C_diag† D H^{⊗(n+1)} ∈ 𝒞_{k+2} ↔ D ∈ 𝒞_{k+2}`. -/
theorem fidPrep_mem_cliffordLevel_iff (D : Matrix (Fin (n + 1) → ZMod d) (Fin (n + 1) → ZMod d) ℂ)
    (k : ℕ) :
    fidPrep d n D ∈ cliffordLevel d (Fin (n + 1)) (k + 1) ↔
      D ∈ cliffordLevel d (Fin (n + 1)) (k + 1) := by
  have hC := cDiag_mem_cliffordLevel_one (d := d) (n := n)
  have hF := piFourier_mem_cliffordLevel_one (N := d) (ι := Fin (n + 1))
  rw [fidPrep_eq]
  constructor
  · intro h
    have := clifford_sandwich_mem hC (clifford_star_mem hF) h
    have hC1 := (mem_unitaryGroup_iff).mp hC.1
    have hF1 := (mem_unitaryGroup_iff).mp hF.1
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hC1, Matrix.one_mul, Matrix.mul_assoc, hF1,
      Matrix.mul_one] at this
  · exact fun h => clifford_sandwich_mem (clifford_star_mem hC) hF h

/-- The readout version: `V† ∈ 𝒞_{k+2} ↔ D ∈ 𝒞_{k+2}` for a diagonal unitary `D`. -/
theorem star_fidPrep_mem_cliffordLevel_iff {dv : (Fin (n + 1) → ZMod d) → ℂ}
    (hdv : IsUnimodular dv) (k : ℕ) :
    star (fidPrep d n (diagonal dv)) ∈ cliffordLevel d (Fin (n + 1)) (k + 1) ↔
      diagonal dv ∈ cliffordLevel d (Fin (n + 1)) (k + 1) := by
  have hC := cDiag_mem_cliffordLevel_one (d := d) (n := n)
  have hF := piFourier_mem_cliffordLevel_one (N := d) (ι := Fin (n + 1))
  have hstar : star (fidPrep d n (diagonal dv)) =
      star (piFourier d (Fin (n + 1))) * diagonal (star dv) * cDiag d n := by
    rw [fidPrep_eq, star_mul, star_mul, star_star, star_eq_conjTranspose (diagonal dv),
      diagonal_conjTranspose, Matrix.mul_assoc]
  rw [hstar]
  constructor
  · intro h
    have := clifford_sandwich_mem hF (clifford_star_mem hC) h
    have e : piFourier d (Fin (n + 1)) * (star (piFourier d (Fin (n + 1))) *
        diagonal (star dv) * cDiag d n) * star (cDiag d n) = diagonal (star dv) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (mem_unitaryGroup_iff).mp hF.1, Matrix.one_mul,
        Matrix.mul_assoc, (mem_unitaryGroup_iff).mp hC.1, Matrix.mul_one]
    rw [e] at this
    have := diagonal_star_mem_cliffordLevel (k + 1) hdv.star this
    rwa [star_star] at this
  · intro h
    exact clifford_sandwich_mem (clifford_star_mem hF) hC
      (diagonal_star_mem_cliffordLevel (k + 1) hdv h)

/-- **Theorem `lem:localizability`** (`eq:fiducial_determines_Clifford`): for paper level
`k + 2 ≥ 2`, `D_α ∈ 𝒞_{k+2} ⇒ M_ψ ∈ 𝒞_{k+2}` for the fiducial `ψ = V e₀`. -/
theorem localizability {dv : (Fin (n + 1) → ZMod d) → ℂ} {k : ℕ}
    (h : diagonal dv ∈ cliffordLevel d (Fin (n + 1)) (k + 1)) :
    orbitU d n (fiducial d n dv) ∈ cliffordLevel d (Fin (n + 1)) (k + 1) := by
  rw [orbitU_fiducial]
  exact (fidPrep_mem_cliffordLevel_iff _ k).mpr h

/-- The readout `M_ψ†` has the same level. -/
theorem localizability_star {dv : (Fin (n + 1) → ZMod d) → ℂ} (hdv : IsUnimodular dv) {k : ℕ}
    (h : diagonal dv ∈ cliffordLevel d (Fin (n + 1)) (k + 1)) :
    star (orbitU d n (fiducial d n dv)) ∈ cliffordLevel d (Fin (n + 1)) (k + 1) := by
  rw [orbitU_fiducial]
  exact (star_fidPrep_mem_cliffordLevel_iff hdv k).mpr h

/-- **The Clifford level of an orthonormal orbit basis is the level of its phase gate**: every
orthonormal orbit has a unique normal form `ψ = V e₀`, and for every paper level `k + 2 ≥ 2`
both `M_ψ` and `M_ψ†` are in `𝒞_{k+2}` iff `D` is. -/
theorem orbitU_mem_cliffordLevel_iff {ψ : (Fin (n + 1) → ZMod d) → ℂ}
    (hψ : orbitU d n ψ ∈ unitaryGroup (Fin (n + 1) → ZMod d) ℂ) :
    ∃ dv, IsUnimodular dv ∧ ψ = fiducial d n dv ∧ ∀ k,
      (orbitU d n ψ ∈ cliffordLevel d (Fin (n + 1)) (k + 1) ↔
        diagonal dv ∈ cliffordLevel d (Fin (n + 1)) (k + 1)) ∧
      (star (orbitU d n ψ) ∈ cliffordLevel d (Fin (n + 1)) (k + 1) ↔
        diagonal dv ∈ cliffordLevel d (Fin (n + 1)) (k + 1)) := by
  obtain ⟨dv, hdv, rfl⟩ := (orbitU_mem_unitaryGroup_iff ψ).mp hψ
  refine ⟨dv, hdv, rfl, fun k => ?_⟩
  rw [orbitU_fiducial]
  exact ⟨fidPrep_mem_cliffordLevel_iff _ k, star_fidPrep_mem_cliffordLevel_iff hdv k⟩

/-! ### Proposition 1 and the localization protocols -/

/-- **`𝒞_k ⊆ 𝒱_k` for the orbit readout** (Proposition 1 orientation, any data sites `A`). -/
theorem star_orbitU_mem_weylVaidman {dv : (Fin (n + 1) → ZMod d) → ℂ} (hdv : IsUnimodular dv)
    {k : ℕ} (h : diagonal dv ∈ cliffordLevel d (Fin (n + 1)) (k + 1)) (A : Fin (n + 1) → Prop) :
    star (orbitU d n (fiducial d n dv)) ∈ weylVaidman d (Fin (n + 1)) A (k + 1) :=
  cliffordLevel_subset_weylVaidman A (k + 1) (localizability_star hdv h)

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The orbit basis on a bipartition `σ` of the sites into Alice's and Bob's halves: rows and
column labels transported to `(κ → ℤ/d) × (κ → ℤ/d)`. -/
noncomputable def splitBasis (σ : Fin (n + 1) ≃ κ ⊕ κ)
    (M : Matrix (Fin (n + 1) → ZMod d) (Fin (n + 1) → ZMod d) ℂ) :
    Matrix ((κ → ZMod d) × (κ → ZMod d)) ((κ → ZMod d) × (κ → ZMod d)) ℂ :=
  M.submatrix (splitEquiv σ).symm (splitEquiv σ).symm

omit [NeZero d] [Fintype κ] [DecidableEq κ] in
theorem splitBasis_submatrix (σ : Fin (n + 1) ≃ κ ⊕ κ)
    (M : Matrix (Fin (n + 1) → ZMod d) (Fin (n + 1) → ZMod d) ℂ) :
    (splitBasis σ M).submatrix (splitEquiv σ) (splitEquiv σ) = M := by
  simp only [splitBasis, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

omit [Fintype κ] [DecidableEq κ] in
/-- The basis vectors of `splitBasis`: column `z` is the orbit vector `U_g ψ`, `g = e⁻¹ z`. -/
theorem splitBasis_orbitU_apply (σ : Fin (n + 1) ≃ κ ⊕ κ) (ψ : (Fin (n + 1) → ZMod d) → ℂ)
    (p z : (κ → ZMod d) × (κ → ZMod d)) :
    splitBasis σ (orbitU d n ψ) p z =
      (tetraOp d n ((splitEquiv σ).symm z) *ᵥ ψ) ((splitEquiv σ).symm p) := rfl

/-- **Proposition 1 adapter**: the transported orbit basis is in the library hierarchy
`vaidman (piWeylBasis d κ) (k + 1)` when `D ∈ 𝒞_{k+2}`. -/
theorem splitBasis_mem_vaidman (σ : Fin (n + 1) ≃ κ ⊕ κ) {dv : (Fin (n + 1) → ZMod d) → ℂ}
    (hdv : IsUnimodular dv) {k : ℕ} (h : diagonal dv ∈ cliffordLevel d (Fin (n + 1)) (k + 1)) :
    splitBasis σ (orbitU d n (fiducial d n dv)) ∈ vaidman (piWeylBasis d κ) (k + 1) := by
  refine mem_vaidman_of_star_mem_cliffordLevel σ ?_
  rw [splitBasis_submatrix]
  exact localizability_star hdv h

/-- **Paper level 2, one round**: if `D ∈ 𝒞₂` the orbit basis (grouped by `σ`) is localized by
the actual one-round blind-teleportation protocol with the maximally entangled state of rank
`d^{|κ|}`. -/
theorem orbitBasis_localizes_one (σ : Fin (n + 1) ≃ κ ⊕ κ) {dv : (Fin (n + 1) → ZMod d) → ℂ}
    (hdv : IsUnimodular dv) (h : diagonal dv ∈ cliffordLevel d (Fin (n + 1)) 1) :
    ∃ (hM : splitBasis σ (orbitU d n (fiducial d n dv)) ∈ vaidman (piWeylBasis d κ) 1)
      (f : (κ → ZMod d) × (κ → ZMod d) → (κ → ZMod d) × (κ → ZMod d) →
        (κ → ZMod d) × (κ → ZMod d)),
      LocalizesPOVM (rankOneScheme (fun z p => splitBasis σ (orbitU d n (fiducial d n dv)) p z)
        (sum_pureState_columns hM.1) (bellVector (piWeylBasis d κ))
        (sum_pureState_bellVector _) f)
        (maxEntangled (κ → ZMod d)) (pvmProj (splitBasis σ (orbitU d n (fiducial d n dv)))) := by
  refine localizes_of_star_mem_cliffordLevel_one σ ?_
  rw [splitBasis_submatrix]
  exact localizability_star hdv h

theorem orbitBasis_isLocalizable_one (σ : Fin (n + 1) ≃ κ ⊕ κ)
    {dv : (Fin (n + 1) → ZMod d) → ℂ} (hdv : IsUnimodular dv)
    (h : diagonal dv ∈ cliffordLevel d (Fin (n + 1)) 1) :
    IsLocalizableWithMaxEnt (pvmProj (splitBasis σ (orbitU d n (fiducial d n dv))))
      (d ^ Fintype.card κ) := by
  refine isLocalizableWithMaxEnt_of_star_mem_cliffordLevel_one σ ?_
  rw [splitBasis_submatrix]
  exact localizability_star hdv h

/-- **Paper level 3, three ebits per qudit pair**: if `D ∈ 𝒞₃` the orbit basis (grouped by `σ`)
is localized by the actual three-ebit protocol with the maximally entangled state of rank
`d^{3|κ|}`. -/
theorem orbitBasis_localizes_two (σ : Fin (n + 1) ≃ κ ⊕ κ) {dv : (Fin (n + 1) → ZMod d) → ℂ}
    (hdv : IsUnimodular dv) (h : diagonal dv ∈ cliffordLevel d (Fin (n + 1)) 2) :
    ∃ (hM : splitBasis σ (orbitU d n (fiducial d n dv)) ∈ vaidman (piWeylBasis d κ) 2)
      (f : ((κ → ZMod d) × (κ → ZMod d)) × ((κ → ZMod d) × (κ → ZMod d)) →
        ((κ → ZMod d) × (κ → ZMod d)) × ((κ → ZMod d) × (κ → ZMod d)) →
          (κ → ZMod d) × (κ → ZMod d)),
      LocalizesPOVM (rankOneScheme
        (aliceVecTwo (piWeylBasis d κ) (splitBasis σ (orbitU d n (fiducial d n dv))))
        (sum_pureState_aliceVecTwo _ hM.1)
        (bobVecTwo (piWeylBasis d κ) (splitBasis σ (orbitU d n (fiducial d n dv))))
        (sum_pureState_bobVecTwo _ hM.1) f)
        (maxEntangled ((κ → ZMod d) × ((κ → ZMod d) × (κ → ZMod d))))
        (pvmProj (splitBasis σ (orbitU d n (fiducial d n dv)))) := by
  refine localizes_of_star_mem_cliffordLevel_two σ ?_
  rw [splitBasis_submatrix]
  exact localizability_star hdv h

theorem orbitBasis_isLocalizable_two (σ : Fin (n + 1) ≃ κ ⊕ κ)
    {dv : (Fin (n + 1) → ZMod d) → ℂ} (hdv : IsUnimodular dv)
    (h : diagonal dv ∈ cliffordLevel d (Fin (n + 1)) 2) :
    IsLocalizableWithMaxEnt (pvmProj (splitBasis σ (orbitU d n (fiducial d n dv))))
      ((d ^ Fintype.card κ) ^ 3) := by
  refine isLocalizableWithMaxEnt_of_star_mem_cliffordLevel_two σ ?_
  rw [splitBasis_submatrix]
  exact localizability_star hdv h

end NLQC.Papers.PauwelsPauliOrbits
