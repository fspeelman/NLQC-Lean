module

public import NLQC.Core.Localization.VaidmanLevelTwo
public import NLQC.Core.Localization.BasisEquivLocalization
public import NLQC.Papers.PauwelsLocalization.Localization

@[expose] public section

/-!
# Pauwels et al.: the classification within the finite Vaidman family
-/

namespace NLQC.Papers.PauwelsLocalization

open Matrix NLQC.Math NLQC.Core NLQC
open scoped Kronecker

local notation "Q2" => Fin 2 × Fin 2

/-- The representatives `n^{-1/2} repHat i`: `0` product, `1` Bell, `2` twisted, `3` pBSM,
`4` `E₂`, `5` tBSM, `6` `B₂`, `7` EJM (columns as in [PPDG]). -/
noncomputable abbrev rep (i : ℕ) : Matrix Q2 Q2 ℂ := repC i

/-- **The finite Vaidman family at level `k`**: equivalent to a basis of `V_k`. -/
def InVaidmanFamily (k : ℕ) (M : Matrix Q2 Q2 ℂ) : Prop :=
  ∃ M' ∈ vaidman pauliBasis k, BasisEquiv M' M

theorem InVaidmanFamily.of_basisEquiv {k : ℕ} {M M' : Matrix Q2 Q2 ℂ} (h : InVaidmanFamily k M)
    (h' : BasisEquiv M M') : InVaidmanFamily k M' := by
  obtain ⟨M₀, hM₀, he⟩ := h
  exact ⟨M₀, hM₀, he.trans h'⟩

theorem inVaidmanFamily_of_mem {k : ℕ} {M : Matrix Q2 Q2 ℂ} (h : M ∈ vaidman pauliBasis k) :
    InVaidmanFamily k M := ⟨M, h, BasisEquiv.refl M⟩

/-- **Bases in the one-ebit family are one-ebit localizable** (Definition 1): localizability
is invariant under equivalence (`NLQC.Core.IsLocalizable.of_basisEquiv`). -/
theorem InVaidmanFamily.oneEbit {M : Matrix Q2 Q2 ℂ} (h : InVaidmanFamily 1 M) :
    IsNEbitLocalizable (pvmProj M) 1 := by
  obtain ⟨M', hM', he⟩ := h
  have h' : IsLocalizableWithMaxEnt (pvmProj M') (2 ^ 1) := by
    simpa using vaidmanOne_isLocalizableWithMaxEnt pauliBasis hM'
  exact isNEbitLocalizable_of_maxEnt (h'.of_basisEquiv he)

/-- **Bases in the three-ebit family are three-ebit localizable** (Definition 1). -/
theorem InVaidmanFamily.threeEbit {M : Matrix Q2 Q2 ℂ} (h : InVaidmanFamily 2 M) :
    IsNEbitLocalizable (pvmProj M) 3 := by
  obtain ⟨M', hM', he⟩ := h
  have h' : IsLocalizableWithMaxEnt (pvmProj M') (2 ^ 3) := by
    simpa using vaidmanTwo_isLocalizableWithMaxEnt pauliBasis hM'
  exact isNEbitLocalizable_of_maxEnt (h'.of_basisEquiv he)

/-! ### Exact certificates for the representatives -/

set_option maxRecDepth 10000

theorem repExact_valid1 : ∀ i < 3, (repExact i).UnitaryR ZOmega.conj ∧
    (repExact i).LevelOneR ZOmega.conj := by decide +kernel

theorem repExact_valid2 : ∀ i < 8, (repExact i).UnitaryR ZOmega.conj ∧
    (repExact i).LevelTwoR ZOmega.conj := by decide +kernel

/-- The product, Bell and twisted bases are in the first level of the hierarchy. -/
theorem rep_mem_vaidman_one {i : ℕ} (hi : i < 3) : rep i ∈ vaidman pauliBasis 1 := by
  rw [rep, repC_eq_exact]
  exact (repExact i).vaidmanOne ZOmega.embedding (repExact_valid1 i hi).1 (repExact_valid1 i hi).2

/-- All eight representatives are in the second level of the hierarchy. -/
theorem rep_mem_vaidman_two {i : ℕ} (hi : i < 8) : rep i ∈ vaidman pauliBasis 2 := by
  rw [rep, repC_eq_exact]
  exact (repExact i).vaidmanTwo ZOmega.embedding (repExact_valid2 i hi).1 (repExact_valid2 i hi).2

/-! ### Invariants (`app:properties`) -/

/-- The Bloch-overlap power sums `∑ (tr ρ_A(ψ_j)ρ_A(ψ_k))^p + ∑ (tr ρ_B(ψ_j)ρ_B(ψ_k))^p` of
the representatives for `p = 2, 3, 4`. -/
def blochValues : List (ℚ × ℚ × ℚ) :=
  [(16, 16, 16), (8, 4, 2), (14, 13, 25 / 2), (10, 7, 11 / 2), (21 / 2, 31 / 4, 777 / 128),
    (10, 7, 41 / 8), (19 / 2, 25 / 4, 139 / 32), (19 / 2, 53 / 8, 661 / 128)]

/-- The exact power sums `n^{2p}` times the values. -/
def blochNumerators : List (ℤ × ℤ × ℤ) :=
  [(16, 16, 16), (128, 256, 512), (224, 832, 3200), (160, 448, 1408), (2688, 31744, 397824),
    (2560, 28672, 335872), (2432, 25600, 284672), (38912, 1736704, 86638592)]

theorem blochSumZ_rep : ∀ i < 8,
    blochSumZ (repHat i) 2 = ((blochNumerators.getD i (0, 0, 0)).1 : ZOmega) ∧
    blochSumZ (repHat i) 3 = ((blochNumerators.getD i (0, 0, 0)).2.1 : ZOmega) ∧
    blochSumZ (repHat i) 4 = ((blochNumerators.getD i (0, 0, 0)).2.2 : ZOmega) := by
  decide +kernel

theorem blochValues_eq : ∀ i < 8,
    (blochValues.getD i 0).1 = (blochNumerators.getD i (0, 0, 0)).1 / (repNorm i : ℚ) ^ 4 ∧
    (blochValues.getD i 0).2.1 = (blochNumerators.getD i (0, 0, 0)).2.1 / (repNorm i : ℚ) ^ 6 ∧
    (blochValues.getD i 0).2.2 = (blochNumerators.getD i (0, 0, 0)).2.2 / (repNorm i : ℚ) ^ 8 := by
  decide +kernel

theorem repNorm_pos : ∀ i < 8, 0 < repNorm i := by decide

/-- **The invariants of the representatives** (`app:properties`). -/
theorem blochPowerSum_rep {i : ℕ} (hi : i < 8) :
    blochPowerSum (rep i) 2 = ((blochValues.getD i 0).1 : ℂ) ∧
    blochPowerSum (rep i) 3 = ((blochValues.getD i 0).2.1 : ℂ) ∧
    blochPowerSum (rep i) 4 = ((blochValues.getD i 0).2.2 : ℂ) := by
  obtain ⟨h2, h3, h4⟩ := blochSumZ_rep i hi
  obtain ⟨v2, v3, v4⟩ := blochValues_eq i hi
  have hn := repNorm_pos i hi
  simp only [rep, repC, blochPowerSum_smul_cpx hn, h2, h3, h4, v2, v3, v4, ZOmega.toC_intCast]
  push_cast
  exact ⟨rfl, rfl, rfl⟩

theorem blochValues_injective : ∀ i < 8, ∀ j < 8, blochValues.getD i 0 = blochValues.getD j 0 →
    i = j := by decide +kernel

/-- **The eight representatives are pairwise inequivalent.** -/
theorem rep_inequivalent {i j : ℕ} (hi : i < 8) (hj : j < 8) (h : BasisEquiv (rep i) (rep j)) :
    i = j := by
  apply blochValues_injective i hi j hj
  obtain ⟨a2, a3, a4⟩ := blochPowerSum_rep hi
  obtain ⟨b2, b3, b4⟩ := blochPowerSum_rep hj
  have e2 := h.blochPowerSum_eq 2
  have e3 := h.blochPowerSum_eq 3
  have e4 := h.blochPowerSum_eq 4
  rw [a2, b2] at e2
  rw [a3, b3] at e3
  rw [a4, b4] at e4
  have := Prod.ext (Rat.cast_injective e2.symm) (Prod.ext (Rat.cast_injective e3.symm)
    (Rat.cast_injective e4.symm))
  exact this

/-! ### Theorem 1 -/

/-- **[PPDG, Theorem 1]** Within the one-ebit finite Vaidman family there are exactly three
equivalence classes: a basis is in the family iff it is equivalent to the product basis, the
Bell basis or the `π/2`-twisted basis, and these three are pairwise inequivalent. -/
theorem theorem_one :
    (∀ M : Matrix Q2 Q2 ℂ, InVaidmanFamily 1 M ↔ ∃ i < 3, BasisEquiv (rep i) M) ∧
      ∀ i < 3, ∀ j < 3, BasisEquiv (rep i) (rep j) → i = j := by
  refine ⟨fun M => ⟨?_, ?_⟩, fun i hi j hj h => rep_inequivalent (by omega) (by omega) h⟩
  · rintro ⟨M', hM', he⟩
    obtain ⟨i, hi, hi'⟩ := vaidman_one_classified hM'
    exact ⟨i, hi, hi'.trans he⟩
  · rintro ⟨i, hi, he⟩
    exact (inVaidmanFamily_of_mem (rep_mem_vaidman_one hi)).of_basisEquiv he

/-! ### Theorem 2 -/

/-- **[PPDG, Theorem 2]** Within the three-ebit finite Vaidman family (level 2 of the hierarchy)
there are exactly eight equivalence classes: a basis is in the family iff it is equivalent to
the product basis, BSM, the twisted basis, pBSM, `E₂`, tBSM, `B₂` or EJM, and these eight are
pairwise inequivalent. -/
theorem theorem_two :
    (∀ M : Matrix Q2 Q2 ℂ, InVaidmanFamily 2 M ↔ ∃ i < 8, BasisEquiv (rep i) M) ∧
      ∀ i < 8, ∀ j < 8, BasisEquiv (rep i) (rep j) → i = j := by
  refine ⟨fun M => ⟨?_, ?_⟩, fun i hi j hj h => rep_inequivalent hi hj h⟩
  · rintro ⟨M', hM', he⟩
    obtain ⟨i, hi, hi'⟩ := vaidman_two_classified hM'
    exact ⟨i, hi, hi'.trans he⟩
  · rintro ⟨i, hi, he⟩
    exact (inVaidmanFamily_of_mem (rep_mem_vaidman_two hi)).of_basisEquiv he

/-- The one-ebit family is contained in the three-ebit family. -/
theorem inVaidmanFamily_one_two {M : Matrix Q2 Q2 ℂ} (h : InVaidmanFamily 1 M) :
    InVaidmanFamily 2 M := by
  obtain ⟨i, hi, he⟩ := (theorem_one.1 M).mp h
  exact (theorem_two.1 M).mpr ⟨i, by omega, he⟩

/-! ### Erratum: the printed form of `def:equivalence` -/

/-! The Hadamard gate `hadamardC = 2^{-1/2} hadamardHat` is `NLQC.Core.hadamardC`. -/

/-- The permutation relating `BSM (H ⊗ I)` to `H ⊗ H`. -/
def erratumPerm : Matrix Q2 Q2 ZOmega := permZ [0, 2, 3, 1]

theorem erratum_identities :
    hadamardHatᴴ * hadamardHat = ((2 : ℕ) : ZOmega) • 1 ∧
    repHat 1 * (hadamardHat ⊗ₖ 1) = (hadamardHat ⊗ₖ hadamardHat) * repHat 0 * erratumPerm ∧
    repNorm 0 = 1 ∧ repNorm 1 = 2 ∧ erratumPermᴴ * erratumPerm = 1 ∧
    IsRowMonomialR erratumPerm := by decide +kernel

/-- **Erratum** (`def:equivalence` as printed, `M' = M (U_A ⊗ U_B) P̃ Φ`): right multiplication
of the Bell basis by the local unitary `H ⊗ I` gives a basis equivalent to the product basis.
With that reading the Bell and product classes of Theorem 1 would coincide; local unitaries act
on the basis vectors, i.e. on the left (`NLQC.Core.BasisEquiv`). -/
theorem printed_equivalence_collapses :
    hadamardC ∈ unitaryGroup (Fin 2) ℂ ∧
      BasisEquiv (rep 0) (rep 1 * (hadamardC ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
      ¬ BasisEquiv (rep 0) (rep 1) := by
  obtain ⟨hH, hid, h0, h1, hP, hPm⟩ := erratum_identities
  have hHu : hadamardC ∈ unitaryGroup (Fin 2) ℂ := smul_cpx_mem_unitary two_pos hH
  refine ⟨hHu, ⟨hadamardC, hadamardC, false, cpx erratumPerm, hHu, hHu, ⟨?_, hPm.map _⟩, ?_⟩,
    fun h => absurd (rep_inequivalent (by norm_num) (by norm_num) h) (by norm_num)⟩
  · rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ← cpx_ct, ← cpx_mul, hP, cpx_one]
  · have hsq : ((Real.sqrt (2 : ℕ))⁻¹ : ℂ) * ((Real.sqrt (2 : ℕ))⁻¹ : ℂ) =
        ((Real.sqrt (2 : ℕ))⁻¹ : ℂ) * (Real.sqrt (1 : ℕ) : ℂ)⁻¹ *
          ((Real.sqrt (2 : ℕ))⁻¹ : ℂ) := by simp
    simp only [rep, repC, hadamardC, h0, h1, swapIf, Bool.false_eq_true, ↓reduceIte,
      Matrix.mul_one, kronecker_smul, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    rw [← cpx_one, ← cpx_kronecker, ← cpx_kronecker, ← cpx_mul, ← cpx_mul, ← cpx_mul, hid, hsq]
    simp only [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, inv_one, mul_one]
    ring_nf

end NLQC.Papers.PauwelsLocalization
