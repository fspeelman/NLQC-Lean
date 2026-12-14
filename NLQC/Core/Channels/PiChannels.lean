module

public import NLQC.Core.Localization.MeasureCopy

@[expose] public section

/-!
# Tensor products of families of channels

For a finite index type `J` and channels `Φ_j : Matrix ι ι ℂ → Matrix κ κ ℂ`, `piKron Φ` is
`⊗_j Φ_j` acting on `Matrix (J → ι) (J → ι) ℂ`.

* `piKronMat X`: the tensor product `⊗_j X_j` of a family of matrices; `piKronMat_mul`,
  `piKronMat_conjTranspose`, `piKronMat_single`, `isIsometry_piKronMat`.
* `piKron Φ` is characterized by `piKron Φ (piKronMat X) = piKronMat (Φ_j X_j)` (`piKron_piKronMat`,
  `linearMap_ext_piKronMat`); `piKron_comp`, `piKron_adConj`, `piKron_measureMap`.
* `piKron_reindex`: relabelling the index type; `piKron_cons`: over `Fin (k + 1)` it is
  `Φ_0 ⊗ piKron (Φ ∘ succ)` up to reindexing.
* `IsChannel.piKron` and `diamondError_piKron_le`: errors of parallel families add.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

section PiMat

variable {J ι κ ν : Type} [Fintype J]

/-- The tensor product `⊗_j X_j` of a family of matrices. -/
def piKronMat (X : J → Matrix ι κ ℂ) : Matrix (J → ι) (J → κ) ℂ :=
  fun s t => ∏ j, X j (s j) (t j)

theorem piKronMat_apply (X : J → Matrix ι κ ℂ) (s : J → ι) (t : J → κ) :
    piKronMat X s t = ∏ j, X j (s j) (t j) := rfl

theorem piKronMat_mul [DecidableEq J] [Fintype κ] (A : J → Matrix ι κ ℂ) (B : J → Matrix κ ν ℂ) :
    piKronMat A * piKronMat B = piKronMat (fun j => A j * B j) := by
  ext s u
  simp only [Matrix.mul_apply, piKronMat_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j k => A j (s j) k * B j k (u j))).symm

theorem piKronMat_conjTranspose (A : J → Matrix ι κ ℂ) :
    (piKronMat A)ᴴ = piKronMat (fun j => (A j)ᴴ) := by
  ext s t
  simp [piKronMat_apply, Matrix.conjTranspose_apply]

theorem piKronMat_one [DecidableEq ι] : piKronMat (fun _ : J => (1 : Matrix ι ι ℂ)) = 1 := by
  ext s t
  simp only [piKronMat_apply, Matrix.one_apply]
  by_cases h : s = t
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem piKronMat_single [DecidableEq ι] [DecidableEq κ] (s : J → ι) (t : J → κ) :
    piKronMat (fun j => Matrix.single (s j) (t j) (1 : ℂ)) = Matrix.single s t 1 := by
  ext p q
  simp only [piKronMat_apply, Matrix.single_apply]
  by_cases h : s = p ∧ t = q
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp only [h, ↓reduceIte]
    rcases not_and_or.mp h with h | h
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem isIsometry_piKronMat [DecidableEq J] [Fintype ι] [DecidableEq κ] {A : J → Matrix ι κ ℂ}
    (hA : ∀ j, IsIsometry (A j)) : IsIsometry (piKronMat A) := by
  unfold IsIsometry
  rw [piKronMat_conjTranspose, piKronMat_mul]
  have h : (fun j => (A j)ᴴ * A j) = fun _ => (1 : Matrix κ κ ℂ) := funext hA
  rw [h]
  exact piKronMat_one

end PiMat

section PiKron

variable {J ι κ ν : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]

/-- **The tensor product `⊗_j Φ_j` of a family of linear maps on matrices.** -/
noncomputable def piKron (Φ : J → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    Matrix (J → ι) (J → ι) ℂ →ₗ[ℂ] Matrix (J → κ) (J → κ) ℂ where
  toFun X := Matrix.of fun p q => ∑ s, ∑ t,
    (∏ j, Φ j (Matrix.single (s j) (t j) 1) (p j) (q j)) * X s t
  map_add' X Y := by
    ext p q
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext p q
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring

theorem piKron_apply (Φ : J → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : Matrix (J → ι) (J → ι) ℂ)
    (p q : J → κ) :
    piKron Φ X p q = ∑ s, ∑ t, (∏ j, Φ j (Matrix.single (s j) (t j) 1) (p j) (q j)) * X s t :=
  rfl

/-- **The defining identity** `(⊗_j Φ_j)(⊗_j X_j) = ⊗_j Φ_j X_j`. -/
theorem piKron_piKronMat (Φ : J → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : J → Matrix ι ι ℂ) :
    piKron Φ (piKronMat X) = piKronMat (fun j => Φ j (X j)) := by
  ext p q
  rw [piKron_apply, piKronMat_apply]
  simp only [fun j => linearMap_matrix_apply (Φ j) (X j) (p j) (q j), piKronMat_apply]
  have h : ∀ j, ∑ a, ∑ b, Φ j (Matrix.single a b 1) (p j) (q j) * X j a b =
      ∑ ab : ι × ι, Φ j (Matrix.single ab.1 ab.2 1) (p j) (q j) * X j ab.1 ab.2 := fun j => by
    rw [Fintype.sum_prod_type]
  simp only [h, Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow J (fun _ => ι) (fun _ => ι)).symm _ _
    fun st => ?_
  simp [Finset.prod_mul_distrib]

/-- **Linear maps on `Matrix (J → ι) (J → ι)` agree if they agree on tensor products.** -/
theorem linearMap_ext_piKronMat {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {L₁ L₂ : Matrix (J → ι) (J → ι) ℂ →ₗ[ℂ] M}
    (h : ∀ X : J → Matrix ι ι ℂ, L₁ (piKronMat X) = L₂ (piKronMat X)) : L₁ = L₂ := by
  apply linearMap_ext_single
  intro s t
  have := h (fun j => Matrix.single (s j) (t j) 1)
  rwa [piKronMat_single] at this

theorem piKron_comp [Fintype κ] [DecidableEq κ] (Ψ : J → Matrix κ κ ℂ →ₗ[ℂ] Matrix ν ν ℂ)
    (Φ : J → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    piKron (fun j => (Ψ j).comp (Φ j)) = (piKron Ψ).comp (piKron Φ) := by
  apply linearMap_ext_piKronMat
  intro X
  simp only [LinearMap.comp_apply, piKron_piKronMat]

theorem piKron_adConj (A : J → Matrix κ ι ℂ) :
    piKron (fun j => adConj (A j)) = adConj (piKronMat A) := by
  apply linearMap_ext_piKronMat
  intro X
  rw [piKron_piKronMat, adConj_apply, piKronMat_conjTranspose, piKronMat_mul, piKronMat_mul]
  simp only [adConj_apply]

theorem piKron_congr {Φ Ψ : J → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (h : ∀ j, Φ j = Ψ j) :
    piKron Φ = piKron Ψ := by
  rw [funext h]

/-- **Relabelling the index type.** -/
theorem piKron_reindex {J' : Type} [Fintype J'] [DecidableEq J'] (e : J ≃ J')
    (Φ : J → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    piKron Φ = (reindexMap (Equiv.arrowCongr e (Equiv.refl κ)).symm).comp
      ((piKron (fun j' => Φ (e.symm j'))).comp
        (reindexMap (Equiv.arrowCongr e (Equiv.refl ι)))) := by
  apply linearMap_ext_piKronMat
  intro X
  have hX : reindexMap (Equiv.arrowCongr e (Equiv.refl ι)) (piKronMat X) =
      piKronMat (fun j' => X (e.symm j')) := by
    ext s t
    simp only [reindexMap_apply, Matrix.submatrix_apply, piKronMat_apply, Equiv.arrowCongr_symm,
      Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id_eq,
      Equiv.symm_symm]
    exact Fintype.prod_equiv e _ _ fun j => by simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hX, piKron_piKronMat, piKron_piKronMat]
  ext s t
  simp only [reindexMap_apply, Matrix.submatrix_apply, piKronMat_apply, Equiv.symm_symm,
    Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
  exact Fintype.prod_equiv e _ _ fun j => by simp

/-- Over an empty index type, `piKron` is a relabelling of one-point types. -/
theorem piKron_of_isEmpty [IsEmpty J] (Φ : J → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    piKron Φ = reindexMap (Equiv.ofUnique (J → ι) (J → κ)) := by
  apply linearMap_ext_piKronMat
  intro X
  rw [piKron_piKronMat]
  ext s t
  simp [piKronMat_apply, reindexMap_apply]

/-- **The inductive step**: `⊗_{j : Fin (k+1)} Φ_j = Φ_0 ⊗ (⊗_{j : Fin k} Φ_{j+1})`. -/
theorem piKron_cons {k : ℕ} (Φ : Fin (k + 1) → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    piKron Φ = (reindexMap (Fin.consEquiv fun _ => κ)).comp
      ((kronMap (Φ 0) (piKron (fun j => Φ j.succ))).comp
        (reindexMap (Fin.consEquiv fun _ => ι).symm)) := by
  apply linearMap_ext_piKronMat
  intro X
  have hX : reindexMap (Fin.consEquiv fun _ => ι).symm (piKronMat X) =
      X 0 ⊗ₖ piKronMat (fun j => X j.succ) := by
    ext ⟨a, s⟩ ⟨b, t⟩
    simp [reindexMap_apply, piKronMat_apply, Fin.prod_univ_succ, kroneckerMap_apply]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hX, kronMap_kronecker, piKron_piKronMat,
    piKron_piKronMat]
  ext s t
  simp [reindexMap_apply, piKronMat_apply, Fin.prod_univ_succ, kroneckerMap_apply, Fin.tail]

theorem isChannel_piKron_fin [Fintype κ] [DecidableEq κ] :
    ∀ {k : ℕ} {Φ : Fin k → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}, (∀ j, IsChannel (Φ j)) →
      IsChannel (piKron Φ)
  | 0, Φ, _ => by
    rw [piKron_of_isEmpty]
    exact isChannel_reindexMap _
  | k + 1, Φ, hΦ => by
    rw [piKron_cons]
    exact (isChannel_reindexMap _).comp (((hΦ 0).kronMap
      (isChannel_piKron_fin fun j => hΦ j.succ)).comp (isChannel_reindexMap _))

/-- **Tensor products of channels are channels.** -/
theorem IsChannel.piKron [Fintype κ] [DecidableEq κ] {Φ : J → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hΦ : ∀ j, IsChannel (Φ j)) : IsChannel (NLQC.Core.piKron Φ) := by
  rw [piKron_reindex (Fintype.equivFin J)]
  exact (isChannel_reindexMap _).comp ((isChannel_piKron_fin fun j => hΦ _).comp
    (isChannel_reindexMap _))

theorem diamondError_piKron_le_fin [Fintype κ] [DecidableEq κ] :
    ∀ {k : ℕ} {Φ Ψ : Fin k → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}, (∀ j, IsChannel (Φ j)) →
      (∀ j, IsChannel (Ψ j)) →
      diamondError (piKron Φ) (piKron Ψ) ≤ ∑ j, diamondError (Φ j) (Ψ j)
  | 0, Φ, Ψ, _, _ => by
    rw [piKron_of_isEmpty, piKron_of_isEmpty, diamondError_self]
    simp
  | k + 1, Φ, Ψ, hΦ, hΨ => by
    rw [piKron_cons, piKron_cons, Fin.sum_univ_succ]
    refine (diamondError_channel_comp_le (isChannel_reindexMap _) _ _).trans
      ((diamondError_comp_channel_le (isChannel_reindexMap _) _ _).trans
        ((diamondError_kronMap_le (isChannel_piKron_fin fun j => hΦ j.succ) (hΨ 0)).trans
          (add_le_add le_rfl (diamondError_piKron_le_fin (fun j => hΦ j.succ)
            (fun j => hΨ j.succ)))))

/-- **Errors of parallel families add.** -/
theorem diamondError_piKron_le [Fintype κ] [DecidableEq κ]
    {Φ Ψ : J → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : ∀ j, IsChannel (Φ j))
    (hΨ : ∀ j, IsChannel (Ψ j)) :
    diamondError (piKron Φ) (piKron Ψ) ≤ ∑ j, diamondError (Φ j) (Ψ j) := by
  rw [piKron_reindex (Fintype.equivFin J) Φ, piKron_reindex (Fintype.equivFin J) Ψ]
  refine (diamondError_channel_comp_le (isChannel_reindexMap _) _ _).trans
    ((diamondError_comp_channel_le (isChannel_reindexMap _) _ _).trans
      ((diamondError_piKron_le_fin (fun j => hΦ _) (fun j => hΨ _)).trans (le_of_eq ?_)))
  exact Fintype.sum_equiv (Fintype.equivFin J).symm _ _ fun j => rfl

end PiKron

end NLQC.Core
