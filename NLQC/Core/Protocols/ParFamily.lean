module

public import NLQC.Core.Protocols.ControlledTasks
public import NLQC.Core.Channels.PiChannels

@[expose] public section

/-!
# Parallel composition of a family of protocols

`parFamily P` runs the protocols `P j` (`j : J`, a finite type) side by side, each with its own
resource. It is built from `ControlledNLQC.par` by recursion over `Fin k` and relabelled along
`J ≃ Fin k`; no other resource is used.

* `channel_parFamily`: its channel is `⊗_j (P j).channel x y`, with the registers regrouped by
  laboratory.
* `ImplementsControlled.parFamily`: if each `P j` implements `T j` with error `δ j`, the family
  implements `⊗_j T j` with error `Σ_j δ j`.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

/-! ### One-point registers -/

theorem IsChannel.trace_eq {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsChannel Φ) (X : Matrix ι ι ℂ) :
    (Φ X).trace = X.trace := by
  obtain ⟨n, F, hF, rfl⟩ := hΦ
  rw [channelOf_apply, trace_ptraceB, Matrix.trace_mul_cycle, hF, Matrix.one_mul]

/-- Channels between one-point registers are all equal. -/
theorem eq_of_isChannel_of_subsingleton {ι κ : Type} [Fintype ι] [Subsingleton ι] [Fintype κ]
    [Subsingleton κ] [DecidableEq ι] {Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hΦ : IsChannel Φ) (hΨ : IsChannel Ψ) : Φ = Ψ := by
  apply LinearMap.ext
  intro X
  ext p q
  have h1 := hΦ.trace_eq X
  have h2 := hΨ.trace_eq X
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_subsingleton _ p] at h1 h2
  rw [Subsingleton.elim q p, h1, h2]

theorem isIsometry_ones {m n : Type} [Fintype m] [Nonempty m] [Subsingleton m]
    [Subsingleton n] [DecidableEq n] : IsIsometry (Matrix.of fun (_ : m) (_ : n) => (1 : ℂ)) := by
  ext i j
  have : Fintype.card m = 1 := Fintype.card_eq_one_iff.mpr
    ⟨Classical.arbitrary m, fun _ => Subsingleton.elim _ _⟩
  rw [Subsingleton.elim i j, Matrix.mul_apply, Matrix.one_apply_eq]
  simp [this]

namespace ControlledNLQC

variable {X Y QA QB OA OB : Type} [Fintype QA] [Fintype QB] [Fintype OA] [Fintype OB]
  [DecidableEq QA] [DecidableEq QB] [DecidableEq OA] [DecidableEq OB]

/-- The protocol on one-point registers: nothing to do. -/
def trivialProtocol [Unique QA] [Unique QB] [Unique OA] [Unique OB] :
    ControlledNLQC X Y QA QB OA OB where
  RA := Unit
  RB := Unit
  KA := Unit
  KB := Unit
  MA := Unit
  MB := Unit
  EA := Unit
  EB := Unit
  resource _ := 1
  resource_unit := by simp [IsUnitVector]
  encA _ := Matrix.of fun _ _ => 1
  encB _ := Matrix.of fun _ _ => 1
  decA _ _ := Matrix.of fun _ _ => 1
  decB _ _ := Matrix.of fun _ _ => 1
  encA_isometry _ := isIsometry_ones
  encB_isometry _ := isIsometry_ones
  decA_isometry _ _ := isIsometry_ones
  decB_isometry _ _ := isIsometry_ones

/-- `Q × (Fin k → Q) ≃ (Fin (k + 1) → Q)` as a permutation matrix. -/
def consMat (Q : Type) [DecidableEq Q] (k : ℕ) : Matrix (Q × (Fin k → Q)) (Fin (k + 1) → Q) ℂ :=
  (1 : Matrix (Fin (k + 1) → Q) (Fin (k + 1) → Q) ℂ).submatrix (Fin.consEquiv fun _ => Q) id

theorem isIsometry_consMat (Q : Type) [Fintype Q] [DecidableEq Q] (k : ℕ) :
    IsIsometry (consMat Q k) :=
  isIsometry_one.submatrix_equiv _ (Equiv.refl _)

/-- **The parallel composition of `P 0, …, P (k - 1)`.** -/
def parFamilyFin : (k : ℕ) → (Fin k → ControlledNLQC X Y QA QB OA OB) →
    ControlledNLQC X Y (Fin k → QA) (Fin k → QB) (Fin k → OA) (Fin k → OB)
  | 0, _ => trivialProtocol
  | k + 1, P =>
    ((((P 0).par (parFamilyFin k fun j => P j.succ))).pre (fun _ => consMat QA k)
        (fun _ => consMat QB k) (fun _ => isIsometry_consMat QA k)
        (fun _ => isIsometry_consMat QB k)).post
      (fun _ _ => relabelStine (Fin.consEquiv fun _ => OA))
      (fun _ _ => relabelStine (Fin.consEquiv fun _ => OB))
      (fun _ _ => isIsometry_relabelStine _) (fun _ _ => isIsometry_relabelStine _)

/-- Regrouping `(J → Q × Q') ≃ (J → Q) × (J → Q')`. -/
abbrev splitEquiv (J Q Q' : Type) : (J → Q × Q') ≃ (J → Q) × (J → Q') :=
  Equiv.arrowProdEquivProdArrow J (fun _ => Q) (fun _ => Q')

theorem adConj_consMat_kron (k : ℕ) :
    adConj (consMat QA k ⊗ₖ consMat QB k) =
      reindexMap
        (Equiv.prodCongr (Fin.consEquiv fun _ => QA) (Fin.consEquiv fun _ => QB)).symm := by
  have h : consMat QA k ⊗ₖ consMat QB k =
      (1 : Matrix ((Fin (k + 1) → QA) × (Fin (k + 1) → QB)) _ ℂ).submatrix
        (Equiv.prodCongr (Fin.consEquiv fun _ => QA) (Fin.consEquiv fun _ => QB)) id := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [consMat, kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq,
      Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [h, reindexMap_eq_adConj, Equiv.symm_symm]

theorem kronMap_reindex_right {ι κ α β γ δ : Type} [Fintype ι] [Fintype κ] [Fintype α]
    [Fintype β] [Fintype γ] [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (e : β ≃ δ)
    (e' : γ ≃ α) :
    kronMap Φ ((reindexMap e).comp (Ψ.comp (reindexMap e'))) =
      (reindexMap (Equiv.prodCongr (Equiv.refl κ) e)).comp
        ((kronMap Φ Ψ).comp (reindexMap (Equiv.prodCongr (Equiv.refl ι) e'))) := by
  have h := kronMap_comp (reindexMap (Equiv.refl κ)) (reindexMap e) Φ (Ψ.comp (reindexMap e'))
  have h' := kronMap_comp Φ Ψ (reindexMap (Equiv.refl ι)) (reindexMap e')
  rw [kronMap_reindexMap] at h h'
  exact h.trans (congrArg _ h')

theorem reindex_sandwich_congr {ι κ ι' κ' : Type} {K : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    {e₁ e₁' : κ ≃ κ'} {e₂ e₂' : ι' ≃ ι} (h₁ : ∀ i, e₁ i = e₁' i) (h₂ : ∀ i, e₂ i = e₂' i) :
    (reindexMap e₁).comp (K.comp (reindexMap e₂)) =
      (reindexMap e₁').comp (K.comp (reindexMap e₂')) := by
  rw [reindexMap_congr h₁, reindexMap_congr h₂]

/-- **The channel of a parallel family** (over `Fin k`). -/
theorem channel_parFamilyFin : ∀ (k : ℕ) (P : Fin k → ControlledNLQC X Y QA QB OA OB)
    (x : X) (y : Y), (parFamilyFin k P).channel x y =
      (reindexMap (splitEquiv (Fin k) OA OB)).comp
        ((piKron fun j => (P j).channel x y).comp
          (reindexMap (splitEquiv (Fin k) QA QB).symm))
  | 0, P, x, y => eq_of_isChannel_of_subsingleton (isChannel_channel _ _ _)
      ((isChannel_reindexMap _).comp ((IsChannel.piKron fun j => isChannel_channel _ _ _).comp
        (isChannel_reindexMap _)))
  | k + 1, P, x, y => by
    rw [parFamilyFin, channel_post, channel_pre, channel_par, channel_parFamilyFin k,
      piKron_cons, channelOf_relabelStine, channelOf_relabelStine, kronMap_reindexMap,
      adConj_consMat_kron, kronMap_reindex_right]
    simp only [LinearMap.comp_assoc, reindexMap_comp_reindexMap_assoc,
      reindexMap_comp_reindexMap]
    refine reindex_sandwich_congr ?_ ?_
    · intro p
      ext j <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp
    · intro p
      ext <;> simp [Fin.tail]

theorem adConj_perm_kron {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) :
    adConj ((1 : Matrix ι ι ℂ).submatrix e₁ id ⊗ₖ (1 : Matrix κ κ ℂ).submatrix e₂ id) =
      reindexMap (Equiv.prodCongr e₁ e₂).symm := by
  have h : (1 : Matrix ι ι ℂ).submatrix e₁ id ⊗ₖ (1 : Matrix κ κ ℂ).submatrix e₂ id =
      (1 : Matrix (ι × κ) (ι × κ) ℂ).submatrix (Equiv.prodCongr e₁ e₂) id := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq,
      Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [h, reindexMap_eq_adConj, Equiv.symm_symm]

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Relabelling `J → Q` along `J ≃ Fin (card J)`, as a permutation matrix. -/
noncomputable def finRelabel (Q : Type) [DecidableEq Q] (J : Type) [Fintype J] [DecidableEq J] :
    Matrix (Fin (Fintype.card J) → Q) (J → Q) ℂ :=
  (1 : Matrix (J → Q) (J → Q) ℂ).submatrix
    (Equiv.arrowCongr (Fintype.equivFin J) (Equiv.refl Q)).symm id

theorem isIsometry_finRelabel (Q : Type) [Fintype Q] [DecidableEq Q] :
    IsIsometry (finRelabel Q J) :=
  isIsometry_one.submatrix_equiv _ (Equiv.refl _)

/-- **The parallel composition of the family `(P j)_{j : J}`**, each with its own resource. -/
noncomputable def parFamily (P : J → ControlledNLQC X Y QA QB OA OB) :
    ControlledNLQC X Y (J → QA) (J → QB) (J → OA) (J → OB) :=
  ((parFamilyFin (Fintype.card J) fun i => P ((Fintype.equivFin J).symm i)).pre
      (fun _ => finRelabel QA J) (fun _ => finRelabel QB J)
      (fun _ => isIsometry_finRelabel QA) (fun _ => isIsometry_finRelabel QB)).post
    (fun _ _ => relabelStine (Equiv.arrowCongr (Fintype.equivFin J) (Equiv.refl OA)).symm)
    (fun _ _ => relabelStine (Equiv.arrowCongr (Fintype.equivFin J) (Equiv.refl OB)).symm)
    (fun _ _ => isIsometry_relabelStine _) (fun _ _ => isIsometry_relabelStine _)

/-- **The channel of a parallel family** is the tensor product of the channels. -/
theorem channel_parFamily (P : J → ControlledNLQC X Y QA QB OA OB) (x : X) (y : Y) :
    (parFamily P).channel x y =
      (reindexMap (splitEquiv J OA OB)).comp
        ((piKron fun j => (P j).channel x y).comp (reindexMap (splitEquiv J QA QB).symm)) := by
  rw [parFamily, channel_post, channel_pre, channel_parFamilyFin, channelOf_relabelStine,
    channelOf_relabelStine, kronMap_reindexMap, finRelabel, finRelabel, adConj_perm_kron,
    piKron_reindex (Fintype.equivFin J) (fun j => (P j).channel x y)]
  simp only [LinearMap.comp_assoc, reindexMap_comp_reindexMap_assoc,
    reindexMap_comp_reindexMap]
  refine reindex_sandwich_congr ?_ ?_
  · intro p
    ext j <;> simp
  · intro p
    ext j <;> simp

theorem isChannel_parFamily_target {T : J → Matrix (QA × QB) (QA × QB) ℂ →ₗ[ℂ]
    Matrix (OA × OB) (OA × OB) ℂ} (hT : ∀ j, IsChannel (T j)) :
    IsChannel ((reindexMap (splitEquiv J OA OB)).comp
      ((piKron T).comp (reindexMap (splitEquiv J QA QB).symm))) :=
  (isChannel_reindexMap _).comp ((IsChannel.piKron hT).comp (isChannel_reindexMap _))

end ControlledNLQC

/-- **Errors of a parallel family add**: if each `P j` implements `T j` with error `δ j`, the
family implements `⊗_j T j` with error `Σ_j δ j`. -/
theorem ImplementsControlled.parFamily {X Y QA QB OA OB J : Type} [Fintype QA] [Fintype QB]
    [Fintype OA] [Fintype OB] [DecidableEq QA] [DecidableEq QB] [DecidableEq OA]
    [DecidableEq OB] [Fintype J] [DecidableEq J] {P : J → ControlledNLQC X Y QA QB OA OB}
    {f : X → Y → Bool}
    {T : J → Bool → Matrix (QA × QB) (QA × QB) ℂ →ₗ[ℂ] Matrix (OA × OB) (OA × OB) ℂ}
    {δ : J → ℝ} (hT : ∀ j b, IsChannel (T j b))
    (h : ∀ j, ImplementsControlled (P j) f (T j) (δ j)) :
    ImplementsControlled (ControlledNLQC.parFamily P) f
      (fun b => (reindexMap (ControlledNLQC.splitEquiv J OA OB)).comp
        ((piKron fun j => T j b).comp (reindexMap (ControlledNLQC.splitEquiv J QA QB).symm)))
      (∑ j, δ j) := by
  intro x y
  rw [ControlledNLQC.channel_parFamily]
  exact (diamondError_channel_comp_le (isChannel_reindexMap _) _ _).trans
    ((diamondError_comp_channel_le (isChannel_reindexMap _) _ _).trans
      ((diamondError_piKron_le (fun j => ControlledNLQC.isChannel_channel _ x y)
        (fun j => hT j _)).trans (Finset.sum_le_sum fun j _ => h j x y)))

end NLQC.Core
