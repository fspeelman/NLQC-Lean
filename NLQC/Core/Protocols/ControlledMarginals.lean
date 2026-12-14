module

public import NLQC.Core.Protocols.ControlledTasks
public import NLQC.Core.Protocols.ParFamily

@[expose] public section

/-!
# Marginals of classically controlled protocols

For a `ControlledNLQC` whose second party has no quantum input (`QB = Unit`), the state after
the exchange is the image of the isometry `firstStine` (Alice holds `(K_A, M_B)`, Bob
`(K_B, M_A)`), and each party's output marginal is its final isometry applied to its half
(`ptraceB_comp_channel`, `ptraceA_comp_channel`). These are the adapters between one-round
protocols and conditional disclosure of secrets (`NLQC.Core.CDQS`).

* `ptraceB_comp_kronMap`, `ptraceA_comp_kronMap`: `Tr_B ∘ (Φ ⊗ Ψ) = Φ ∘ Tr_B` for a channel `Ψ`.
* `ptraceA_comp_adConj`: `Tr_A ∘ Ad_F = channelOf (F` with its row factors swapped`)`.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

section Marginals

variable {ι α κ β : Type} [Fintype ι] [Fintype α] [Fintype κ] [Fintype β] [DecidableEq ι]
  [DecidableEq α] [DecidableEq κ] [DecidableEq β]

omit [Fintype κ] [DecidableEq κ] [DecidableEq β] in
/-- `Tr_B ∘ (Φ ⊗ Ψ) = Φ ∘ Tr_B` for a channel `Ψ`. -/
theorem ptraceB_comp_kronMap (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    {Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΨ : IsChannel Ψ) :
    (ptraceB κ β).comp (kronMap Φ Ψ) = Φ.comp (ptraceB ι α) := by
  apply linearMap_ext_kronecker
  intro A B
  simp only [LinearMap.comp_apply, kronMap_kronecker, ptraceB_kronecker, hΨ.trace_eq, map_smul]

omit [Fintype β] [DecidableEq κ] [DecidableEq β] in
/-- `Tr_A ∘ (Φ ⊗ Ψ) = Ψ ∘ Tr_A` for a channel `Φ`. -/
theorem ptraceA_comp_kronMap {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hΦ : IsChannel Φ) (Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    (ptraceA κ β).comp (kronMap Φ Ψ) = Ψ.comp (ptraceA ι α) := by
  apply linearMap_ext_kronecker
  intro A B
  simp only [LinearMap.comp_apply, kronMap_kronecker, ptraceA_kronecker, hΦ.trace_eq, map_smul]

omit [DecidableEq ι] [DecidableEq α] [DecidableEq κ] [DecidableEq β] in
/-- `Tr_A ∘ Ad_F` is the channel of `F` with the traced factor moved to the environment. -/
theorem ptraceA_comp_adConj {ε : Type} [Fintype ε] (F : Matrix (κ × ε) ι ℂ) :
    (ptraceA κ ε).comp (adConj F) = channelOf (F.submatrix (Equiv.prodComm ε κ) id) := by
  ext X b b'
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

end Marginals

namespace ControlledNLQC

variable {X Y QA OA OB : Type} [Fintype QA] [Fintype OA] [Fintype OB] [DecidableEq QA]
  [DecidableEq OA] [DecidableEq OB]

/-- **The state after the exchange**: the isometry from Alice's input to Alice's holding
`(K_A, M_B)` and Bob's holding `(K_B, M_A)`. -/
def firstStine (P : ControlledNLQC X Y QA Unit OA OB) (x : X) (y : Y) :
    Matrix ((P.KA × P.MB) × (P.KB × P.MA)) (QA × Unit) ℂ :=
  ((P.encA x ⊗ₖ P.encB y) * insertResource QA Unit P.resource).submatrix
    (exchangeEquiv P.KA P.MA P.KB P.MB) id

theorem firstStine_apply (P : ControlledNLQC X Y QA Unit OA OB) (x : X) (y : Y) (ka : P.KA)
    (mb : P.MB) (kb : P.KB) (ma : P.MA) (q : QA) (u : Unit) :
    P.firstStine x y ((ka, mb), (kb, ma)) (q, u) =
      ∑ ra, ∑ rb, P.encA x (ka, ma) (q, ra) * P.encB y (kb, mb) ((), rb) *
        P.resource (ra, rb) := by
  simp only [firstStine, Matrix.submatrix_apply, exchangeEquiv_apply, id, Matrix.mul_apply,
    kroneckerMap_apply, insertResource_apply, Fintype.sum_prod_type]
  simp only [↓reduceIte, mul_one, ite_mul, one_mul, zero_mul, Fintype.sum_unique]
  rw [Finset.sum_eq_single q (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem isIsometry_firstStine (P : ControlledNLQC X Y QA Unit OA OB) (x : X) (y : Y) :
    IsIsometry (P.firstStine x y) :=
  (((P.encA_isometry x).kronecker (P.encB_isometry y)).mul
    (isIsometry_insertResource P.resource P.resource_unit)).submatrix_equiv _ (Equiv.refl _)

/-- **The channel through the state after the exchange.** -/
theorem channel_eq_firstStine (P : ControlledNLQC X Y QA Unit OA OB) (x : X) (y : Y) :
    P.channel x y = (kronMap (channelOf (P.decA x y)) (channelOf (P.decB x y))).comp
      (adConj (P.firstStine x y)) := by
  rw [channel_eq_comp, firstStine, adConj_submatrix_left, adConj_comp_adConj]

/-- **Alice's output marginal**: her final isometry applied to her half `(K_A, M_B)`. -/
theorem ptraceB_comp_channel (P : ControlledNLQC X Y QA Unit OA OB) (x : X) (y : Y) :
    (ptraceB OA OB).comp (P.channel x y) =
      (channelOf (P.decA x y)).comp (channelOf (P.firstStine x y)) := by
  rw [channel_eq_firstStine, ← LinearMap.comp_assoc,
    ptraceB_comp_kronMap _ (isChannel_channelOf (P.decB_isometry x y)), LinearMap.comp_assoc,
    ← channelOf_eq_comp]

/-- **Bob's output marginal**: his final isometry applied to his half `(K_B, M_A)`. -/
theorem ptraceA_comp_channel (P : ControlledNLQC X Y QA Unit OA OB) (x : X) (y : Y) :
    (ptraceA OA OB).comp (P.channel x y) =
      (channelOf (P.decB x y)).comp
        (channelOf ((P.firstStine x y).submatrix (Equiv.prodComm _ _) id)) := by
  rw [channel_eq_firstStine, ← LinearMap.comp_assoc,
    ptraceA_comp_kronMap (isChannel_channelOf (P.decA_isometry x y)), LinearMap.comp_assoc,
    ptraceA_comp_adConj]

end ControlledNLQC

end NLQC.Core
