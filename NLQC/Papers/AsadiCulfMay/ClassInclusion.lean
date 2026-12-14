module

public import NLQC.Papers.AsadiCulfMay.QNPBounds
public import NLQC.Core.CDQS.CDSZeroCover

@[expose] public section

/-!
# Asadi–Culf–May: `pCDS ⊆ QNP ∩ coNP` and `pFR ⊆ QNP ∩ coQNP` as class inclusions
-/

namespace NLQC.Papers.AsadiCulfMay

open NLQC NLQC.Core NLQC.Core.ControlledNLQC NLQC.Math

section Sharp

variable {X Y : Type} [Fintype Y]

/-- **`FR₀(f) ≥ ¼(QNP(f) - 2)`** (printed with `- 1`). -/
theorem FRzero_ge_qnp_sub_two {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} (hP : IsRouteRootFidelity P f 0 (1 / 20)) :
    ((qnp f : ℝ) - 2) / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  have := nondetRank_bound hP
  have := qnp_sub_two_le_logb_nondetRank f
  linarith

/-- **`FBB84₀(f) ≥ ¼(QNP(f) - 3)`** (printed with `- 2`), `ε < 1/2`. -/
theorem fBB84_ge_qnp_sub_three {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {ε : ℝ} (hP : IsBB84Correct P f 0 ε) (hε : ε < 1 / 2) :
    ((qnp f : ℝ) - 3) / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  have := fBB84_nondetRank_bound hP hε
  have := qnp_sub_two_le_logb_nondetRank f
  linarith

/-- **`ppCDS(f) ≥ ⅛(QNP(f) - 2)`**. -/
theorem ppCDS_ge_qnp_sub_two [Fintype X] {C : CDS X Y (Fin 2)} {f : X → Y → Bool} {η : ℝ}
    (hc : C.Correct f η) (hp : C.Private f 0) (hη : η < 1 / 4) :
    ((qnp f : ℝ) - 2) / 8 ≤ Real.logb 2 (Fintype.card C.R) := by
  have := ppCDS_nondetRank hc hp hη
  have := qnp_sub_two_le_logb_nondetRank f
  linarith

/-- **`pcCDS(f) ≥ ⅛(QNP(¬f) - 2)`**. -/
theorem pcCDS_ge_coqnp_sub_two [Fintype X] {C : CDS X Y (Fin 2)} {f : X → Y → Bool} {η : ℝ}
    (hc : C.Correct f 0) (hp : C.Private f η) (hη : η < 1 / 32) :
    ((qnp (fun x y => !f x y) : ℝ) - 2) / 8 ≤ Real.logb 2 (Fintype.card C.R) := by
  have := pcCDS_nondetRank hc hp hη
  have := qnp_sub_two_le_logb_nondetRank (fun x y => !f x y)
  linarith

end Sharp

/-! ### `pCDS` -/

/-- **`pCDS ⊆ QNP^cc`**. -/
theorem pCDS_inQNPcc {F : BitFamily} (h : InPCDS F) : InQNPcc F := by
  obtain ⟨C, hC, hpoly⟩ := h
  refine hpoly.of_le_affine (a := 8) (b := 2) (by norm_num) fun n => ?_
  have := ppCDS_ge_qnp_sub_two (hC n).1 (hC n).2 (by norm_num)
  linarith

/-- **`pCDS ⊆ coQNP^cc`**. -/
theorem pCDS_inCoQNPcc {F : BitFamily} (h : InPCDS F) : InCoQNPcc F := by
  obtain ⟨C, hC, hpoly⟩ := h
  refine hpoly.of_le_affine (a := 8) (b := 2) (by norm_num) fun n => ?_
  have := pcCDS_ge_coqnp_sub_two (hC n).1 (hC n).2 (by norm_num)
  linarith

/-- **Asadi–Culf–May, Section 4: `pCDS ⊆ QNP^cc ∩ coNP^cc`** (and `⊆ coQNP^cc`). -/
theorem pCDS_subset {F : BitFamily} (h : InPCDS F) :
    InQNPcc F ∧ InCoNPcc F ∧ InCoQNPcc F :=
  ⟨pCDS_inQNPcc h, NLQC.Core.InPCDS.inCoNPcc h, pCDS_inCoQNPcc h⟩

/-! ### `pFR` -/

/-- **`pFR`**: families with perfect qubit `f`-routing protocols (root fidelity `1` on every
input) whose pure resource has polylogarithmic `log₂` Schmidt rank. -/
def InPFR (F : BitFamily) : Prop :=
  ∃ P : (n : ℕ) → ControlledNLQC (Fin n → Bool) (Fin n → Bool) (Fin 2) Unit (Fin 2) (Fin 2),
    (∀ n, IsRouteRootFidelity (P n) (F n) 0 0) ∧
      IsPolylogBounded fun n => Real.logb 2 (schmidtRank (P n).resource)

theorem isRouteRootFidelity_mono {X Y : Type} {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {ε₀ ε₁ ε₀' ε₁' : ℝ} (h : IsRouteRootFidelity P f ε₀ ε₁) (h₀ : ε₀ ≤ ε₀')
    (h₁ : ε₁ ≤ ε₁') : IsRouteRootFidelity P f ε₀' ε₁' := fun x y => by
  refine le_trans ?_ (h x y)
  cases f x y <;> simp <;> linarith

/-- **Asadi–Culf–May, Section 3.1: `pFR ⊆ QNP^cc ∩ coQNP^cc`**. -/
theorem pFR_subset {F : BitFamily} (h : InPFR F) : InQNPcc F ∧ InCoQNPcc F := by
  obtain ⟨P, hP, hpoly⟩ := h
  refine ⟨hpoly.of_le_affine (a := 4) (b := 2) (by norm_num) fun n => ?_,
    hpoly.of_le_affine (a := 4) (b := 2) (by norm_num) fun n => ?_⟩
  · have := FRzero_ge_qnp_sub_two (isRouteRootFidelity_mono (hP n) le_rfl (by norm_num))
    linarith
  · have h1 : IsRouteRootFidelity (P n) (F n) (1 / 20) 0 :=
      isRouteRootFidelity_mono (hP n) (by norm_num) le_rfl
    have hS : IsRouteRootFidelity (P n).swapRoles (fun x y => !F n x y) 0 (1 / 20) := by
      rw [isRouteRootFidelity_iff] at h1 ⊢
      exact h1.swapRoles
    have := FRzero_ge_qnp_sub_two hS
    change _ ≤ Real.logb 2 (schmidtRank (P n).resource) at this
    linarith

end NLQC.Papers.AsadiCulfMay
