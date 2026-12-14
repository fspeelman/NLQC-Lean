module

public import NLQC.Core.Protocols.ParFamily
public import NLQC.Core.Protocols.ControlledDilation
public import NLQC.Core.Models.Resource

@[expose] public section

/-!
# Schmidt rank of composite protocols and restriction of classical inputs

* The resource of a parallel composition has Schmidt rank at most the product
  (`schmidtRank_par_le`, from `NLQC.Core.rank_kronecker_le`); pre- and post-processing keep
  the resource; resource-free local protocols have Schmidt rank one; a parallel family of `|J|`
  protocols of Schmidt rank `≤ R` has Schmidt rank `≤ R^|J|` (`schmidtRank_parFamily_le`).
* `ControlledNLQC.comap`: restricting (or relabelling) the classical inputs along
  `gx : X' → X`, `gy : Y' → Y`; `channel_comap`. A construction applied to a single-input
  restriction computes the channel of the construction on that input, so bounds stated with a
  uniform error give input-by-input bounds.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

namespace ControlledNLQC

variable {X Y QA QB OA OB : Type} [Fintype QA] [Fintype QB] [Fintype OA] [Fintype OB]
  [DecidableEq QA] [DecidableEq QB] [DecidableEq OA] [DecidableEq OB]

theorem schmidtRank_par_le {QA' QB' OA' OB' : Type} [Fintype QA'] [Fintype QB'] [Fintype OA']
    [Fintype OB'] [DecidableEq QA'] [DecidableEq QB'] [DecidableEq OA'] [DecidableEq OB']
    (P : ControlledNLQC X Y QA QB OA OB) (P' : ControlledNLQC X Y QA' QB' OA' OB') :
    schmidtRank (P.par P').resource ≤ schmidtRank P.resource * schmidtRank P'.resource := by
  have h : resourceMatrix (P.par P').resource =
      resourceMatrix P.resource ⊗ₖ resourceMatrix P'.resource := by
    ext ⟨a, a'⟩ ⟨b, b'⟩
    rfl
  rw [schmidtRank, h]
  exact rank_kronecker_le _ _

theorem schmidtRank_trivial_le {R S : Type} [Fintype R] [Fintype S] [Unique S]
    (η : R × S → ℂ) : schmidtRank η ≤ 1 :=
  (schmidtRank_le_card_right η).trans (by simp)

theorem schmidtRank_aliceLocal_le {E : Type} [Fintype E] [DecidableEq E]
    (V : X → Matrix (OA × (OB × E)) QA ℂ) (hV : ∀ x, IsIsometry (V x)) :
    schmidtRank (aliceLocal (Y := Y) V hV).resource ≤ 1 :=
  show schmidtRank (fun _ : Unit × Unit => (1 : ℂ)) ≤ 1 from schmidtRank_trivial_le _

theorem schmidtRank_trivialProtocol_le [Unique QA] [Unique QB] [Unique OA] [Unique OB] :
    schmidtRank (trivialProtocol (X := X) (Y := Y) (QA := QA) (QB := QB) (OA := OA)
      (OB := OB)).resource ≤ 1 :=
  show schmidtRank (fun _ : Unit × Unit => (1 : ℂ)) ≤ 1 from schmidtRank_trivial_le _

theorem schmidtRank_parFamilyFin_le {R : ℕ} :
    ∀ (k : ℕ) (P : Fin k → ControlledNLQC X Y QA QB OA OB),
      (∀ j, schmidtRank (P j).resource ≤ R) →
        schmidtRank (parFamilyFin k P).resource ≤ R ^ k
  | 0, _, _ => by
    rw [pow_zero]
    exact schmidtRank_trivialProtocol_le
  | k + 1, P, hP => by
    have ih := schmidtRank_parFamilyFin_le k (fun j => P j.succ) fun j => hP j.succ
    have h := schmidtRank_par_le (P 0) (parFamilyFin k fun j => P j.succ)
    exact h.trans ((Nat.mul_le_mul (hP 0) ih).trans (by rw [pow_succ, mul_comm]))

theorem schmidtRank_parFamily_le {J : Type} [Fintype J] [DecidableEq J] {R : ℕ}
    (P : J → ControlledNLQC X Y QA QB OA OB) (hP : ∀ j, schmidtRank (P j).resource ≤ R) :
    schmidtRank (parFamily P).resource ≤ R ^ Fintype.card J :=
  schmidtRank_parFamilyFin_le (Fintype.card J) _ fun _ => hP _

/-! ### Restricting the classical inputs -/

/-- **Restricting the classical inputs** along `gx : X' → X` and `gy : Y' → Y`. -/
def comap {X' Y' : Type} (P : ControlledNLQC X Y QA QB OA OB) (gx : X' → X) (gy : Y' → Y) :
    ControlledNLQC X' Y' QA QB OA OB where
  RA := P.RA
  RB := P.RB
  KA := P.KA
  KB := P.KB
  MA := P.MA
  MB := P.MB
  EA := P.EA
  EB := P.EB
  resource := P.resource
  resource_unit := P.resource_unit
  encA x := P.encA (gx x)
  encB y := P.encB (gy y)
  decA x y := P.decA (gx x) (gy y)
  decB x y := P.decB (gx x) (gy y)
  encA_isometry x := P.encA_isometry (gx x)
  encB_isometry y := P.encB_isometry (gy y)
  decA_isometry x y := P.decA_isometry (gx x) (gy y)
  decB_isometry x y := P.decB_isometry (gx x) (gy y)

theorem channel_comap {X' Y' : Type} (P : ControlledNLQC X Y QA QB OA OB) (gx : X' → X)
    (gy : Y' → Y) (x : X') (y : Y') : (P.comap gx gy).channel x y = P.channel (gx x) (gy y) :=
  rfl

theorem comap_resource {X' Y' : Type} (P : ControlledNLQC X Y QA QB OA OB) (gx : X' → X)
    (gy : Y' → Y) : (P.comap gx gy).resource = P.resource :=
  rfl

end ControlledNLQC

end NLQC.Core
