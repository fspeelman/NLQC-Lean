module

public import NLQC.Papers.BluhmBeyondClifford.RouteCorollary
public import NLQC.Core.CDQS.RouteRank
public import NLQC.Core.CDQS.ProtocolResourceRank

@[expose] public section

/-!
# Sign-rank lower bounds for `f`-measure`(I, H)` (`f`-BB84)
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Papers.BluhmBeyondClifford ControlledNLQC

variable {X Y : Type}

/-- The construction of `cor:routereducedtomeasureH` commutes with restricting the inputs. -/
theorem routeOfFBB84_comap (f : X → Y → Bool) (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (x : X) (y : Y) :
    (routeOfFBB84 (fun (_ : Unit) (_ : Unit) => f x y)
      (P.comap (fun _ => x) fun _ => y)).channel () () = (routeOfFBB84 f P).channel x y :=
  rfl

/-- **Input-by-input error transfer**: on each input the routing error of `routeOfFBB84 f P` is
at most six times the `f`-measure`(I, H)` error of `P` on that input. -/
theorem routeOfFBB84_error_le (f : X → Y → Bool)
    (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (x : X) (y : Y) :
    diamondError ((if f x y then ptraceA (Fin 2) (Fin 2) else ptraceB (Fin 2) (Fin 2)).comp
        ((routeOfFBB84 f P).channel x y)) (ptraceB (Fin 2) Unit) ≤
      6 * diamondError (P.channel x y) (measureIH Unit (f x y)) := by
  have h := fBB84_to_route (fun (_ : Unit) (_ : Unit) => f x y)
    (P := P.comap (fun _ => x) fun _ => y)
    (δ := diamondError (P.channel x y) (measureIH Unit (f x y))) fun _ _ => le_rfl
  have h' := h () ()
  rwa [routeOfFBB84_comap] at h'

/-- **One-sided error preservation**: an `f`-measure`(I, H)` protocol with diamond error `δ₀` on
the `0`-inputs and `δ₁` on the `1`-inputs gives an `f`-routing protocol with errors `6δ₀`,
`6δ₁`. -/
theorem isRouteErr_routeOfFBB84 {f : X → Y → Bool}
    {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {δ₀ δ₁ : ℝ}
    (h : ∀ x y, diamondError (P.channel x y) (measureIH Unit (f x y)) ≤
      if f x y then δ₁ else δ₀) :
    IsRouteErr (routeOfFBB84 f P) f (6 * δ₀) (6 * δ₁) := by
  intro x y
  refine (routeOfFBB84_error_le f P x y).trans ?_
  have := h x y
  cases hf : f x y <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> linarith

/-- **Resource of the reduction**: Schmidt rank at most `d_E⁶` (six copies of `P`'s resource,
the rest resource-free). -/
theorem schmidtRank_routeOfFBB84_le (f : X → Y → Bool)
    (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) :
    schmidtRank (routeOfFBB84 f P).resource ≤ schmidtRank P.resource ^ 6 := by
  have hloc : ∀ {I : Type} [Fintype I] [DecidableEq I] {Q : Type} [Fintype Q] [DecidableEq Q]
      (v : I → Q → ℂ) (hv : ∀ q q', ∑ i, v i q * star (v i q') = if q = q' then 1 else 0),
      schmidtRank (measureLocal (X := X) (Y := Y) v hv).resource ≤ 1 :=
    fun v hv => schmidtRank_aliceLocal_le _ _
  have h1 : schmidtRank (bellUnitBob (fBellOfMeasure f P)).resource ≤ schmidtRank P.resource :=
    (schmidtRank_par_le P _).trans (by
      have := hloc compVec compVec_complete
      nlinarith [Nat.zero_le (schmidtRank P.resource)])
  have h2 := schmidtRank_parFamily_le (J := Kb Unit Unit)
    (fun _ => bellUnitBob (fBellOfMeasure f P)) fun _ => h1
  have hcard : Fintype.card (Kb Unit Unit) = 6 := by simp
  rw [hcard] at h2
  have h3 : schmidtRank (cliffMeasure isClifford_bellSwitch0 isClifford_bellSwitch1
      (bellFamily (ι := Kb Unit Unit) (bellUnitBob (fBellOfMeasure f P))) f).resource ≤
      schmidtRank P.resource ^ 6 :=
    (schmidtRank_par_le _ _).trans (by
      have := hloc (compR (ι := Kb Unit Unit)) compR_complete
      have h2' : schmidtRank (bellFamily (ι := Kb Unit Unit)
          (bellUnitBob (fBellOfMeasure f P))).resource ≤ schmidtRank P.resource ^ 6 := h2
      nlinarith [Nat.zero_le (schmidtRank P.resource ^ 6)])
  refine (schmidtRank_par_le _ _).trans ?_
  have : schmidtRank (sendProto (X := X) (Y := Y) (ιA := Unit) (ιB := Unit)).resource ≤ 1 :=
    schmidtRank_aliceLocal_le _ _
  nlinarith [Nat.zero_le (schmidtRank P.resource ^ 6)]

/-- **`cor:fbb84`, perfect on the `0`-inputs** (our diamond-error convention): an
`f`-measure`(I, H)` protocol exact on the `0`-inputs and with diamond error `δ < 1/12` on the
`1`-inputs has `signrank(S_f) ≤ d_E²⁴ + 1`. -/
theorem fBB84_signRank_le [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {δ : ℝ}
    (h : ∀ x y, diamondError (P.channel x y) (measureIH Unit (f x y)) ≤ if f x y then δ else 0)
    (hδ : δ < 1 / 12) :
    NLQC.Math.signRank f ≤ schmidtRank P.resource ^ 24 + 1 := by
  have hR := signRank_le_of_isRouteErr (P := routeOfFBB84 f P)
    (by simpa using isRouteErr_routeOfFBB84 (δ₀ := 0) (δ₁ := δ) h)
    (by rw [Fintype.card_fin]; norm_num; linarith)
  refine hR.trans (Nat.add_le_add_right ?_ 1)
  calc schmidtRank (routeOfFBB84 f P).resource ^ 4 ≤ (schmidtRank P.resource ^ 6) ^ 4 :=
        Nat.pow_le_pow_left (schmidtRank_routeOfFBB84_le f P) 4
    _ = schmidtRank P.resource ^ 24 := by rw [← pow_mul]

/-- **`cor:fbb84`, perfect on the `1`-inputs.** -/
theorem fBB84_signRank_le' [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {δ : ℝ}
    (h : ∀ x y, diamondError (P.channel x y) (measureIH Unit (f x y)) ≤ if f x y then 0 else δ)
    (hδ : δ < 1 / 12) :
    NLQC.Math.signRank f ≤ schmidtRank P.resource ^ 24 + 1 := by
  have hR := signRank_le_of_isRouteErr' (P := routeOfFBB84 f P)
    (by simpa using isRouteErr_routeOfFBB84 (δ₀ := δ) (δ₁ := 0) h)
    (by rw [Fintype.card_fin]; norm_num; linarith)
  refine hR.trans (Nat.add_le_add_right ?_ 1)
  calc schmidtRank (routeOfFBB84 f P).resource ^ 4 ≤ (schmidtRank P.resource ^ 6) ^ 4 :=
        Nat.pow_le_pow_left (schmidtRank_routeOfFBB84_le f P) 4
    _ = schmidtRank P.resource ^ 24 := by rw [← pow_mul]

/-- **`cor:fbb84`, cost form**: `log₂ d_E ≥ (1/24) log₂ max(1, signrank(S_f) - 1)` for
`f`-measure`(I, H)` protocols exact on the `0`-inputs with error `δ < 1/12` on the
`1`-inputs. -/
theorem fBB84_logb_signRank_le [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {δ : ℝ}
    (h : ∀ x y, diamondError (P.channel x y) (measureIH Unit (f x y)) ≤ if f x y then δ else 0)
    (hδ : δ < 1 / 12) :
    Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) / 24 ≤
      Real.logb 2 (schmidtRank P.resource) := by
  have hs := fBB84_signRank_le h hδ
  have hd : (1 : ℝ) ≤ schmidtRank P.resource := by exact_mod_cast P.one_le_schmidtRank_resource
  have h' : (NLQC.Math.signRank f : ℝ) ≤ (schmidtRank P.resource : ℝ) ^ 24 + 1 := by
    exact_mod_cast hs
  have hmax : max 1 ((NLQC.Math.signRank f : ℝ) - 1) ≤ (schmidtRank P.resource : ℝ) ^ 24 :=
    max_le (one_le_pow₀ hd) (by linarith)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  rw [Real.logb_pow] at hlog
  push_cast at hlog
  linarith

end NLQC.Core
