module

public import NLQC.Core.CDQS.CDQS
public import NLQC.Core.Protocols.UniformDilation
public import NLQC.Core.CDQS.RouteRank

@[expose] public section

/-!
# CDQS ⇒ `f`-routing, with one error per input class
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

namespace CDQS

variable {X Y Q : Type} [Fintype Q] [DecidableEq Q]

/-- Reset a register `K` to `|q₀⟩ ∈ Q`, moving its content to the environment. -/
def resetStine (q₀ : Q) (K : Type) [DecidableEq K] : Matrix (Q × K) K ℂ :=
  Matrix.of fun r k => if r.1 = q₀ ∧ r.2 = k then 1 else 0

theorem isIsometry_resetStine (q₀ : Q) (K : Type) [Fintype K] [DecidableEq K] :
    IsIsometry (resetStine q₀ K) := by
  unfold IsIsometry
  ext k k'
  simp only [resetStine, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_one, star_zero, ite_and]
  by_cases h : k = k' <;> simp [h, Ne.symm]

/-- **The routing protocol of a CDQS protocol** (`D`: CDQS decoders, `T`: decoders of the
complementary channel). -/
@[reducible] noncomputable def routeProtocol (C : CDQS X Y Q) (f : X → Y → Bool) {N : ℕ}
    (D : X → Y → Matrix (Q × Fin N) (C.MA × C.MB) ℂ)
    (T : X → Y → Matrix (Q × ((C.MA × C.MB) ⊕ (C.EA × C.EB))) (C.EA × C.EB) ℂ)
    (hD : ∀ x y, IsIsometry (D x y)) (hT : ∀ x y, IsIsometry (T x y)) (q₀ : Q) :
    ControlledNLQC X Y Q Unit Q Q :=
  C.toNLQC
    (fun x y => if f x y then padInr (resetStine q₀ (C.EA × C.EB)) else padInl (T x y))
    (fun x y => if f x y then padInl ((D x y).submatrix id (Equiv.prodComm C.MB C.MA))
      else padInr (resetStine q₀ (C.MB × C.MA)))
    (fun x y => by
      split_ifs
      · exact isIsometry_padEmb (isIsometry_resetStine q₀ _) _
      · exact isIsometry_padEmb (hT x y) _)
    (fun x y => by
      split_ifs
      · exact isIsometry_padEmb ((hD x y).submatrix_equiv (Equiv.refl _) _) _
      · exact isIsometry_padEmb (isIsometry_resetStine q₀ _) _)

theorem routeProtocol_resource (C : CDQS X Y Q) (f : X → Y → Bool) {N : ℕ}
    (D : X → Y → Matrix (Q × Fin N) (C.MA × C.MB) ℂ)
    (T : X → Y → Matrix (Q × ((C.MA × C.MB) ⊕ (C.EA × C.EB))) (C.EA × C.EB) ℂ)
    (hD : ∀ x y, IsIsometry (D x y)) (hT : ∀ x y, IsIsometry (T x y)) (q₀ : Q) :
    (routeProtocol C f D T hD hT q₀).resource = C.resource := rfl

theorem isChannel_ptraceB_unitReg : IsChannel (ptraceB Q Unit) := by
  rw [ptraceB_eq_channelOf]
  exact isChannel_channelOf isIsometry_one

/-- **Routing from decoders**: CDQS decoders with error `ε` and complementary decoders with
error `η` give `f`-routing with error `η` on the `0`-inputs and `ε` on the `1`-inputs. -/
theorem routeProtocol_isRouteErr (C : CDQS X Y Q) (f : X → Y → Bool) {N : ℕ}
    (D : X → Y → Matrix (Q × Fin N) (C.MA × C.MB) ℂ)
    (T : X → Y → Matrix (Q × ((C.MA × C.MB) ⊕ (C.EA × C.EB))) (C.EA × C.EB) ℂ)
    (hD : ∀ x y, IsIsometry (D x y)) (hT : ∀ x y, IsIsometry (T x y)) (q₀ : Q) {ε η : ℝ}
    (hDe : ∀ x y, f x y = true →
      diamondError ((channelOf (D x y)).comp (C.channel x y)) LinearMap.id ≤ ε)
    (hTe : ∀ x y, f x y = false →
      diamondError ((channelOf (T x y)).comp (C.compChannel x y)) LinearMap.id ≤ η) :
    ControlledNLQC.IsRouteErr (routeProtocol C f D T hD hT q₀) f η ε := by
  intro x y
  cases hf : f x y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [CDQS.toNLQC_ptraceB_comp_channel]
    simp only [hf, Bool.false_eq_true, ↓reduceIte, padInl, channelOf_padEmb]
    have h := diamondError_comp_channel_le (isChannel_ptraceB_unitReg (Q := Q))
      ((channelOf (T x y)).comp (C.compChannel x y)) LinearMap.id
    rw [LinearMap.id_comp] at h
    exact h.trans (hTe x y hf)
  · simp only [↓reduceIte]
    rw [CDQS.toNLQC_ptraceA_comp_channel]
    simp only [hf, ↓reduceIte, padInl, channelOf_padEmb]
    have hDr : (channelOf ((D x y).submatrix id (Equiv.prodComm C.MB C.MA))).comp
        (reindexMap (Equiv.prodComm C.MA C.MB)) = channelOf (D x y) := by
      rw [channelOf_submatrix_right, LinearMap.comp_assoc, reindexMap_comp_reindexMap]
      have : (Equiv.prodComm C.MA C.MB).trans (Equiv.prodComm C.MB C.MA) = Equiv.refl _ := by
        ext p <;> rfl
      rw [this, reindexMap_refl, LinearMap.comp_id]
    rw [hDr]
    have h := diamondError_comp_channel_le (isChannel_ptraceB_unitReg (Q := Q))
      ((channelOf (D x y)).comp (C.channel x y)) LinearMap.id
    rw [LinearMap.id_comp] at h
    exact h.trans (hDe x y hf)

/-- **CDQS ⇒ `f`-route** (after Allerstorfer et al.). An `ε`-correct, `δ`-secure CDQS protocol
for `f` hiding `Q` gives an `f`-routing protocol for `Q` with error `d √(2δ)` (`d = |Q|`) on
the `0`-inputs and `ε` on the `1`-inputs, using the same resource. All errors are half-norm. -/
theorem exists_isRouteErr [Fintype X] [Fintype Y] [Nonempty Q] {C : CDQS X Y Q}
    {f : X → Y → Bool} {ε δ : ℝ} (hc : C.Correct f ε) (hs : C.Secure f δ) :
    ∃ P : ControlledNLQC X Y Q Unit Q Q, ∃ eA : P.RA ≃ C.RA, ∃ eB : P.RB ≃ C.RB,
      (∀ r, P.resource r = C.resource (eA r.1, eB r.2)) ∧
      ControlledNLQC.IsRouteErr P f (Fintype.card Q * √(2 * δ)) ε := by
  classical
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  -- the decoders of the CDQS channel, with a common environment
  have hDc : ∀ p : X × Y, ∃ Φ : Matrix (C.MA × C.MB) (C.MA × C.MB) ℂ →ₗ[ℂ] Matrix Q Q ℂ,
      IsChannel Φ ∧ (f p.1 p.2 = true →
        diamondError (Φ.comp (C.channel p.1 p.2)) LinearMap.id ≤ ε) := by
    intro p
    by_cases hf : f p.1 p.2 = true
    · obtain ⟨Φ, hΦ, he⟩ := hc p.1 p.2 hf
      exact ⟨Φ, hΦ, fun _ => he⟩
    · exact ⟨channelOf (resetStine q₀ (C.MA × C.MB)),
        isChannel_channelOf (isIsometry_resetStine q₀ _), fun h => absurd h hf⟩
  choose Φ hΦ hΦe using hDc
  obtain ⟨N, F, hF, hFΦ⟩ := exists_uniform_stinespring Φ hΦ
  -- the decoders of the complementary channel
  have hTc : ∀ p : X × Y, ∃ T : Matrix (Q × ((C.MA × C.MB) ⊕ (C.EA × C.EB))) (C.EA × C.EB) ℂ,
      IsIsometry T ∧ (f p.1 p.2 = false → diamondError ((channelOf T).comp
        (C.compChannel p.1 p.2)) LinearMap.id ≤ Fintype.card Q * √(2 * δ)) := by
    intro p
    by_cases hf : f p.1 p.2 = false
    · obtain ⟨σ, hσ, hσ1, he⟩ := hs p.1 p.2 hf
      obtain ⟨T, hT, hTe⟩ := exists_complementary_decoder (C.isIsometry_stine p.1 p.2) hσ hσ1 he
      exact ⟨T, hT, fun _ => hTe⟩
    · refine ⟨padInr (resetStine q₀ (C.EA × C.EB)), isIsometry_padEmb
        (isIsometry_resetStine q₀ _) _, fun h => absurd h hf⟩
  choose T hT hTe using hTc
  refine ⟨routeProtocol C f (fun x y => F (x, y)) (fun x y => T (x, y)) (fun x y => hF (x, y))
    (fun x y => hT (x, y)) q₀, Equiv.refl _, Equiv.refl _, fun r => rfl, ?_⟩
  refine routeProtocol_isRouteErr C f _ _ _ _ q₀ (fun x y hf => ?_) (fun x y hf => hTe (x, y) hf)
  rw [← hFΦ (x, y)]
  exact hΦe (x, y) hf

end CDQS

end NLQC.Core
