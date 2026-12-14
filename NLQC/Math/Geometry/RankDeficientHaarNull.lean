/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NLQC.Math.Geometry.VectorSard
public import NLQC.Math.Geometry.CriticalNormalImages

@[expose] public section

/-!
# Haar-null unitary sets from smooth rank-deficient covers
-/

namespace NLQC

open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius _root_.ContDiff

variable {n : Type*} [Fintype n] [DecidableEq n]
  {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The right normal thickening of a smooth map over an arbitrary set of points
at which the full derivative has rank at most `r`, with
`r + (card n)² < 2 (card n)²`, has volume-null image. -/
theorem volume_image_normalThickening_eq_zero (L : V ≃ₗ[ℝ] Matrix n n ℂ) {f : E → V}
    (hf : ContDiff ℝ ∞ f) {T : Set E} {r : ℕ}
    (hrank : ∀ x ∈ T, Module.finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) ≤ r)
    (hr : r + Fintype.card n ^ 2 < 2 * Fintype.card n ^ 2) :
    volume (normalThickening L f '' (T ×ˢ Set.univ)) = 0 :=
  criticalImage_volume_eq_zero (contDiff_normalThickening L hf)
    (not_surjective_fderiv_normalThickening_on L
      (fun _ _ => (hf.differentiable (by simp)).differentiableAt) hrank hr)

/-- A Borel set of unitaries, each a decoded value of one of countably many smooth
maps at a point of its witness set where the full derivative has rank at most `r`,
with `r + (card n)² < 2 (card n)²`, is Haar-null. -/
theorem unitaryHaar_eq_zero_of_rankDeficient_cover {ι : Type*} [Countable ι]
    (L : ι → V ≃ₗ[ℝ] Matrix n n ℂ) (f : ι → E → V) (T : ι → Set E) {r : ℕ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hrank : ∀ i, ∀ x ∈ T i,
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (f i) x).toLinearMap) ≤ r)
    (hr : r + Fintype.card n ^ 2 < 2 * Fintype.card n ^ 2)
    {S : Set (Matrix.unitaryGroup n ℂ)} (hS : MeasurableSet S)
    (hcover : ∀ U ∈ S, ∃ i, ∃ x ∈ T i, L i (f i x) = (U : Matrix n n ℂ)) :
    unitaryHaar n S = 0 :=
  unitaryHaar_eq_zero_of_normalThickening_cover (E := fun _ => E) (V := fun _ => V) L f T hS
    hcover fun i => volume_image_normalThickening_eq_zero (L i) (hf i) (hrank i) hr

end NLQC
