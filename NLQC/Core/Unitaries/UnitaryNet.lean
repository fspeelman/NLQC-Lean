module

public import NLQC.Math.Geometry.UnitaryHaarInverse
public import NLQC.Math.Geometry.FiniteDimensionalNets
public import NLQC.Math.LinearAlgebra.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# Haar cells of an operator-norm net of the unitary group

A maximal
`δ`-separated family of `U(d)` in operator norm has at most `(1 + 2/δ)^{2d²}`
points and is a `δ`-net (`exists_unitary_net`). Assigning each unitary to the
first net point within distance `δ` partitions the probability Haar measure
into cells of masses `w`. Right multiplication by a fixed unitary `h`
preserves Haar measure, so the joint law of the cells of `g` and `g h` is a
coupling of `w` with itself, supported on pairs of net points `(qₐ, q_b)` with
`‖q_b - qₐ h‖_op ≤ 2δ` (`exists_unitary_cells`).
-/

namespace NLQC.Core

open Matrix NLQC MeasureTheory

section Net

open scoped Matrix.Norms.L2Operator

variable (β : Type) [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
/-- Complex square matrices form a real vector space of dimension `2 d²`. -/
theorem finrank_real_matrix :
    Module.finrank ℝ (Matrix β β ℂ) = 2 * Fintype.card β ^ 2 := by
  rw [Module.finrank_matrix, Complex.finrank_real_complex]; ring

/-- Volumetric operator-norm `δ`-net of the unitary group, consisting of unitaries. -/
theorem exists_unitary_net [Nonempty β] {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (Matrix β β ℂ), (∀ y ∈ F, y ∈ unitaryGroup β ℂ) ∧
      (F.card : ℝ) ≤ (1 + 2 / δ) ^ (2 * Fintype.card β ^ 2) ∧
      ∀ x ∈ unitaryGroup β ℂ, ∃ y ∈ F, opNorm (x - y) ≤ δ := by
  obtain ⟨F, hFA, hcard, hnet⟩ := exists_finset_net_of_subset_closedBall
    (E := Matrix β β ℂ) (A := (unitaryGroup β ℂ : Set (Matrix β β ℂ)))
    (fun x hx => (CStarRing.norm_of_mem_unitary hx).le) hδ
  refine ⟨F, hFA, ?_, fun x hx => ?_⟩
  · rwa [finrank_real_matrix] at hcard
  · obtain ⟨y, hy, hxy⟩ := hnet x hx
    exact ⟨y, hy, by rwa [opNorm_eq_l2_opNorm]⟩

variable {β}

/-- If `g` is within `δ` of `A` and `g h` within `δ` of `B`, with `h` unitary,
then `B` is within `2δ` of `A h`. -/
theorem opNorm_sub_mul_le_of_near [Nonempty β] {A B g h : Matrix β β ℂ} {δ : ℝ}
    (hh : h ∈ unitaryGroup β ℂ) (hA : opNorm (g - A) ≤ δ) (hB : opNorm (g * h - B) ≤ δ) :
    opNorm (B - A * h) ≤ 2 * δ := by
  rw [opNorm_eq_l2_opNorm] at hA hB ⊢
  have hn : ‖h‖ = 1 := CStarRing.norm_of_mem_unitary hh
  have heq : B - A * h = -(g * h - B) + (g - A) * h := by noncomm_ring
  calc ‖B - A * h‖ ≤ ‖g * h - B‖ + ‖(g - A) * h‖ := by
        rw [heq]; exact (norm_add_le _ _).trans (by rw [norm_neg])
    _ ≤ δ + δ * 1 := by
        gcongr
        exact (norm_mul_le _ _).trans (by rw [hn]; gcongr)
    _ = 2 * δ := by ring

end Net

/-- `A ↦ toCLM A` as a complex-linear map. -/
private noncomputable def toCLMLinearMap (β : Type) [Fintype β] [DecidableEq β] :
    Matrix β β ℂ →ₗ[ℂ] (EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ β) where
  toFun := toCLM
  map_add' A B := by
    ext x i
    simp [toCLM_apply, Matrix.add_mulVec]
  map_smul' c A := by
    ext x i
    simp [toCLM_apply, Matrix.smul_mulVec]

private theorem continuous_opNorm_square (β : Type) [Fintype β] [DecidableEq β] :
    Continuous (fun A : Matrix β β ℂ => opNorm A) :=
  continuous_norm.comp (LinearMap.continuous_of_finiteDimensional (toCLMLinearMap β))

/-- Operator-norm `δ`-net cells of the unitary group: finitely many unitaries
`qₐ` with Haar cell masses `wₐ`, and for every unitary `h` a coupling `Γ` of
`w` with itself whose mean cost `∑ Γₐ_b ‖q_b - qₐ h‖_op` is at most `2δ`. -/
theorem exists_unitary_cells (β : Type) [Fintype β] [DecidableEq β] [Nonempty β] {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (K : ℕ) (q : Fin K → Matrix β β ℂ) (w : Fin K → ℝ),
      (K : ℝ) ≤ (1 + 2 / δ) ^ (2 * Fintype.card β ^ 2) ∧
      (∀ a, q a ∈ unitaryGroup β ℂ) ∧ (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      ∀ h ∈ unitaryGroup β ℂ, ∃ Γ : Matrix (Fin K) (Fin K) ℝ, (∀ a b, 0 ≤ Γ a b) ∧
        (∀ a, ∑ b, Γ a b = w a) ∧ (∀ b, ∑ a, Γ a b = w b) ∧
        ∑ a, ∑ b, Γ a b * opNorm (q b - q a * h) ≤ 2 * δ := by
  classical
  obtain ⟨F, hFU, hcard, hnet⟩ := exists_unitary_net β hδ
  set K := F.card
  let e := F.equivFin
  let q : Fin K → Matrix β β ℂ := fun a => (e.symm a).1
  have hq : ∀ a, q a ∈ unitaryGroup β ℂ := fun a => hFU _ (e.symm a).2
  have hqnet : ∀ x ∈ unitaryGroup β ℂ, ∃ a, opNorm (x - q a) ≤ δ := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hnet x hx
    exact ⟨e ⟨y, hy⟩, by simpa [q] using hxy⟩
  let G := unitaryGroup β ℂ
  let μ := unitaryHaar β
  -- the closed balls around net points
  let P : G → Fin K → Prop := fun g a => opNorm (g.1 - q a) ≤ δ
  have hPm : ∀ a, MeasurableSet {g : G | P g a} := fun a =>
    (isClosed_le ((continuous_opNorm_square β).comp
      (continuous_subtype_val.sub continuous_const)) continuous_const).measurableSet
  have hne : ∀ g : G, (Finset.univ.filter (P g)).Nonempty := fun g => by
    obtain ⟨a, ha⟩ := hqnet g.1 g.2
    exact ⟨a, by simpa using ha⟩
  let cell : G → Fin K := fun g => (Finset.univ.filter (P g)).min' (hne g)
  have hcell : ∀ g a, cell g = a ↔ P g a ∧ ∀ b < a, ¬ P g b := by
    intro g a
    constructor
    · rintro rfl
      refine ⟨by simpa using Finset.min'_mem _ (hne g), fun b hb hPb => ?_⟩
      exact absurd (Finset.min'_le _ b (by simpa using hPb)) (not_le.mpr hb)
    · rintro ⟨ha, hmin⟩
      refine le_antisymm (Finset.min'_le _ a (by simpa using ha)) (Finset.le_min' _ _ _ ?_)
      intro b hb
      by_contra hlt
      exact hmin b (not_le.mp hlt) (by simpa using hb)
  have hcellP : ∀ g, P g (cell g) := fun g => ((hcell g _).mp rfl).1
  have hCm : ∀ a, MeasurableSet (cell ⁻¹' {a}) := by
    intro a
    have : cell ⁻¹' {a} = {g | P g a} ∩ ⋂ b, ⋂ (_ : b < a), {g | P g b}ᶜ := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hcell, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    rw [this]
    exact (hPm a).inter (MeasurableSet.iInter fun b =>
      MeasurableSet.iInter fun _ => (hPm b).compl)
  let w : Fin K → ℝ := fun a => μ.real (cell ⁻¹' {a})
  have hsum : ∀ (S : Set G) (f : G → Fin K), MeasurableSet S →
      (∀ a, MeasurableSet (f ⁻¹' {a})) → ∑ a, μ.real (f ⁻¹' {a} ∩ S) = μ.real S := by
    intro S f hS hf
    have h := sum_measureReal_preimage_singleton (μ := μ.restrict S) Finset.univ
      (f := f) (fun a _ => hf a)
    simp only [Finset.coe_univ, Set.preimage_univ, measureReal_restrict_apply_univ] at h
    rw [← h]
    exact Finset.sum_congr rfl fun a _ => (measureReal_restrict_apply (hf a)).symm
  have hw1 : ∑ a, w a = 1 := by
    have h := hsum Set.univ cell MeasurableSet.univ hCm
    simp only [Set.inter_univ, probReal_univ] at h
    exact h
  refine ⟨K, q, w, hcard, hq, fun a => measureReal_nonneg, hw1, fun h hh => ?_⟩
  let hG : G := ⟨h, hh⟩
  let cellh : G → Fin K := fun g => cell (g * hG)
  have hDm : ∀ b, MeasurableSet (cellh ⁻¹' {b}) := fun b =>
    measurable_mul_const hG (hCm b)
  have hD : ∀ b, μ.real (cellh ⁻¹' {b}) = w b := fun b => by
    change μ.real ((fun g => g * hG) ⁻¹' (cell ⁻¹' {b})) = μ.real (cell ⁻¹' {b})
    rw [measureReal_def, measureReal_def, measure_preimage_mul_right μ hG (cell ⁻¹' {b})]
  refine ⟨fun a b => μ.real (cellh ⁻¹' {b} ∩ cell ⁻¹' {a}), fun a b => measureReal_nonneg,
    fun a => hsum _ cellh (hCm a) hDm, fun b => ?_, ?_⟩
  · rw [← hD b, ← hsum _ cell (hDm b) hCm]
    exact Finset.sum_congr rfl fun a _ => by rw [Set.inter_comm]
  · have hterm : ∀ a b, μ.real (cellh ⁻¹' {b} ∩ cell ⁻¹' {a}) * opNorm (q b - q a * h) ≤
        μ.real (cellh ⁻¹' {b} ∩ cell ⁻¹' {a}) * (2 * δ) := by
      intro a b
      rcases (cellh ⁻¹' {b} ∩ cell ⁻¹' {a}).eq_empty_or_nonempty with hE | ⟨g, hgb, hga⟩
      · simp [hE]
      · refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        have hA : P g a := by
          have := hcellP g; rwa [show cell g = a from hga] at this
        have hB : P (g * hG) b := by
          have := hcellP (g * hG); rwa [show cell (g * hG) = b from hgb] at this
        exact opNorm_sub_mul_le_of_near hh hA hB
    calc ∑ a, ∑ b, μ.real (cellh ⁻¹' {b} ∩ cell ⁻¹' {a}) * opNorm (q b - q a * h)
        ≤ ∑ a, ∑ b, μ.real (cellh ⁻¹' {b} ∩ cell ⁻¹' {a}) * (2 * δ) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
      _ = 2 * δ := by
          simp only [← Finset.sum_mul, hsum _ cellh (hCm _) hDm]
          rw [show (∑ i, μ.real (cell ⁻¹' {i})) = 1 from hw1, one_mul]

end NLQC.Core
