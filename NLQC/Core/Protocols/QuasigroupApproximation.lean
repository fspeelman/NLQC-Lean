module

public import NLQC.Core.Protocols.QuasigroupProtocol
public import NLQC.Math.FiniteGroupMixing
public import NLQC.Math.EntrySecondMoment

@[expose] public section

/-!
# Approximating arbitrary controlled unitaries by an approximate quasigroup representation
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Math
open scoped Kronecker

open scoped Matrix.Norms.L2Operator in
theorem opNorm_sub_comm_quasi {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (A B : Matrix α β ℂ) : opNorm (A - B) = opNorm (B - A) := by
  rw [opNorm_eq_l2_opNorm, opNorm_eq_l2_opNorm, norm_sub_rev]

section Theorem2

variable {Q ι ιA ιB M : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
variable [Fintype ι] [DecidableEq ι] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
variable [Fintype M]
variable (q : RightQuasigroup Q) (V : Q → Matrix ιB ιB ℂ) (hV : ∀ k, V k ∈ unitaryGroup ιB ℂ)
variable (P : ProjectiveResolution ι ιA) (g : ι → Q) (φ : FlatReadout Q M)

include hV in
/-- **[Yu, Theorem 2]** (`eqn43`, normalized): if `‖Wᵢ − V (gᵢ)‖ ≤ ζ` for unitaries `Wᵢ` and
`V` is an `(η, δ)`-approximate unitary representation of `Q`, the protocol of [Yu, Fig. 2]
for `∑ᵢ Pᵢ ⊗ V (gᵢ)` implements `∑ᵢ Pᵢ ⊗ Wᵢ` with normalized diamond error at most
`ζ + √(η² + 4δ)`. -/
theorem diamondError_quasigroupProtocol_approx_le {W : ι → Matrix ιB ιB ℂ}
    (hW : ∀ i, W i ∈ unitaryGroup ιB ℂ) {ζ η δ : ℝ} (hζ : 0 ≤ ζ)
    (happrox : ∀ i, opNorm (W i - V (g i)) ≤ ζ) (hrep : IsApproxUnitaryRep q V η δ) :
    diamondError (quasigroupProtocol q V hV P g φ).operationalChannel
      (adConj (controlledGate P W)) ≤ ζ + √(η ^ 2 + 4 * δ) := by
  have h1 := diamondError_quasigroupProtocol_le q V hV P g φ hrep
  have h2 : diamondError (adConj (controlledGate P fun i => V (g i)))
      (adConj (controlledGate P W)) ≤ ζ := by
    refine (diamondError_adConj_le
      (SharedMeasurement.isIsometry_of_mem_unitaryGroup
        (controlledGate_mem_unitaryGroup P fun i => hV (g i)))
      (SharedMeasurement.isIsometry_of_mem_unitaryGroup
        (controlledGate_mem_unitaryGroup P hW))).trans ?_
    rw [controlledGate_sub, controlledGate]
    exact P.opNorm_sum_kronecker_le _ hζ fun i => by
      rw [opNorm_sub_comm_quasi]
      exact happrox i
  calc _ ≤ diamondError (quasigroupProtocol q V hV P g φ).operationalChannel
        (adConj (controlledGate P fun i => V (g i))) +
        diamondError (adConj (controlledGate P fun i => V (g i)))
          (adConj (controlledGate P W)) := diamondError_triangle _ _ _
    _ ≤ √(η ^ 2 + 4 * δ) + ζ := add_le_add h1 h2
    _ = ζ + √(η ^ 2 + 4 * δ) := add_comm _ _

include hV in
/-- [Yu, Theorem 2], LOSCC form: `∑ᵢ Pᵢ ⊗ Wᵢ` has an approximate LOSCC protocol with
Schmidt rank `|Q|` and normalized diamond error `ζ + √(η² + 4δ)`. -/
theorem hasApproxLOSCC_controlledQuasigroup_approx {W : ι → Matrix ιB ιB ℂ}
    (hW : ∀ i, W i ∈ unitaryGroup ιB ℂ) {ζ η δ : ℝ} (hζ : 0 ≤ ζ)
    (happrox : ∀ i, opNorm (W i - V (g i)) ≤ ζ) (hrep : IsApproxUnitaryRep q V η δ) :
    HasApproxLOSCC (controlledGate P W) (Fintype.card Q) (ζ + √(η ^ 2 + 4 * δ)) :=
  ⟨Q, Q, Q, Fin (Fintype.card Q), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    quasigroupProtocol q V hV P g (FlatReadout.fourier (Fintype.equivFin Q)),
    diamondError_quasigroupProtocol_approx_le q V hV P g _ hW hζ happrox hrep,
    hasQuantumFootprint_quasigroupProtocol q V hV P g _⟩

end Theorem2

section Mixing

variable {G Q ιB : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype Q] [DecidableEq Q]
  [Nonempty Q] [Fintype ιB] [DecidableEq ιB]

/-- The operator-norm distance `‖ρ x − ρ y‖` of a unitary representation. -/
noncomputable def repDist (ρ : G →* unitaryGroup ιB ℂ) (x y : G) : ℝ :=
  opNorm ((ρ x : Matrix ιB ιB ℂ) - (ρ y : Matrix ιB ιB ℂ))

omit [Fintype G] [DecidableEq G] in
theorem repDist_mul_left (ρ : G →* unitaryGroup ιB ℂ) (g x y : G) :
    repDist ρ (g * x) (g * y) = repDist ρ x y := by
  have hg : (ρ g : Matrix ιB ιB ℂ) ∈ unitaryGroup ιB ℂ := (ρ g).2
  have h1 : IsIsometry (ρ g : Matrix ιB ιB ℂ) := SharedMeasurement.isIsometry_of_mem_unitaryGroup hg
  have h2 : IsIsometry (ρ g : Matrix ιB ιB ℂ)ᴴ := by
    have := Unitary.star_mem hg
    exact SharedMeasurement.isIsometry_of_mem_unitaryGroup this
  simp only [repDist, map_mul, Submonoid.coe_mul, ← Matrix.mul_sub]
  set X := (ρ x : Matrix ιB ιB ℂ) - (ρ y : Matrix ιB ιB ℂ)
  refine le_antisymm (opNorm_isometry_mul_le h1 X) ?_
  calc opNorm X = opNorm ((ρ g : Matrix ιB ιB ℂ)ᴴ * ((ρ g : Matrix ιB ιB ℂ) * X)) := by
        rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    _ ≤ _ := opNorm_isometry_mul_le h2 _

/-- **[Yu, Lemma 2] for a finite group of unitaries.** If the family `V : Q → G` mixes with
`Λ` (`NLQC.Math.IsMixingBound`), `η > 0`, `δ ≥ 0` and `4 Λ² |G| ≤ δ² |B(η/2)|` for the ball
`B(η/2) = {g : ‖ρ g − 1‖ < η/2}`, then `k ↦ ρ (V k)` is an `(η, δ)`-approximate unitary
representation of some right quasigroup on `Q`. -/
theorem isApproxUnitaryRep_of_mixing (ρ : G →* unitaryGroup ιB ℂ) {V : Q → G} {Λ η δ : ℝ}
    (hmix : IsMixingBound V Λ) (hη : 0 < η) (hδ : 0 ≤ δ)
    (hcond : 4 * Λ ^ 2 * Fintype.card G ≤ δ ^ 2 * (ballOne (repDist ρ) (η / 2)).card) :
    ∃ q : RightQuasigroup Q, IsApproxUnitaryRep q (fun k => (ρ (V k) : Matrix ιB ιB ℂ)) η δ := by
  obtain ⟨q, hq⟩ := exists_rightQuasigroup_of_mixing (repDist ρ)
    (fun x y => opNorm_sub_comm_quasi _ _)
    (fun x y z => by
      simp only [repDist]
      calc opNorm ((ρ x : Matrix ιB ιB ℂ) - (ρ z : Matrix ιB ιB ℂ))
          = opNorm (((ρ x : Matrix ιB ιB ℂ) - (ρ y : Matrix ιB ιB ℂ)) +
            ((ρ y : Matrix ιB ιB ℂ) - (ρ z : Matrix ιB ιB ℂ))) := by
            rw [sub_add_sub_cancel]
        _ ≤ _ := opNorm_add_le _ _)
    (repDist_mul_left ρ) (fun x => by simp [repDist, opNorm_eq_zero_iff]) hmix hη hδ hcond
  refine ⟨q, fun k => (hq k).trans (le_of_eq ?_)⟩
  congr 3
  ext j
  simp only [repDist, map_mul, Submonoid.coe_mul]

/-- **Finite-group form of [Yu, Sec. IV]**: approximations `‖Wᵢ − ρ (V (gᵢ))‖ ≤ ζ` from a
mixing family give an approximate LOSCC protocol for `∑ᵢ Pᵢ ⊗ Wᵢ` with Schmidt rank `|Q|` and
normalized diamond error `ζ + √(η² + 4δ)`. -/
theorem hasApproxLOSCC_of_mixing {ι ιA : Type} [Fintype ι] [DecidableEq ι] [Fintype ιA]
    [DecidableEq ιA] (P : ProjectiveResolution ι ιA) (ρ : G →* unitaryGroup ιB ℂ) {V : Q → G}
    (g : ι → Q) {W : ι → Matrix ιB ιB ℂ} (hW : ∀ i, W i ∈ unitaryGroup ιB ℂ) {Λ ζ η δ : ℝ}
    (hmix : IsMixingBound V Λ) (hζ : 0 ≤ ζ) (hη : 0 < η) (hδ : 0 ≤ δ)
    (hcond : 4 * Λ ^ 2 * Fintype.card G ≤ δ ^ 2 * (ballOne (repDist ρ) (η / 2)).card)
    (happrox : ∀ i, opNorm (W i - (ρ (V (g i)) : Matrix ιB ιB ℂ)) ≤ ζ) :
    HasApproxLOSCC (controlledGate P W) (Fintype.card Q) (ζ + √(η ^ 2 + 4 * δ)) := by
  obtain ⟨q, hq⟩ := isApproxUnitaryRep_of_mixing ρ hmix hη hδ hcond
  exact hasApproxLOSCC_controlledQuasigroup_approx q _ (fun k => (ρ (V k)).2) P g hW hζ
    happrox hq

end Mixing

section Averaging

open scoped Matrix.Norms.L2Operator

/-- **Averaging bound for an approximate representation.** If `V` is an
`(η, δ)`-approximate unitary representation (`η ≥ 0`), then for every `k` and every diagonal
entry `a`, `∑_j |V_j(a, a)|² − ∑_l |(V_l V_k)(a, a)|² ≤ N (2η + δ)`. -/
theorem sum_normSq_sub_le_of_isApproxUnitaryRep {Q ιB : Type} [Fintype Q] [DecidableEq Q]
    [Fintype ιB] [DecidableEq ιB] (q : RightQuasigroup Q) (V : Q → Matrix ιB ιB ℂ)
    (hV : ∀ k, V k ∈ unitaryGroup ιB ℂ) {η δ : ℝ} (hη : 0 ≤ η)
    (hrep : IsApproxUnitaryRep q V η δ) (k : Q) (a : ιB) :
    ∑ j, Complex.normSq (V j a a) - ∑ l, Complex.normSq ((V l * V k) a a) ≤
      Fintype.card Q * (2 * η + δ) := by
  have hbij : ∑ l, Complex.normSq ((V l * V k) a a) =
      ∑ j, Complex.normSq ((V (q.ldiv j k) * V k) a a) :=
    (Equiv.sum_comp (q.mulRight k).symm fun l => Complex.normSq ((V l * V k) a a)).symm
  rw [hbij, ← Finset.sum_sub_distrib]
  have hpt : ∀ j, Complex.normSq (V j a a) - Complex.normSq ((V (q.ldiv j k) * V k) a a) ≤
      if opNorm (V (q.ldiv j k) * V k - V j) < η then 2 * η else 1 := by
    intro j
    have hVj := entry_norm_bound_of_unitary (hV j) a a
    have hW := entry_norm_bound_of_unitary (mul_mem (hV (q.ldiv j k)) (hV k)) a a
    split_ifs with hj
    · refine (normSq_sub_normSq_le_two_mul hVj hW).trans ?_
      have h1 := norm_apply_le_l2_opNorm (V j - V (q.ldiv j k) * V k) a a
      rw [Matrix.sub_apply, ← opNorm_eq_l2_opNorm, opNorm_sub_comm_quasi] at h1
      linarith
    · have h0 := Complex.normSq_nonneg ((V (q.ldiv j k) * V k) a a)
      have h1 : Complex.normSq (V j a a) ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg (V j a a)]
      linarith
  refine (Finset.sum_le_sum fun j _ => hpt j).trans ?_
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have hG := hrep k
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset Q)) fun j => opNorm (V (q.ldiv j k) * V k - V j) < η
  rw [Finset.card_univ] at hcard
  have hc : ((Finset.univ.filter fun j => ¬ opNorm (V (q.ldiv j k) * V k - V j) < η).card : ℝ) =
      Fintype.card Q - (Finset.univ.filter fun j =>
        opNorm (V (q.ldiv j k) * V k - V j) < η).card := by
    rw [← hcard]; push_cast; ring
  have hle : ((Finset.univ.filter fun j => opNorm (V (q.ldiv j k) * V k - V j) < η).card : ℝ) ≤
      Fintype.card Q := by
    exact_mod_cast hcard ▸ Nat.le_add_right _ _
  rw [hc]
  nlinarith

end Averaging

end NLQC.Core
