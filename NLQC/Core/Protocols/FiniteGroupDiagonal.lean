module

public import NLQC.Core.Protocols.FiniteGroupProtocol
public import NLQC.Core.Unitaries.UnitaryError
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

@[expose] public section

/-!
# The finite-group diagonal bound

For `G = (ℤ/N)^S` with `S` the non-reference Bob sectors, the standard
characters form a complete orthogonal table (`zmodCharacters`) and
`ρ(g) = Q₀ + ∑_{j ≠ j₀} e^{2πi gⱼ/N} Qⱼ` is a unitary representation
(`zmodRep`). Removing the local phases of a block-phase gate and rounding every
residual phase to the grid `2π/N` gives a gate implemented exactly by the
finite-group protocol, with operator error at most `π/N`
(`hasApproxLOSCC_blockPhase`). Hence the full diamond error is at most `2π/N`,
with resource Schmidt rank at most `N^(r-1)`, where `r` is the number of Bob
sectors. For `N = 2^m ≥ 2π/ε` this is the qubit budget `q ≤ 2(r-1)m`
(`hasApproxLOSCC_blockPhase_pow_two`).
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker

section Characters

variable {S : Type} [Fintype S] [DecidableEq S] (N : ℕ) [NeZero N]

theorem addChar_map_sum {A : Type*} [AddCommGroup A] {ψ : AddChar A ℂ} {γ : Type*}
    (s : Finset γ) (x : γ → A) : ψ (∑ j ∈ s, x j) = ∏ j ∈ s, ψ (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]

theorem norm_stdAddChar (x : ZMod N) : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

theorem star_stdAddChar (x : ZMod N) : star (ZMod.stdAddChar x : ℂ) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv]
  have h := norm_stdAddChar N x
  have h0 : (ZMod.stdAddChar x : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hmul : (ZMod.stdAddChar x : ℂ) * star (ZMod.stdAddChar x : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
    norm_num
  exact (inv_eq_of_mul_eq_one_right hmul).symm

/-- The standard characters of `(ℤ/N)^S`. -/
noncomputable def zmodCharacters : CharacterTable (S → ZMod N) (S → ZMod N) where
  χ k h := ZMod.stdAddChar (∑ j, k j * h j)
  map_add k g h := by
    rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
    simp only [Pi.add_apply, mul_add]
  norm_eq_one k g := norm_stdAddChar N _
  orthogonal g h := by
    simp only [star_stdAddChar, ← AddChar.map_add_eq_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← mul_neg, ← mul_add]
    simp only [addChar_map_sum]
    rw [← Fintype.piFinset_univ,
      Finset.sum_prod_piFinset Finset.univ (fun j y => ZMod.stdAddChar (y * (g j + -h j)))]
    simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
    simp only [add_neg_eq_zero, ZMod.card, Fintype.card_fun]
    by_cases hgh : g = h
    · subst hgh
      simp
    · obtain ⟨j, hj⟩ : ∃ j, g j ≠ h j := by
        by_contra hc
        push Not at hc
        exact hgh (funext hc)
      simp only [hgh, ite_false]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- `ρ(g) = Q_{j₀} + ∑_{j ≠ j₀} e^{2πi g_j / N} Q_j`. -/
noncomputable def zmodRep {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    (Q : ProjectiveResolution κ β) (j₀ : κ) : UnitaryRep ({j // j ≠ j₀} → ZMod N) β where
  ρ g := Q.spectral fun j => if h : j = j₀ then 1 else ZMod.stdAddChar (g ⟨j, h⟩)
  map_add g g' := by
    rw [Q.spectral_mul]
    congr 1
    funext j
    by_cases h : j = j₀ <;> simp [h, AddChar.map_add_eq_mul]
  mem g := Q.spectral_mem_unitaryGroup fun j => by
    by_cases h : j = j₀
    · simp [h]
    · simp only [h, dite_false]; exact norm_stdAddChar N _

end Characters

section Diagonal

variable {ι κ α β : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable (P : ProjectiveResolution ι α) (Q : ProjectiveResolution κ β)

/-- Removing local row and column phases as an operator identity. -/
theorem blockPhase_eq_local_mul_residual (θ : ι → κ → ℝ) (i₀ : ι) (j₀ : κ) :
    blockPhase P Q θ =
      exp (θ i₀ j₀ * I) •
        ((P.spectral (fun i => exp ((θ i j₀ - θ i₀ j₀) * I)) ⊗ₖ
            Q.spectral (fun j => exp ((θ i₀ j - θ i₀ j₀) * I))) *
          blockPhase P Q (residualPhase θ i₀ j₀)) := by
  rw [blockPhase_eq_spectral, blockPhase_eq_spectral, P.kronecker_spectral, ProjectiveResolution.spectral_mul,
    ProjectiveResolution.smul_spectral]
  congr 1
  funext ⟨i, j⟩
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ← Complex.exp_add]
  congr 1
  simp only [residualPhase]
  push_cast
  ring

/-- The finite-group target for grid labels, as a block-diagonal operator. -/
theorem controlledTarget_zmod (N : ℕ) [NeZero N] (j₀ : κ) (n : ι → {j // j ≠ j₀} → ZMod N) :
    controlledTarget P n (zmodRep N Q j₀) =
      (P.prod Q).spectral fun x =>
        if h : x.2 = j₀ then 1 else (ZMod.stdAddChar (n x.1 ⟨x.2, h⟩) : ℂ) := by
  simp only [controlledTarget, zmodRep, ProjectiveResolution.spectral, kronecker_sum,
    kronecker_smul, Fintype.sum_prod_type, ProjectiveResolution.prod_proj]

/-- `|G|` for the group of non-reference Bob labels. -/
theorem card_zmodGroup (N : ℕ) [NeZero N] (j₀ : κ) :
    Fintype.card ({j // j ≠ j₀} → ZMod N) = N ^ (Fintype.card κ - 1) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- Rounding a real phase to the grid `2π/N` costs at most `π/N`. -/
theorem norm_exp_sub_round_le (N : ℕ) [NeZero N] (δ : ℝ) :
    ‖exp ((δ : ℂ) * I) -
        (ZMod.stdAddChar ((round (δ * N / (2 * Real.pi)) : ℤ) : ZMod N) : ℂ)‖ ≤
      Real.pi / N := by
  set m : ℤ := round (δ * N / (2 * Real.pi))
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hcoe : (ZMod.stdAddChar (m : ZMod N) : ℂ) = exp (((2 * Real.pi * m / N : ℝ) : ℂ) * I) := by
    rw [ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [hcoe]
  refine (norm_exp_sub_exp_le _ _).trans ?_
  have hr := abs_sub_round (δ * N / (2 * Real.pi))
  have hpi := Real.pi_pos
  have : δ - 2 * Real.pi * m / N = (2 * Real.pi / N) * (δ * N / (2 * Real.pi) - m) := by
    field_simp
  rw [this, abs_mul, abs_of_pos (by positivity)]
  calc 2 * Real.pi / N * |δ * N / (2 * Real.pi) - m| ≤ 2 * Real.pi / N * (1 / 2) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
    _ = Real.pi / N := by ring

/-- `U` is implemented by an actual finite LOSCC protocol with normalized
(half) diamond error at most `ε` and resource Schmidt rank at most `R`. -/
def HasApproxLOSCC {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (R : ℕ) (ε : ℝ) : Prop :=
  ∃ (ρA ρB σA σB : Type) (_ : Fintype ρA) (_ : Fintype ρB) (_ : Fintype σA) (_ : Fintype σB)
    (_ : DecidableEq ρA) (_ : DecidableEq ρB)
    (P : ClassicalCommunication.FiniteClassicalProtocol ιA ιB ρA ρB ιA ιB Unit Unit σA σB Unit Unit
      ιA ιB Unit Unit),
    diamondError P.operationalChannel (adConj U) ≤ ε ∧ P.HasQuantumFootprint R

theorem HasExactLOSCC.toApprox {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA]
    [DecidableEq ιB] {U' U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} (h : HasExactLOSCC U' R)
    (hU' : IsIsometry U') (hU : IsIsometry U) {ε : ℝ} (hε : opNorm (U' - U) ≤ ε) :
    HasApproxLOSCC U R ε := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P,
    by rw [hP]; exact (diamondError_adConj_le hU' hU).trans hε, hK⟩

/-- Every block-phase gate is approximated by an actual LOSCC
protocol (the finite-group protocol for `(ℤ/N)^(r-1)` after rounding the
residual phases) with normalized diamond error at most `π/N`, i.e. full
diamond error at most `2π/N`, and resource Schmidt rank at most `N^(r-1)`,
where `r` is the number of Bob sectors. -/
theorem hasApproxLOSCC_blockPhase (θ : ι → κ → ℝ) (i₀ : ι) (j₀ : κ) (N : ℕ) [NeZero N] :
    HasApproxLOSCC (blockPhase P Q θ) (N ^ (Fintype.card κ - 1)) (Real.pi / N) := by
  set δ := residualPhase θ i₀ j₀
  set n : ι → {j // j ≠ j₀} → ZMod N :=
    fun i j => ((round (δ i j.1 * N / (2 * Real.pi)) : ℤ) : ZMod N)
  set LA := P.spectral (fun i => exp ((θ i j₀ - θ i₀ j₀) * I))
  set LB := Q.spectral (fun j => exp ((θ i₀ j - θ i₀ j₀) * I))
  set V := controlledTarget P n (zmodRep N Q j₀)
  have hLA : LA ∈ unitaryGroup α ℂ := P.spectral_mem_unitaryGroup fun _ => by
    rw [← Complex.ofReal_sub]; exact norm_exp_ofReal_mul_I _
  have hLB : LB ∈ unitaryGroup β ℂ := Q.spectral_mem_unitaryGroup fun _ => by
    rw [← Complex.ofReal_sub]; exact norm_exp_ofReal_mul_I _
  have hV : V ∈ unitaryGroup (α × β) ℂ := controlledTarget_mem_unitaryGroup _ _ _
  have hW : exp (θ i₀ j₀ * I) • (LA ⊗ₖ LB) ∈ unitaryGroup (α × β) ℂ :=
    smul_mem_unitaryGroup (kronecker_mem_unitaryGroup hLA hLB) (norm_exp_ofReal_mul_I _)
  have hexact : HasExactLOSCC (exp (θ i₀ j₀ * I) • ((LA ⊗ₖ LB) * V))
      (N ^ (Fintype.card κ - 1)) := by
    have himpl : HasByproductImpl ⊤ V (Fintype.card ({j // j ≠ j₀} → ZMod N)) :=
      ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, groupMeasurement P n (zmodRep N Q j₀) (zmodCharacters N),
        groupByproductForm P n (zmodRep N Q j₀) (zmodCharacters N), le_rfl,
        fun _ _ => Submonoid.mem_top _⟩
    rw [← card_zmodGroup N j₀]
    exact (himpl.toExact hV hLA hLB).smul (norm_exp_ofReal_mul_I _)
  have hD := blockPhase_eq_local_mul_residual P Q θ i₀ j₀
  have hU : IsIsometry (blockPhase P Q θ) :=
    SharedMeasurement.isIsometry_of_mem_unitaryGroup (blockPhase_mem_unitaryGroup P Q θ)
  have hU' : IsIsometry (exp (θ i₀ j₀ * I) • ((LA ⊗ₖ LB) * V)) := by
    rw [← Matrix.smul_mul]
    exact SharedMeasurement.isIsometry_of_mem_unitaryGroup (mul_mem hW hV)
  refine hexact.toApprox hU' hU ?_
  have hdiff : exp (θ i₀ j₀ * I) • ((LA ⊗ₖ LB) * V) - blockPhase P Q θ =
      (exp (θ i₀ j₀ * I) • (LA ⊗ₖ LB)) * (V - blockPhase P Q δ) := by
    rw [hD, ← smul_sub, ← Matrix.mul_sub, Matrix.smul_mul]
  rw [hdiff]
  have hres : opNorm (V - blockPhase P Q δ) ≤ Real.pi / N := by
    show opNorm (controlledTarget P n (zmodRep N Q j₀) - blockPhase P Q δ) ≤ _
    rw [controlledTarget_zmod, blockPhase_eq_spectral, ProjectiveResolution.spectral_sub]
    refine (P.prod Q).opNorm_spectral_le (by positivity) fun x => ?_
    by_cases h : x.2 = j₀
    · have h0 : δ x.1 j₀ = 0 := by simp only [δ, residualPhase]; ring
      simp only [Pi.sub_apply, h, dite_true, h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        sub_self, norm_zero]
      positivity
    · simp only [Pi.sub_apply, h, dite_false]
      rw [norm_sub_rev]
      exact norm_exp_sub_round_le N (δ x.1 x.2)
  calc opNorm ((exp (θ i₀ j₀ * I) • (LA ⊗ₖ LB)) * (V - blockPhase P Q δ))
      ≤ opNorm (exp (θ i₀ j₀ * I) • (LA ⊗ₖ LB)) * opNorm (V - blockPhase P Q δ) :=
        opNorm_mul_le _ _
    _ ≤ 1 * (Real.pi / N) :=
        mul_le_mul (SharedMeasurement.isIsometry_of_mem_unitaryGroup hW).opNorm_le_one hres
          (opNorm_nonneg _) zero_le_one
    _ = Real.pi / N := one_mul _

theorem HasApproxLOSCC.mono {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA]
    [DecidableEq ιB] {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {ε ε' : ℝ}
    (h : HasApproxLOSCC U R ε) (hε : ε ≤ ε') : HasApproxLOSCC U R ε' := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP.trans hε, hK⟩

/-- **Finite-group diagonal budget.** For full diamond error `ε > 0` and any
`m` with `2π/ε ≤ 2^m` (e.g. `m = ⌈log₂(2π/ε)⌉`), every block-phase gate has an
LOSCC implementation with normalized diamond error at most `ε/2` (full error at
most `ε`) and Schmidt rank at most `2^(m(r-1))`, i.e. at most `2(r-1)m`
resource qubits. -/
theorem hasApproxLOSCC_blockPhase_pow_two (θ : ι → κ → ℝ) (i₀ : ι) (j₀ : κ) {ε : ℝ}
    (hε : 0 < ε) (m : ℕ) (hm : 2 * Real.pi / ε ≤ 2 ^ m) :
    HasApproxLOSCC (blockPhase P Q θ) (2 ^ (m * (Fintype.card κ - 1))) (ε / 2) := by
  have h := hasApproxLOSCC_blockPhase P Q θ i₀ j₀ (2 ^ m)
  rw [← pow_mul] at h
  refine h.mono ?_
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  push_cast
  rw [div_le_iff₀ h2]
  rw [div_le_iff₀ hε] at hm
  linarith

end Diagonal

section Corollaries

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Computational-basis diagonal unitaries on `d_A × d_B` have LOSCC
implementations with full diamond error at most `ε` and Schmidt rank at most
`2^(m(d_B-1))`, for any `m` with `2π/ε ≤ 2^m`. -/
theorem hasApproxLOSCC_diagonal_pow_two (d : α × β → ℂ) (hd : ∀ x, ‖d x‖ = 1) (a₀ : α) (b₀ : β)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) (hm : 2 * Real.pi / ε ≤ 2 ^ m) :
    HasApproxLOSCC (diagonal d) (2 ^ (m * (Fintype.card β - 1))) (ε / 2) := by
  rw [diagonal_eq_blockPhase d hd]
  exact hasApproxLOSCC_blockPhase_pow_two _ _ _ a₀ b₀ hε m hm

end Corollaries

end NLQC.Core
