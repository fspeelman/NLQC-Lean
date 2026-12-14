module

public import NLQC.Core.Games.BroadcastUncertainty

@[expose] public section

/-!
# The generalized uncertainty relation
-/

namespace NLQC.Core.Broadcast

open Matrix NLQC NLQC.Math
open scoped ComplexOrder MatrixOrder Kronecker

variable {X Y I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype I]
  [DecidableEq I]

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq I] in
theorem margY_sum_smul (γ : I → X × Y → ℂ) (α : I → ℂ) :
    margY (∑ i, α i • γ i) (∑ i, α i • γ i) =
      ∑ i, ∑ j, (α i * star (α j)) • margY (γ i) (γ j) := by
  ext b b'
  simp only [margY, ptraceA_apply, vecMulVec_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.star_apply, star_sum, star_mul', Matrix.sum_apply, Matrix.smul_apply,
    Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring

omit [DecidableEq I] in
/-- `‖Tr_X |u⟩⟨v|‖₁ ≤ F(v^X, u^X)`. -/
theorem traceNorm_margY_le (u v : X × Y → ℂ) :
    traceNorm (margY u v) ≤ rootFidelity (margX v v) (margX u u) :=
  traceNorm_le fun _ hW => norm_frobInner_margY_le hW u v

omit [DecidableEq X] [DecidableEq Y] [DecidableEq I] in
theorem mul_star_self (a : ℂ) : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **The generalized uncertainty relation** (`thm:generalized-uncertainty-relation`), for any
permutation `σ` of the index set: `D(γ_α^Y, γ_β^Y) ≤ Σ_i D(p(i) γ_i^Y, q(σ i) γ_{σ i}^Y) +
½ Σ_i Σ_{j ≠ i} |α_i ᾱ_j - β_i β̄_j| F(γ_i^X, γ_j^X)`. -/
theorem generalized_uncertainty_relation (γ : I → X × Y → ℂ) (α β : I → ℂ)
    (σ : Equiv.Perm I) :
    traceDist (margY (∑ i, α i • γ i) (∑ i, α i • γ i))
        (margY (∑ i, β i • γ i) (∑ i, β i • γ i)) ≤
      ∑ i, traceDist ((‖α i‖ ^ 2 : ℂ) • margY (γ i) (γ i))
          ((‖β (σ i)‖ ^ 2 : ℂ) • margY (γ (σ i)) (γ (σ i))) +
        (1 / 2) * ∑ i, ∑ j ∈ Finset.univ.erase i,
          ‖α i * star (α j) - β i * star (β j)‖ *
            rootFidelity (margX (γ i) (γ i)) (margX (γ j) (γ j)) := by
  set M : I → I → Matrix Y Y ℂ := fun i j => margY (γ i) (γ j)
  set z : I → I → ℂ := fun i j => α i * star (α j) - β i * star (β j)
  have hsplit : ∀ f : I → I → Matrix Y Y ℂ,
      ∑ i, ∑ j, f i j = ∑ i, f i i + ∑ i, ∑ j ∈ Finset.univ.erase i, f i j := by
    intro f
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hdiff : margY (∑ i, α i • γ i) (∑ i, α i • γ i) -
      margY (∑ i, β i • γ i) (∑ i, β i • γ i) =
      (∑ i, ((‖α i‖ ^ 2 : ℂ) • M i i - (‖β (σ i)‖ ^ 2 : ℂ) • M (σ i) (σ i))) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, z i j • M i j := by
    rw [margY_sum_smul, margY_sum_smul, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, ← sub_smul]
    rw [hsplit (fun i j => (α i * star (α j) - β i * star (β j)) • margY (γ i) (γ j))]
    congr 1
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i => (‖β i‖ ^ 2 : ℂ) • M i i),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_smul, mul_star_self, mul_star_self]
    push_cast
    rfl
  unfold traceDist
  rw [hdiff]
  have h1 := traceNorm_add_le
    (∑ i, ((‖α i‖ ^ 2 : ℂ) • M i i - (‖β (σ i)‖ ^ 2 : ℂ) • M (σ i) (σ i)))
    (∑ i, ∑ j ∈ Finset.univ.erase i, z i j • M i j)
  have h2 := traceNorm_sum_le Finset.univ
    (fun i => (‖α i‖ ^ 2 : ℂ) • M i i - (‖β (σ i)‖ ^ 2 : ℂ) • M (σ i) (σ i))
  have h3 : traceNorm (∑ i, ∑ j ∈ Finset.univ.erase i, z i j • M i j) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, ‖z i j‖ *
        rootFidelity (margX (γ i) (γ i)) (margX (γ j) (γ j)) := by
    refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [traceNorm_smul, rootFidelity_comm]
    exact mul_le_mul_of_nonneg_left (traceNorm_margY_le _ _) (norm_nonneg _)
  simp only [M, z] at h1 h2 h3 ⊢
  rw [← Finset.sum_div]
  linarith

/-- The cross terms as printed (without the factor `½`) give a weaker bound. -/
theorem generalized_uncertainty_relation_source (γ : I → X × Y → ℂ) (α β : I → ℂ)
    (σ : Equiv.Perm I) :
    traceDist (margY (∑ i, α i • γ i) (∑ i, α i • γ i))
        (margY (∑ i, β i • γ i) (∑ i, β i • γ i)) ≤
      ∑ i, traceDist ((‖α i‖ ^ 2 : ℂ) • margY (γ i) (γ i))
          ((‖β (σ i)‖ ^ 2 : ℂ) • margY (γ (σ i)) (γ (σ i))) +
        ∑ i, ∑ j ∈ Finset.univ.erase i,
          ‖α i * star (α j) - β i * star (β j)‖ *
            rootFidelity (margX (γ i) (γ i)) (margX (γ j) (γ j)) := by
  have h := generalized_uncertainty_relation γ α β σ
  have h0 : 0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, ‖α i * star (α j) - β i * star (β j)‖ *
      rootFidelity (margX (γ i) (γ i)) (margX (γ j) (γ j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (norm_nonneg _) (rootFidelity_nonneg _ _)
  linarith

/-- **The generalized uncertainty relation for unit vectors**:
`D(γ_α^Y, γ_β^Y) ≤ D(p, q) + ½ Σ_i Σ_{j ≠ i} |z_ij| F(γ_i^X, γ_j^X)` with
`D(p, q) = ½ Σ_i | |α_i|² - |β_i|² |`. -/
theorem generalized_uncertainty_relation_normalized (γ : I → X × Y → ℂ)
    (hγ : ∀ i, star (γ i) ⬝ᵥ γ i = 1) (α β : I → ℂ) :
    traceDist (margY (∑ i, α i • γ i) (∑ i, α i • γ i))
        (margY (∑ i, β i • γ i) (∑ i, β i • γ i)) ≤
      (1 / 2) * ∑ i, |‖α i‖ ^ 2 - ‖β i‖ ^ 2| +
        (1 / 2) * ∑ i, ∑ j ∈ Finset.univ.erase i,
          ‖α i * star (α j) - β i * star (β j)‖ *
            rootFidelity (margX (γ i) (γ i)) (margX (γ j) (γ j)) := by
  have h := generalized_uncertainty_relation γ α β (Equiv.refl I)
  have hd : ∀ i, traceDist ((‖α i‖ ^ 2 : ℂ) • margY (γ i) (γ i))
      ((‖β i‖ ^ 2 : ℂ) • margY (γ i) (γ i)) = (1 / 2) * |‖α i‖ ^ 2 - ‖β i‖ ^ 2| := by
    intro i
    rw [traceDist, ← sub_smul, traceNorm_smul, PosSemidef.traceNorm_eq_trace (margY_psd _),
      trace_margY, hγ, Complex.one_re, mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    ring
  simp only [Equiv.refl_apply, hd] at h
  rwa [← Finset.mul_sum] at h

/-- **Normalization is needed for the `D(p, q)` form**: one vector `γ = √2 |0⟩|0⟩`, `α = 1`,
`β = 0` gives `D(γ_α^Y, γ_β^Y) = 1 > ½ = D(p, q)` (and there are no cross terms). -/
theorem not_generalized_uncertainty_relation_unnormalized :
    ∃ (γ : Unit → Unit × Unit → ℂ) (α β : Unit → ℂ),
      (1 / 2) * ∑ i, |‖α i‖ ^ 2 - ‖β i‖ ^ 2| <
        traceDist (margY (∑ i, α i • γ i) (∑ i, α i • γ i))
          (margY (∑ i, β i • γ i) (∑ i, β i • γ i)) := by
  refine ⟨fun _ _ => ((√2 : ℝ) : ℂ), fun _ => 1, fun _ => 0, ?_⟩
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  have hm : margY (∑ i : Unit, (1 : ℂ) • fun _ : Unit × Unit => ((√2 : ℝ) : ℂ))
      (∑ i : Unit, (1 : ℂ) • fun _ : Unit × Unit => ((√2 : ℝ) : ℂ)) =
        (2 : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    ext a b
    simp [margY, vecMulVec_apply, h2]
  have hz : margY (∑ i : Unit, (0 : ℂ) • fun _ : Unit × Unit => ((√2 : ℝ) : ℂ))
      (∑ i : Unit, (0 : ℂ) • fun _ : Unit × Unit => ((√2 : ℝ) : ℂ)) = 0 := by
    ext a b
    simp [margY]
  rw [hm, hz, traceDist, sub_zero, PosSemidef.traceNorm_eq_trace
    (PosSemidef.one.smul (by norm_num : (0 : ℂ) ≤ 2))]
  simp [Matrix.trace_smul]
  norm_num

end NLQC.Core.Broadcast
