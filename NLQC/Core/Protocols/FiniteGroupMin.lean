module

public import NLQC.Core.Protocols.FiniteGroupDiagonal
public import NLQC.Core.Protocols.Swap

@[expose] public section

/-!
# The symmetric finite-group diagonal bound
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker

variable {ι κ α β : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable (P : ProjectiveResolution ι α) (Q : ProjectiveResolution κ β)

theorem swapFactors_prod_spectral (g : κ × ι → ℂ) :
    swapFactors ((Q.prod P).spectral g) = (P.prod Q).spectral (fun x => g x.swap) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [swapFactors, submatrix_apply, ProjectiveResolution.spectral, Matrix.sum_apply,
    Matrix.smul_apply, ProjectiveResolution.prod_proj, kronecker_apply, Prod.swap_prod_mk,
    smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A block-diagonal unitary approximating the residual phases within `ε`, with a
byproduct-form implementation, gives an approximate LOSCC implementation of the
block-phase gate. -/
theorem hasApproxLOSCC_of_residual (θ : ι → κ → ℝ) (i₀ : ι) (j₀ : κ)
    {V : Matrix (α × β) (α × β) ℂ} {R : ℕ} (hVU : V ∈ unitaryGroup (α × β) ℂ)
    (himpl : HasByproductImpl ⊤ V R) {v : ι × κ → ℂ} (hv : V = (P.prod Q).spectral v) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ∀ x, ‖v x - exp ((residualPhase θ i₀ j₀ x.1 x.2 : ℂ) * I)‖ ≤ ε) :
    HasApproxLOSCC (blockPhase P Q θ) R ε := by
  set LA := P.spectral (fun i => exp ((θ i j₀ - θ i₀ j₀) * I))
  set LB := Q.spectral (fun j => exp ((θ i₀ j - θ i₀ j₀) * I))
  have hLA : LA ∈ unitaryGroup α ℂ := P.spectral_mem_unitaryGroup fun _ => by
    rw [← Complex.ofReal_sub]; exact norm_exp_ofReal_mul_I _
  have hLB : LB ∈ unitaryGroup β ℂ := Q.spectral_mem_unitaryGroup fun _ => by
    rw [← Complex.ofReal_sub]; exact norm_exp_ofReal_mul_I _
  have hW : exp (θ i₀ j₀ * I) • (LA ⊗ₖ LB) ∈ unitaryGroup (α × β) ℂ :=
    smul_mem_unitaryGroup (kronecker_mem_unitaryGroup hLA hLB) (norm_exp_ofReal_mul_I _)
  have hexact : HasExactLOSCC (exp (θ i₀ j₀ * I) • ((LA ⊗ₖ LB) * V)) R :=
    (himpl.toExact hVU hLA hLB).smul (norm_exp_ofReal_mul_I _)
  have hD := blockPhase_eq_local_mul_residual P Q θ i₀ j₀
  have hU : IsIsometry (blockPhase P Q θ) :=
    SharedMeasurement.isIsometry_of_mem_unitaryGroup (blockPhase_mem_unitaryGroup P Q θ)
  have hU' : IsIsometry (exp (θ i₀ j₀ * I) • ((LA ⊗ₖ LB) * V)) := by
    rw [← Matrix.smul_mul]
    exact SharedMeasurement.isIsometry_of_mem_unitaryGroup (mul_mem hW hVU)
  refine hexact.toApprox hU' hU ?_
  have hdiff : exp (θ i₀ j₀ * I) • ((LA ⊗ₖ LB) * V) - blockPhase P Q θ =
      (exp (θ i₀ j₀ * I) • (LA ⊗ₖ LB)) * (V - blockPhase P Q (residualPhase θ i₀ j₀)) := by
    rw [hD, ← smul_sub, ← Matrix.mul_sub, Matrix.smul_mul]
  rw [hdiff]
  have hres : opNorm (V - blockPhase P Q (residualPhase θ i₀ j₀)) ≤ ε := by
    rw [hv, blockPhase_eq_spectral, ProjectiveResolution.spectral_sub]
    exact (P.prod Q).opNorm_spectral_le hε0 hε
  calc opNorm ((exp (θ i₀ j₀ * I) • (LA ⊗ₖ LB)) * (V - blockPhase P Q (residualPhase θ i₀ j₀)))
      ≤ opNorm (exp (θ i₀ j₀ * I) • (LA ⊗ₖ LB)) *
          opNorm (V - blockPhase P Q (residualPhase θ i₀ j₀)) := opNorm_mul_le _ _
    _ ≤ 1 * ε := mul_le_mul (SharedMeasurement.isIsometry_of_mem_unitaryGroup hW).opNorm_le_one
          hres (opNorm_nonneg _) zero_le_one
    _ = ε := one_mul _

/-- The finite-group protocol with the group on Alice's side: Schmidt rank at
most `N^(p-1)`, normalized diamond error at most `π/N`. -/
theorem hasApproxLOSCC_blockPhase_alice (θ : ι → κ → ℝ) (i₀ : ι) (j₀ : κ) (N : ℕ) [NeZero N] :
    HasApproxLOSCC (blockPhase P Q θ) (N ^ (Fintype.card ι - 1)) (Real.pi / N) := by
  set δ := residualPhase θ i₀ j₀
  set n : κ → {i // i ≠ i₀} → ZMod N :=
    fun j i => ((round (δ i.1 j * N / (2 * Real.pi)) : ℤ) : ZMod N)
  set V' := controlledTarget Q n (zmodRep N P i₀)
  have hV'U := controlledTarget_mem_unitaryGroup Q n (zmodRep N P i₀)
  have himpl : HasByproductImpl ⊤ (swapFactors V') (N ^ (Fintype.card ι - 1)) := by
    rw [← card_zmodGroup N i₀]
    exact ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, (groupMeasurement Q n (zmodRep N P i₀) (zmodCharacters N)).swap,
      (groupByproductForm Q n (zmodRep N P i₀) (zmodCharacters N)).swap, le_rfl,
      fun _ _ => Submonoid.mem_top _⟩
  refine hasApproxLOSCC_of_residual P Q θ i₀ j₀ (swapFactors_mem_unitaryGroup hV'U) himpl
    (by rw [controlledTarget_zmod, swapFactors_prod_spectral]) (by positivity) fun x => ?_
  by_cases h : x.1 = i₀
  · have h0 : residualPhase θ i₀ j₀ i₀ x.2 = 0 := by simp only [residualPhase]; ring
    simp only [Prod.snd_swap, Prod.fst_swap, h, dite_true, h0, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, sub_self, norm_zero]
    positivity
  · simp only [Prod.snd_swap, Prod.fst_swap, h, dite_false]
    rw [norm_sub_rev]
    exact norm_exp_sub_round_le N (δ x.1 x.2)

/-- **`eq:old`, symmetric form.** Schmidt rank at most `N^(min(p,r)-1)` with
normalized diamond error at most `π/N`. -/
theorem hasApproxLOSCC_blockPhase_min (θ : ι → κ → ℝ) (i₀ : ι) (j₀ : κ) (N : ℕ) [NeZero N] :
    HasApproxLOSCC (blockPhase P Q θ) (N ^ (min (Fintype.card ι) (Fintype.card κ) - 1))
      (Real.pi / N) := by
  rcases le_total (Fintype.card ι) (Fintype.card κ) with h | h
  · rw [min_eq_left h]
    exact hasApproxLOSCC_blockPhase_alice P Q θ i₀ j₀ N
  · rw [min_eq_right h]
    exact hasApproxLOSCC_blockPhase P Q θ i₀ j₀ N

/-- For full diamond error `ε > 0` and `2π/ε ≤ 2^m`, every
block-phase gate has an LOSCC implementation with full diamond error at most `ε`
and Schmidt rank at most `2^(m(min(p,r)-1))`, i.e.
`q ≤ 2(min(p,r)-1)m` resource qubits. -/
theorem hasApproxLOSCC_blockPhase_min_pow_two (θ : ι → κ → ℝ) (i₀ : ι) (j₀ : κ) {ε : ℝ}
    (hε : 0 < ε) (m : ℕ) (hm : 2 * Real.pi / ε ≤ 2 ^ m) :
    HasApproxLOSCC (blockPhase P Q θ)
      (2 ^ (m * (min (Fintype.card ι) (Fintype.card κ) - 1))) (ε / 2) := by
  have h := hasApproxLOSCC_blockPhase_min P Q θ i₀ j₀ (2 ^ m)
  rw [← pow_mul] at h
  refine h.mono ?_
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  push_cast
  rw [div_le_iff₀ h2]
  rw [div_le_iff₀ hε] at hm
  linarith

end NLQC.Core
