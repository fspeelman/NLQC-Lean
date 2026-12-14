module

public import NLQC.Core.Games.BroadcastUncertainty

@[expose] public section

/-!
# No orthogonality broadcasting for two distinct qubit bases
-/

namespace NLQC.Papers.GeorgeOrthogonalityBroadcasting

open Matrix NLQC NLQC.Math NLQC.Core.Broadcast
open scoped ComplexOrder Kronecker

/-- `|n̂⟩ = cos(t/2)|0⟩ + e^{iφ} sin(t/2)|1⟩`. -/
noncomputable def nVec (t φ : ℝ) : Fin 2 → ℂ :=
  (Real.cos (t / 2) : ℂ) • Pi.single 0 1 +
    ((Real.sin (t / 2) : ℂ) * Complex.exp (φ * Complex.I)) • Pi.single 1 1

/-- `|-n̂⟩ = sin(t/2)|0⟩ - e^{iφ} cos(t/2)|1⟩`, written with the angle `t - π`. -/
noncomputable def nPerpVec (t φ : ℝ) : Fin 2 → ℂ :=
  (Real.cos ((t - Real.pi) / 2) : ℂ) • Pi.single 0 1 +
    ((Real.sin ((t - Real.pi) / 2) : ℂ) * Complex.exp (φ * Complex.I)) • Pi.single 1 1

theorem nPerpVec_eq (t φ : ℝ) :
    nPerpVec t φ = ![(Real.sin (t / 2) : ℂ), -((Real.cos (t / 2) : ℂ) *
      Complex.exp (φ * Complex.I))] := by
  have h1 : Real.cos ((t - Real.pi) / 2) = Real.sin (t / 2) := by
    rw [show (t - Real.pi) / 2 = t / 2 - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  have h2 : Real.sin ((t - Real.pi) / 2) = -Real.cos (t / 2) := by
    rw [show (t - Real.pi) / 2 = t / 2 - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
  funext i
  fin_cases i <;> simp [nPerpVec, h1, h2]

/-- The four qubit states `|0⟩, |1⟩` (`θ = 0`) and `|n̂⟩, |-n̂⟩` (`θ = 1`). -/
noncomputable def twoBasesVec (t φ : ℝ) : Fin 2 → Fin 2 → Fin 2 → ℂ
  | 0, i => Pi.single i 1
  | 1, 0 => nVec t φ
  | 1, 1 => nPerpVec t φ

/-- The ensemble of `Cor:orthogonality-broadcasting-no-go`. -/
noncomputable def twoBases (t φ : ℝ) (θ i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  pureState (twoBasesVec t φ θ i)

theorem unit_comb (x φ : ℝ) :
    star ((Real.cos x : ℂ) • (Pi.single 0 1 : Fin 2 → ℂ) +
        ((Real.sin x : ℂ) * Complex.exp (φ * Complex.I)) • Pi.single 1 1) ⬝ᵥ
      ((Real.cos x : ℂ) • (Pi.single 0 1 : Fin 2 → ℂ) +
        ((Real.sin x : ℂ) * Complex.exp (φ * Complex.I)) • Pi.single 1 1) = 1 := by
  have he : (starRingEnd ℂ) (Complex.exp (φ * Complex.I)) * Complex.exp (φ * Complex.I) = 1 := by
    rw [mul_comm]; exact exp_mul_star_exp φ
  have hcs : Complex.cos x * Complex.cos x + Complex.sin x * Complex.sin x = 1 := by
    rw [← sq, ← sq, add_comm]; exact Complex.sin_sq_add_cos_sq x
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.add_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
  simp
  linear_combination (Complex.sin x * Complex.sin x) * he + hcs

/-- **`Cor:orthogonality-broadcasting-no-go`**: the orthogonality of two distinct qubit bases
`{|0⟩, |1⟩}` and `{|n̂⟩, |-n̂⟩}` (`0 < t < π`) cannot be broadcast. With Alice's perfect
readout of `{|0⟩, |1⟩}` the fidelity term of the uncertainty relation vanishes
(`rootFidelity_eq_zero`), so `1 ≤ D(α_n̂^B, α_{-n̂}^B) ≤ |cos t| D(α₀^B, α₁^B) ≤ |cos t| < 1`. -/
theorem twoBases_not_broadcastable {t φ : ℝ} (ht0 : 0 < t) (htπ : t < Real.pi) :
    ¬ Broadcastable (twoBases t φ) := by
  rintro ⟨A, B, E, _, _, _, _, _, _, S, hS⟩
  set F := S.iso
  have hF : IsIsometry F := S.isometry
  -- the regrouped output vectors
  set a₀ := regroup (F *ᵥ (Pi.single 0 1 : Fin 2 → ℂ))
  set a₁ := regroup (F *ᵥ (Pi.single 1 1 : Fin 2 → ℂ))
  have hunit : ∀ v : Fin 2 → ℂ, star v ⬝ᵥ v = 1 →
      star (regroup (F *ᵥ v)) ⬝ᵥ regroup (F *ᵥ v) = 1 := fun v hv => by
    rw [star_regroup_dot, star_mulVec_dot_of_isometry hF, hv]
  have hsingle : ∀ i : Fin 2, star (Pi.single i 1 : Fin 2 → ℂ) ⬝ᵥ Pi.single i 1 = 1 := by
    intro i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]
  have hn : regroup (F *ᵥ nVec t φ) = (Real.cos (t / 2) : ℂ) • a₀ +
      ((Real.sin (t / 2) : ℂ) * Complex.exp (φ * Complex.I)) • a₁ := by
    rw [nVec, mulVec_add, mulVec_smul, mulVec_smul, regroup_add, regroup_smul, regroup_smul]
  have hp : regroup (F *ᵥ nPerpVec t φ) = (Real.cos ((t - Real.pi) / 2) : ℂ) • a₀ +
      ((Real.sin ((t - Real.pi) / 2) : ℂ) * Complex.exp (φ * Complex.I)) • a₁ := by
    rw [nPerpVec, mulVec_add, mulVec_smul, mulVec_smul, regroup_add, regroup_smul,
      regroup_smul]
  have hnu : star (nVec t φ) ⬝ᵥ nVec t φ = 1 := unit_comb (t / 2) φ
  have hpu : star (nPerpVec t φ) ⬝ᵥ nPerpVec t φ = 1 := unit_comb ((t - Real.pi) / 2) φ
  -- Alice's readout of `{|0⟩, |1⟩}`
  set P₀ := (S.alice 0).effect 0
  set P₁ := (S.alice 0).effect 1
  have hP : P₀ + P₁ = 1 := by
    have := (S.alice 0).normalized; rwa [Fin.sum_univ_two] at this
  have hPk : P₀ ⊗ₖ (1 : Matrix E E ℂ) + P₁ ⊗ₖ (1 : Matrix E E ℂ) = 1 := by
    rw [← add_kronecker, hP, one_kronecker_one]
  have hpsd0 : (P₀ ⊗ₖ (1 : Matrix E E ℂ)).PosSemidef :=
    ((S.alice 0).positive 0).kronecker PosSemidef.one
  have hpsd1 : (P₁ ⊗ₖ (1 : Matrix E E ℂ)).PosSemidef :=
    ((S.alice 0).positive 1).kronecker PosSemidef.one
  have hA : ∀ i : Fin 2, trace (((S.alice 0).effect i ⊗ₖ (1 : Matrix E E ℂ)) *
      margX (regroup (F *ᵥ (Pi.single i 1 : Fin 2 → ℂ)))
        (regroup (F *ᵥ (Pi.single i 1 : Fin 2 → ℂ)))) = 1 := by
    intro i
    have h := (hS 0 i).1
    simp only [QStrategy.probA, twoBases, twoBasesVec] at h
    rw [trace_mul_ptraceB_channelOf_pureState] at h
    exact_mod_cast trace_eq_of_re (((S.alice 0).positive i).kronecker PosSemidef.one)
      (margX_psd _) h
  have htr : ∀ v : Fin 2 → ℂ, star v ⬝ᵥ v = 1 →
      trace (margX (regroup (F *ᵥ v)) (regroup (F *ᵥ v))) = 1 := fun v hv => by
    rw [trace_margX, hunit v hv]
  have hF0 : rootFidelity (margX a₀ a₀) (margX a₁ a₁) = 0 := by
    refine rootFidelity_eq_zero hpsd1 ?_ (margX_psd _) (margX_psd _) ?_ ?_
    · rw [← hPk, add_sub_cancel_right]; exact hpsd0
    · have h0 := hA 0
      have : trace ((P₀ ⊗ₖ (1 : Matrix E E ℂ) + P₁ ⊗ₖ (1 : Matrix E E ℂ)) * margX a₀ a₀) = 1 := by
        rw [hPk, Matrix.one_mul]; exact htr _ (hsingle 0)
      rw [Matrix.add_mul, trace_add, h0] at this
      linear_combination this
    · rw [← hPk, add_sub_cancel_right]
      have h1 := hA 1
      have : trace ((P₀ ⊗ₖ (1 : Matrix E E ℂ) + P₁ ⊗ₖ (1 : Matrix E E ℂ)) * margX a₁ a₁) = 1 := by
        rw [hPk, Matrix.one_mul]; exact htr _ (hsingle 1)
      rw [Matrix.add_mul, trace_add, h1] at this
      linear_combination this
  -- Bob's readout of `{|n̂⟩, |-n̂⟩}`
  set Q₀ := (S.bob 1).effect 0
  set Q₁ := (S.bob 1).effect 1
  have hQ : 1 - Q₀ = Q₁ := by
    have := (S.bob 1).normalized; rw [Fin.sum_univ_two] at this; rw [← this]; abel
  have hB : ∀ (i : Fin 2) (v : Fin 2 → ℂ), twoBasesVec t φ 1 i = v →
      trace ((S.bob 1).effect i * margY (regroup (F *ᵥ v)) (regroup (F *ᵥ v))) = 1 := by
    intro i v hv
    have h := (hS 1 i).2
    simp only [QStrategy.probB, twoBases, hv] at h
    rw [ptraceA_channelOf_pureState] at h
    exact_mod_cast trace_eq_of_re ((S.bob 1).positive i) (margY_psd _) h
  have hD1 : 1 ≤ traceDist (margY (regroup (F *ᵥ nVec t φ)) (regroup (F *ᵥ nVec t φ)))
      (margY (regroup (F *ᵥ nPerpVec t φ)) (regroup (F *ᵥ nPerpVec t φ))) := by
    refine one_le_traceDist ((S.bob 1).positive 0) (by rw [hQ]; exact (S.bob 1).positive 1)
      ?_ ?_ (hB 0 _ rfl) (by rw [hQ]; exact hB 1 _ rfl)
    · rw [trace_margY, hunit _ hnu]
    · rw [trace_margY, hunit _ hpu]
  -- the uncertainty relation
  have hUR := uncertainty_relation a₀ a₁ t (t - Real.pi) φ φ
  rw [← hn, ← hp, hF0, mul_zero, zero_add, Real.cos_sub_pi] at hUR
  have hD0 : traceDist (margY a₀ a₀) (margY a₁ a₁) ≤ 1 :=
    traceDist_le_one (margY_psd _) (margY_psd _)
      (by rw [trace_margY, hunit _ (hsingle 0)]) (by rw [trace_margY, hunit _ (hsingle 1)])
  have hcos : |(Real.cos t - -Real.cos t) / 2| < 1 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
    have h1 := Real.sin_sq_add_cos_sq t
    rw [show (Real.cos t - -Real.cos t) / 2 = Real.cos t by ring, abs_lt]
    constructor <;> nlinarith
  have hnn : 0 ≤ traceDist (margY a₀ a₀) (margY a₁ a₁) :=
    div_nonneg (traceNorm_nonneg _) zero_le_two
  nlinarith [abs_nonneg ((Real.cos t - -Real.cos t) / 2)]

end NLQC.Papers.GeorgeOrthogonalityBroadcasting
