module

public import NLQC.Math.SpectralTetris
public import NLQC.Math.EqualRankProjections

@[expose] public section

/-!
# The spectral-tetris equal-rank projection certificate

For positive integers `K, L, M` with `2M ≤ KL` and `KL + 4M ≤ KM`
(`SpectralTetris.Admissible K L M`), the spectral-tetris colour classes
(`SpectralTetris.Admissible.proj`) form an actual certificate
`EqualRankProjections.spectralTetris : EqualRankProjections K L M`: real symmetric idempotents
on `ℝ^M` of trace `L` with `∑ₖ gₖ = (K L / M) I`. The equivalent ratio form
`2/K ≤ L/M ≤ 1 - 4/K` is `SpectralTetris.admissible_iff_ratio`.
-/

namespace NLQC.Math

/-- **`lem:frames`**: the spectral-tetris certificate of `K` real rank-`L` projections on
`ℝ^M` summing to `(K L / M) I`, for `0 < M`, `2M ≤ KL`, `KL + 4M ≤ KM`. -/
noncomputable def EqualRankProjections.spectralTetris {K L M : ℕ}
    (h : SpectralTetris.Admissible K L M) : EqualRankProjections K L M where
  g := h.proj
  transpose_eq := h.proj_transpose
  mul_self := h.proj_mul_self
  trace_eq := h.proj_trace
  sum_eq := h.sum_proj

theorem EqualRankProjections.spectralTetris_g {K L M : ℕ} (h : SpectralTetris.Admissible K L M) :
    (EqualRankProjections.spectralTetris h).g = h.proj := rfl

/-- The sufficient range of `lem:frames` in ratio form: `2/K ≤ L/M ≤ 1 - 4/K`. -/
theorem SpectralTetris.admissible_iff_ratio {K L M : ℕ} (hK : 0 < K) (hM : 0 < M) :
    SpectralTetris.Admissible K L M ↔
      (2 : ℝ) / K ≤ (L : ℝ) / M ∧ (L : ℝ) / M ≤ 1 - 4 / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  constructor
  · rintro ⟨-, h1, h2⟩
    have h1' : (2 * M : ℝ) ≤ K * L := by exact_mod_cast h1
    have h2' : (K * L + 4 * M : ℝ) ≤ K * M := by exact_mod_cast h2
    constructor
    · rw [div_le_div_iff₀ hK' hM']; linarith
    · rw [show (1 : ℝ) - 4 / K = (K - 4) / K by field_simp, div_le_div_iff₀ hM' hK']
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨hM, ?_, ?_⟩
    · rw [div_le_div_iff₀ hK' hM'] at h1
      exact_mod_cast (by linarith : (2 * M : ℝ) ≤ K * L)
    · rw [show (1 : ℝ) - 4 / K = (K - 4) / K by field_simp, div_le_div_iff₀ hM' hK'] at h2
      exact_mod_cast (by linarith : (K * L + 4 * M : ℝ) ≤ K * M)

end NLQC.Math
