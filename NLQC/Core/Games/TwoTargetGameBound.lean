module

public import NLQC.Core.Games.DecoderScore

@[expose] public section

/-!
# Two-target game bounds for optimized decoder scores
-/

namespace NLQC.Core.DecoderScore

open Matrix NLQC NLQC.Math NLQC.Core.Broadcast
open scoped ComplexOrder

variable {ι D : Type} [Fintype ι] [DecidableEq ι]

/-- **A two-target game bound** `b`: the families `s false`, `s true` are decoder tests and for
every density matrix the mean of the two optimized scores is at most `b`. -/
structure IsTwoTargetGameBound (s : Bool → D → Matrix ι ι ℂ → ℝ) (b : ℝ) : Prop where
  isDecoderTest : ∀ z, IsDecoderTest (s z)
  optScore_mean_le : ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → trace ρ = 1 →
    (optScore (s false) ρ + optScore (s true) ρ) / 2 ≤ b

namespace IsTwoTargetGameBound

variable {s : Bool → D → Matrix ι ι ℂ → ℝ} {b : ℝ}

/-- **Decoders are optimized independently**: a bound for every density matrix and every pair
of decoders `(d₀, d₁)` is a bound for the optimized scores. -/
theorem of_forall (hs : ∀ z, IsDecoderTest (s z)) (hb : 0 ≤ b)
    (h : ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → trace ρ = 1 → ∀ d₀ d₁ : D,
      (s false d₀ ρ + s true d₁ ρ) / 2 ≤ b) :
    IsTwoTargetGameBound s b := by
  refine ⟨hs, fun ρ hρ hρ1 => ?_⟩
  have key := sum_optScore_le (Z := Bool) (s := s) (ρ := ρ) (c := 2 * b) (by linarith)
    fun g => by
      rw [Fintype.sum_bool]
      linarith [h ρ hρ hρ1 (g false) (g true)]
  rw [Fintype.sum_bool] at key
  linarith

/-- The bound for each pair of decoders. -/
theorem mean_le (h : IsTwoTargetGameBound s b) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) (d₀ d₁ : D) : (s false d₀ ρ + s true d₁ ρ) / 2 ≤ b := by
  have h0 := (h.isDecoderTest false).le_optScore d₀ ρ
  have h1 := (h.isDecoderTest true).le_optScore d₁ ρ
  linarith [h.optScore_mean_le ρ hρ hρ1]

/-- A larger constant is again a bound. -/
theorem mono (h : IsTwoTargetGameBound s b) {b' : ℝ} (hb : b ≤ b') :
    IsTwoTargetGameBound s b' :=
  ⟨h.isDecoderTest, fun ρ hρ hρ1 => (h.optScore_mean_le ρ hρ hρ1).trans hb⟩

theorem optScore_mem_Icc (h : IsTwoTargetGameBound s b) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) (z : Bool) :
    optScore (s z) ρ ∈ Set.Icc (0 : ℝ) 1 :=
  (h.isDecoderTest z).optScore_mem_Icc hρ hρ1

/-- A game bound is at least the mean score of any state (so `0 ≤ b` when states exist). -/
theorem nonneg (h : IsTwoTargetGameBound s b) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) : 0 ≤ b := by
  have h0 := (h.optScore_mem_Icc hρ hρ1 false).1
  have h1 := (h.optScore_mem_Icc hρ hρ1 true).1
  linarith [h.optScore_mean_le ρ hρ hρ1]

/-- **Each optimized score is 1-Lipschitz in the trace distance** `D(ρ, σ) = ‖ρ - σ‖₁ / 2`. -/
theorem abs_optScore_sub_le_traceDist (h : IsTwoTargetGameBound s b) (z : Bool)
    {ρ σ : Matrix ι ι ℂ} (htr : trace ρ = trace σ) :
    |optScore (s z) ρ - optScore (s z) σ| ≤ traceDist ρ σ :=
  (h.isDecoderTest z).abs_optScore_sub_le_traceDist htr

/-- The same bound written with the **half** trace norm. -/
theorem abs_optScore_sub_le_half_traceNorm (h : IsTwoTargetGameBound s b) (z : Bool)
    {ρ σ : Matrix ι ι ℂ} (htr : trace ρ = trace σ) :
    |optScore (s z) ρ - optScore (s z) σ| ≤ traceNorm (ρ - σ) / 2 :=
  h.abs_optScore_sub_le_traceDist z htr

/-- **Full-norm conversion**: `‖ρ - σ‖₁ ≤ ε` changes each optimized score by at most `ε / 2`. -/
theorem abs_optScore_sub_le_of_traceNorm_le (h : IsTwoTargetGameBound s b) (z : Bool)
    {ρ σ : Matrix ι ι ℂ} (htr : trace ρ = trace σ) {ε : ℝ} (hε : traceNorm (ρ - σ) ≤ ε) :
    |optScore (s z) ρ - optScore (s z) σ| ≤ ε / 2 :=
  (h.abs_optScore_sub_le_half_traceNorm z htr).trans (by linarith)

/-- **Every decoder test is 1-Lipschitz in the trace distance.** -/
theorem abs_sub_le_traceDist (h : IsTwoTargetGameBound s b) (z : Bool) (d : D)
    {ρ σ : Matrix ι ι ℂ} (htr : trace ρ = trace σ) :
    |s z d ρ - s z d σ| ≤ traceDist ρ σ := by
  obtain ⟨E, hE, hs⟩ := h.isDecoderTest z d
  rw [hs, hs]
  exact abs_effectScore_sub_le_traceDist hE htr

/-! ### Score tables -/

variable {I : Type}

/-- The optimized score table `a i z = s_z(ρ i)` of a family of pre-decoding states. -/
noncomputable def scoreTable (s : Bool → D → Matrix ι ι ℂ → ℝ) (ρ : I → Matrix ι ι ℂ) :
    I → Bool → ℝ :=
  fun i z => optScore (s z) (ρ i)

theorem scoreTable_mem_Icc (h : IsTwoTargetGameBound s b) {ρ : I → Matrix ι ι ℂ}
    (hρ : ∀ i, (ρ i).PosSemidef) (hρ1 : ∀ i, trace (ρ i) = 1) (i : I) (z : Bool) :
    scoreTable s ρ i z ∈ Set.Icc (0 : ℝ) 1 :=
  h.optScore_mem_Icc (hρ i) (hρ1 i) z

theorem scoreTable_mean_le (h : IsTwoTargetGameBound s b) {ρ : I → Matrix ι ι ℂ}
    (hρ : ∀ i, (ρ i).PosSemidef) (hρ1 : ∀ i, trace (ρ i) = 1) (i : I) :
    (scoreTable s ρ i false + scoreTable s ρ i true) / 2 ≤ b :=
  h.optScore_mean_le (ρ i) (hρ i) (hρ1 i)

/-- Every decoder's success is dominated by the table entry. -/
theorem le_scoreTable (h : IsTwoTargetGameBound s b) (ρ : I → Matrix ι ι ℂ) (i : I) (z : Bool)
    (d : D) : s z d (ρ i) ≤ scoreTable s ρ i z :=
  (h.isDecoderTest z).le_optScore d (ρ i)

end IsTwoTargetGameBound

end NLQC.Core.DecoderScore
