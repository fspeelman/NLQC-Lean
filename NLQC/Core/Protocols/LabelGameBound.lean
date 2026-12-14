module

public import NLQC.Core.Games.DecoderScore

@[expose] public section

/-!
# Game bounds for finitely many targets
-/

namespace NLQC.Core.DecoderScore

open Matrix NLQC NLQC.Math NLQC.Core.Broadcast
open scoped ComplexOrder

variable {ι D Z : Type} [Fintype ι] [DecidableEq ι] [Fintype Z]

/-- **A game bound for finitely many labels**: every `s z` is a decoder test and the mean over
the labels of the optimized scores is at most `b` on every density matrix. -/
structure IsLabelGameBound (s : Z → D → Matrix ι ι ℂ → ℝ) (b : ℝ) : Prop where
  isDecoderTest : ∀ z, IsDecoderTest (s z)
  optScore_mean_le : ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → trace ρ = 1 →
    (∑ z, optScore (s z) ρ) / Fintype.card Z ≤ b

namespace IsLabelGameBound

variable {s : Z → D → Matrix ι ι ℂ → ℝ} {b : ℝ}

/-- **Decoders are optimized independently for each label.** -/
theorem of_forall (hs : ∀ z, IsDecoderTest (s z)) (hb : 0 ≤ b)
    (h : ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → trace ρ = 1 → ∀ g : Z → D,
      (∑ z, s z (g z) ρ) / Fintype.card Z ≤ b) :
    IsLabelGameBound s b := by
  refine ⟨hs, fun ρ hρ hρ1 => ?_⟩
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · simp [hb]
  have hN : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hN]
  exact sum_optScore_le (by positivity) fun g => by
    have := h ρ hρ hρ1 g
    rwa [div_le_iff₀ hN] at this

theorem optScore_mem_Icc (h : IsLabelGameBound s b) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) (z : Z) : optScore (s z) ρ ∈ Set.Icc (0 : ℝ) 1 :=
  (h.isDecoderTest z).optScore_mem_Icc hρ hρ1

/-- **Each optimized score is 1-Lipschitz in the trace distance.** -/
theorem abs_optScore_sub_le_traceDist (h : IsLabelGameBound s b) (z : Z) {ρ σ : Matrix ι ι ℂ}
    (htr : trace ρ = trace σ) : |optScore (s z) ρ - optScore (s z) σ| ≤ traceDist ρ σ :=
  (h.isDecoderTest z).abs_optScore_sub_le_traceDist htr

theorem mono (h : IsLabelGameBound s b) {b' : ℝ} (hb : b ≤ b') : IsLabelGameBound s b' :=
  ⟨h.isDecoderTest, fun ρ hρ hρ1 => (h.optScore_mean_le ρ hρ hρ1).trans hb⟩

/-- **Input-dependent decoders on a fixed state**: `Σ_i s_{f i}(d i, ρ) ≤ Σ_z n_z s_z(ρ)`. -/
theorem sum_le_counts (h : IsLabelGameBound s b) {I : Type} [Fintype I] [DecidableEq Z]
    (f : I → Z) (d : I → D) (ρ : Matrix ι ι ℂ) :
    ∑ i, s (f i) (d i) ρ ≤
      ∑ z, ((Finset.univ.filter fun i => f i = z).card : ℝ) * optScore (s z) ρ := by
  calc ∑ i, s (f i) (d i) ρ ≤ ∑ i, optScore (s (f i)) ρ :=
        Finset.sum_le_sum fun i _ => (h.isDecoderTest (f i)).le_optScore _ _
    _ = ∑ z, ∑ i ∈ Finset.univ.filter (fun i => f i = z), optScore (s (f i)) ρ :=
        (Finset.sum_fiberwise Finset.univ f _).symm
    _ = _ := Finset.sum_congr rfl fun z _ => by
        rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2],
          Finset.sum_const, nsmul_eq_mul]

/-- **Balanced label functions** (`lemma:w_FS`): if every label has `N/|Z|` preimages, every
fixed-state strategy has mean success `≤ b`. -/
theorem avg_le_of_balanced (h : IsLabelGameBound s b) {I : Type} [Fintype I] [DecidableEq Z]
    (f : I → Z) (hf : ∀ z, ((Finset.univ.filter fun i => f i = z).card : ℝ) =
      Fintype.card I / Fintype.card Z) (d : I → D) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) : (∑ i, s (f i) (d i) ρ) / Fintype.card I ≤ b := by
  have h1 := h.sum_le_counts f d ρ
  simp only [hf] at h1
  rw [← Finset.mul_sum] at h1
  have h2 := h.optScore_mean_le ρ hρ hρ1
  have hb : 0 ≤ b := le_trans (div_nonneg (Finset.sum_nonneg fun z _ =>
    (h.optScore_mem_Icc hρ hρ1 z).1) (Nat.cast_nonneg _)) h2
  rcases (Fintype.card I).eq_zero_or_pos with hI | hI
  · rw [hI]; simp [hb]
  have hIpos : (0 : ℝ) < Fintype.card I := by exact_mod_cast hI
  rw [div_le_iff₀ hIpos]
  calc ∑ i, s (f i) (d i) ρ ≤ Fintype.card I / Fintype.card Z * ∑ z, optScore (s z) ρ := h1
    _ = Fintype.card I * ((∑ z, optScore (s z) ρ) / Fintype.card Z) := by ring
    _ ≤ Fintype.card I * b := mul_le_mul_of_nonneg_left h2 hIpos.le
    _ = b * Fintype.card I := mul_comm _ _

/-- **Nearly balanced label functions** (`lem:bound w_psi for f in F`): if every
`|n_z/N - 1/|Z|| ≤ ε`, every fixed-state strategy has mean success `≤ b (1 + |Z| ε)`. -/
theorem avg_le_of_deviation (h : IsLabelGameBound s b) {I : Type} [Fintype I] [DecidableEq Z]
    [Nonempty I] (f : I → Z) {ε : ℝ}
    (hf : ∀ z, |((Finset.univ.filter fun i => f i = z).card : ℝ) / Fintype.card I -
      1 / Fintype.card Z| ≤ ε) (d : I → D) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) :
    (∑ i, s (f i) (d i) ρ) / Fintype.card I ≤ b * (1 + Fintype.card Z * ε) := by
  have hIpos : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have h1 := h.sum_le_counts f d ρ
  have h2 := h.optScore_mean_le ρ hρ hρ1
  have h0 : ∀ z, 0 ≤ optScore (s z) ρ := fun z => (h.optScore_mem_Icc hρ hρ1 z).1
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · have : (∑ i, s (f i) (d i) ρ) = 0 := by
      have := h1
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at this
      exact le_antisymm this (Finset.sum_nonneg fun i _ => by
        obtain ⟨E, hE, hs⟩ := h.isDecoderTest (f i) (d i)
        rw [hs]; exact effectScore_nonneg hE.1 hρ)
    rw [this, zero_div]
    exact (isEmpty_iff.mp hZ (f (Classical.arbitrary I))).elim
  have hZpos : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hpt : ∀ z, ((Finset.univ.filter fun i => f i = z).card : ℝ) / Fintype.card I *
      optScore (s z) ρ ≤ (1 / Fintype.card Z + ε) * optScore (s z) ρ := fun z =>
    mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hf z)).2]) (h0 z)
  have hsum : (∑ i, s (f i) (d i) ρ) / Fintype.card I ≤
      ∑ z, (1 / Fintype.card Z + ε) * optScore (s z) ρ := by
    rw [div_le_iff₀ hIpos]
    refine h1.trans (le_of_le_of_eq (b := ∑ z, ((1 / Fintype.card Z + ε) *
      optScore (s z) ρ) * Fintype.card I) (Finset.sum_le_sum fun z _ => ?_) ?_)
    · have := mul_le_mul_of_nonneg_right (hpt z) hIpos.le
      calc ((Finset.univ.filter fun i => f i = z).card : ℝ) * optScore (s z) ρ =
          ((Finset.univ.filter fun i => f i = z).card : ℝ) / Fintype.card I *
            optScore (s z) ρ * Fintype.card I := by field_simp
        _ ≤ _ := this
    · rw [Finset.sum_mul]
  refine hsum.trans (le_of_le_of_eq (b := (1 / Fintype.card Z + ε) * (Fintype.card Z * b))
    ?_ (by field_simp))
  rw [← Finset.mul_sum]
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hf (Classical.arbitrary Z))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rwa [div_le_iff₀ hZpos, mul_comm] at h2

/-- **Few good labels** (corrected `lem:number_z`): for every density matrix and `t > 0`, at most
`|Z| b / t` labels have optimized score at least `t`. No property of a label function is used. -/
theorem card_le_of_le_optScore (h : IsLabelGameBound s b) [DecidableEq Z] {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter fun z => t ≤ optScore (s z) ρ).card : ℝ) ≤ Fintype.card Z * b / t := by
  have h0 : ∀ z, 0 ≤ optScore (s z) ρ := fun z => (h.optScore_mem_Icc hρ hρ1 z).1
  have h2 := h.optScore_mean_le ρ hρ hρ1
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · simp
  have hZpos : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hZpos] at h2
  rw [le_div_iff₀ ht]
  calc ((Finset.univ.filter fun z => t ≤ optScore (s z) ρ).card : ℝ) * t
      = ∑ _z ∈ Finset.univ.filter (fun z => t ≤ optScore (s z) ρ), t := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ Finset.univ.filter (fun z => t ≤ optScore (s z) ρ), optScore (s z) ρ :=
        Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2
    _ ≤ ∑ z, optScore (s z) ρ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ => h0 z
    _ ≤ b * Fintype.card Z := h2
    _ = Fintype.card Z * b := mul_comm _ _

end IsLabelGameBound

end NLQC.Core.DecoderScore
