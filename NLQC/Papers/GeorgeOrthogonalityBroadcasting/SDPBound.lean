module

public import NLQC.Core.Games.QPVPrograms
public import NLQC.Papers.GeorgeOrthogonalityBroadcasting.DiscriminationBounds
public import NLQC.Core.Protocols.LOSCCSimulation

@[expose] public section

/-!
# The guessing-probability program `prop:SDP-version-of-Thm-4`
-/

namespace NLQC.Papers.GeorgeOrthogonalityBroadcasting

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core NLQC.Core.Broadcast
open scoped ComplexOrder Real

variable {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- **`prop:SDP-version-of-Thm-4`, corrected**: for `|ψ₀⟩, |ψ₁⟩` with probability `p/2` and
`|ψ_θ⟩, |ψ_ω⟩` with probability `(1 - p)/2`, `Pr_LOSQC[S] ≤ M` whenever every feasible `(r, s)`
has `min(f(r), f(s)) - 1/2 ≤ M`. -/
theorem SDP_version_of_Thm_4 {a₀ a₁ a₂ a₃ : ιA → ℂ}
    (ha₀ : star a₀ ⬝ᵥ a₀ = 1) (ha₁ : star a₁ ⬝ᵥ a₁ = 1) (ha₂ : star a₂ ⬝ᵥ a₂ = 1)
    (ha₃ : star a₃ ⬝ᵥ a₃ = 1) {b₀ b₁ : ιB → ℂ}
    (hb₀ : star b₀ ⬝ᵥ b₀ = 1) (hb₁ : star b₁ ⬝ᵥ b₁ = 1) {θ ω φ φ' : ℝ}
    (hθ : star (bloch b₀ b₁ θ φ) ⬝ᵥ bloch b₀ b₁ θ φ = 1)
    (hω : star (bloch b₀ b₁ ω φ') ⬝ᵥ bloch b₀ b₁ ω φ' = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {M : ℝ} (hM : ∀ r s, SdpFeasible ‖zOne θ ω φ φ'‖ |zTwo θ ω| r s →
      min (sdpF p (pgPure a₀ a₁) (pgPure a₂ a₃) r) (sdpF p (pgPure a₀ a₁) (pgPure a₂ a₃) s) -
        1 / 2 ≤ M) :
    losqcValue ![p / 2, p / 2, (1 - p) / 2, (1 - p) / 2] ![a₀, a₁, a₂, a₃]
      ![b₀, b₁, bloch b₀ b₁ θ φ, bloch b₀ b₁ ω φ'] ≤ M :=
  losqcValue_le_sdp ha₀ ha₁ ha₂ ha₃ hb₀ hb₁ hθ hω hp0 hp1 hM

theorem pgPure_qket_self (i : Fin 2) : pgPure (qket i) (qket i) = 1 / 2 := by
  rw [pgPure, star_qket_dot_self]; norm_num

/-- The uniform BB84 ensemble `{|0⟩|0⟩, |0⟩|1⟩, |1⟩|+⟩, |1⟩|-⟩}` in the form of the
proposition. -/
theorem bb84_ensemble_eq :
    (![1 / 2 / 2, 1 / 2 / 2, (1 - 1 / 2) / 2, (1 - 1 / 2) / 2] : Fin 4 → ℝ) = (fun _ => 1 / 4) ∧
      (![qket 0, qket 0, qket 1, qket 1] : Fin 4 → Fin 2 → ℂ) = (fun k => qket (bbCls k)) ∧
      (![qket 0, qket 1, bloch (qket 0) (qket 1) (π / 2) 0,
        bloch (qket 0) (qket 1) (π / 2 - π) 0] : Fin 4 → Fin 2 → ℂ) = bbTheta (π / 2) 0 := by
  refine ⟨?_, ?_, rfl⟩ <;> funext k <;> fin_cases k <;> norm_num [bbCls]

/-- **`Pr_LOSQC` of uniform BB84 is `cos²(π/8)`**: the corrected program bounds it by
`(2 + √2)/4`, and the Breidbart strategy attains it. -/
theorem BB84_losqcValue :
    losqcValue (fun _ => 1 / 4) (fun k => qket (bbCls k)) (bbTheta (π / 2) 0) =
      (2 + √2) / 4 := by
  obtain ⟨e1, e2, e3⟩ := bb84_ensemble_eq
  refine le_antisymm ?_ ?_
  · rw [← e1, ← e2, ← e3]
    refine SDP_version_of_Thm_4 (star_qket_dot_self 0) (star_qket_dot_self 0)
      (star_qket_dot_self 1) (star_qket_dot_self 1) (star_qket_dot_self 0)
      (star_qket_dot_self 1) (star_bloch_qket_dot _ _) (star_bloch_qket_dot _ _)
      (by norm_num) (by norm_num) fun r s h => ?_
    rw [pgPure_qket_self, pgPure_qket_self]
    rw [norm_zOne_bb, zTwo_bb, Real.sin_pi_div_two, Real.cos_pi_div_two, abs_one,
      abs_zero] at h
    exact sdp_bb84_le h
  · have hb : ∀ k, star (bbTheta (π / 2) 0 k) ⬝ᵥ bbTheta (π / 2) 0 k = 1 := by
      intro k
      fin_cases k
      · exact star_qket_dot_self 0
      · exact star_qket_dot_self 1
      · exact star_bloch_qket_dot _ _
      · exact star_bloch_qket_dot _ _
    have := le_losqcValue (p := fun _ => 1 / 4) (a := fun k => qket (bbCls k))
      (b := bbTheta (π / 2) 0) (fun _ => by norm_num) (fun k => star_qket_dot_self _) hb
      (quantumLOSQC (realPOVM (breidbart _ _) (breidbart_complete cos_sin_pi_div_eight.1))
        bbDec)
    simp only [LOSQC_BB84_tight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith

/-- **`prop:SDP-version-of-Thm-4` as printed is false**: on uniform BB84 the printed program
(objective `min(f(r), f(s)) - 1`) has value at most `1/2 < cos²(π/8) = Pr_LOSQC`. -/
theorem not_SDP_version_source :
    sdpValueSource (1 / 2) (pgPure (qket 0) (qket 0)) (pgPure (qket 1) (qket 1))
        ‖zOne (π / 2) (π / 2 - π) 0 0‖ |zTwo (π / 2) (π / 2 - π)| <
      losqcValue (fun _ => 1 / 4) (fun k => qket (bbCls k)) (bbTheta (π / 2) 0) := by
  rw [BB84_losqcValue, pgPure_qket_self, pgPure_qket_self]
  have hle : sdpValueSource (1 / 2) (1 / 2) (1 / 2)
      ‖zOne (π / 2) (π / 2 - π) 0 0‖ |zTwo (π / 2) (π / 2 - π)| ≤ 1 / 2 := by
    refine Real.sSup_le ?_ (by norm_num)
    rintro _ ⟨r, s, ⟨-, hr0, -, hr1, -, -, -, -, -, -⟩, rfl⟩
    have := min_le_left (sdpF (1 / 2) (1 / 2) (1 / 2) r) (sdpF (1 / 2) (1 / 2) (1 / 2) s)
    simp only [sdpF] at this ⊢
    linarith
  have : 0 < √2 := by positivity
  linarith

theorem pgPure_le_one {ι : Type} [Fintype ι] (u v : ι → ℂ) : pgPure u v ≤ 1 := by
  unfold pgPure
  have : √(1 - ‖star u ⬝ᵥ v‖ ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [norm_nonneg (star u ⬝ᵥ v)]
  linarith

theorem pgPure_eq_one_iff {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    pgPure u v = 1 ↔ star u ⬝ᵥ v = 0 := by
  unfold pgPure
  constructor
  · intro h
    have h1 : √(1 - ‖star u ⬝ᵥ v‖ ^ 2) = 1 := by linarith
    rw [Real.sqrt_eq_one] at h1
    have : ‖star u ⬝ᵥ v‖ = 0 := by nlinarith [norm_nonneg (star u ⬝ᵥ v)]
    exact norm_eq_zero.mp this
  · intro h
    rw [h, norm_zero]; norm_num

omit [DecidableEq ιA] in
/-- **The unity claim of `prop:SDP-version-of-Thm-4`, corrected**: for `0 < p < 1` the printed
program has value `1` iff `⟨a₀|a₁⟩ = 0 = ⟨a₂|a₃⟩` and `|cos θ - cos ω| = 2`. -/
theorem SDP_unity (a₀ a₁ a₂ a₃ : ιA → ℂ) (θ ω φ φ' : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    sdpValueSource p (pgPure a₀ a₁) (pgPure a₂ a₃) ‖zOne θ ω φ φ'‖ |zTwo θ ω| = 1 ↔
      star a₀ ⬝ᵥ a₁ = 0 ∧ star a₂ ⬝ᵥ a₃ = 0 ∧ |Real.cos θ - Real.cos ω| = 2 := by
  have hz : |zTwo θ ω| ≤ 1 := by
    rw [zTwo, abs_le]
    constructor <;> nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ, Real.neg_one_le_cos ω,
      Real.cos_le_one ω]
  rw [sdpValueSource_eq_one_iff hp0 hp1 (pgPure_le_one _ _) (pgPure_le_one _ _) (norm_nonneg _)
    (abs_nonneg _) hz, pgPure_eq_one_iff, pgPure_eq_one_iff]
  have : |zTwo θ ω| = 1 ↔ |Real.cos θ - Real.cos ω| = 2 := by
    rw [zTwo, abs_div, abs_two]
    constructor <;> intro h <;> linarith [show (2 : ℝ) ≠ 0 by norm_num,
      div_mul_cancel₀ |Real.cos θ - Real.cos ω| (show (2 : ℝ) ≠ 0 by norm_num)]
  rw [this]

/-- **The source's unity condition `θ = ± arccos(1 + cos ω)` is neither necessary nor
sufficient**: `θ = 0`, `ω = π` gives `|cos θ - cos ω| = 2` while `arccos(1 + cos π) = π/2`, and
`θ = 0 = arccos(1 + cos(π/2))` has `|cos θ - cos(π/2)| = 1`. -/
theorem not_SDP_unity_source :
    (|Real.cos 0 - Real.cos π| = 2 ∧
      ¬ (0 = Real.arccos (1 + Real.cos π) ∨ 0 = -Real.arccos (1 + Real.cos π))) ∧
    (0 = Real.arccos (1 + Real.cos (π / 2)) ∧ |Real.cos 0 - Real.cos (π / 2)| ≠ 2) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Real.cos_zero, Real.cos_pi]; norm_num
  · rw [Real.cos_pi, show (1 : ℝ) + -1 = 0 by norm_num, Real.arccos_zero]
    have := Real.pi_pos
    rintro (h | h) <;> linarith
  · rw [Real.cos_pi_div_two, add_zero, Real.arccos_one]
  · rw [Real.cos_zero, Real.cos_pi_div_two]; norm_num

/-! ### `thm:Overlapping-BB84`, corrected -/

theorem obbBob_bloch :
    obbBob 2 = bloch (obbBob 0) (obbBob 1) (π / 2) 0 ∧
      obbBob 3 = bloch (obbBob 0) (obbBob 1) (-(π / 2)) 0 ∧
      obbBob 5 = bloch (obbBob 4) (obbBob 0) (π / 2) 0 ∧
      obbBob 6 = bloch (obbBob 4) (obbBob 0) (-(π / 2)) 0 := by
  have h : Real.cos (π / 2 / 2) = √2 / 2 ∧ Real.sin (π / 2 / 2) = √2 / 2 := by
    rw [show π / 2 / 2 = π / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact ⟨rfl, rfl⟩
  have h' : Real.cos (-(π / 2) / 2) = √2 / 2 ∧ Real.sin (-(π / 2) / 2) = -(√2 / 2) := by
    rw [show -(π / 2) / 2 = -(π / 4) by ring, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [obbBob, bloch, invSqrtTwo, h, h', inv_sqrt_two_eq]

theorem obbBob_orth : star (obbBob 0) ⬝ᵥ obbBob 1 = 0 ∧ star (obbBob 4) ⬝ᵥ obbBob 0 = 0 := by
  constructor <;> simp [obbBob, dotProduct, Fin.sum_univ_three]

theorem norm_zOne_pi_div_two : ‖zOne (π / 2) (-(π / 2)) 0 0‖ = 1 := by
  simp [zOne, Real.sin_neg]

theorem zTwo_pi_div_two : zTwo (π / 2) (-(π / 2)) = 0 := by simp [zTwo, Real.cos_neg]

/-- **`thm:Overlapping-BB84`, corrected**: the paper's method, with the pairwise step corrected,
gives `Pr_LOSQC[S_OBB] ≤ cos²(π/8) = (2 + √2)/4`. The printed bound `0.603554` is false
(`not_overlapping_BB84`: the standard-basis strategy already reaches `3/4`), so the strict
separation `Pr_LOSQC[S_OBB] < Pr_LOSQC[S_BB]` is not established. -/
theorem Overlapping_BB84_corrected :
    losqcValue obbPrior (fun k => (Pi.single (obbCls k) 1 : Fin 3 → ℂ)) obbBob ≤
      (2 + √2) / 4 := by
  obtain ⟨hb2, hb3, hb5, hb6⟩ := obbBob_bloch
  obtain ⟨o01, o40⟩ := obbBob_orth
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨A₀, B₁, B₀, A₁, _, _, _, _, _, _, _, _, S, rfl⟩
  have hu := obbBob_unit
  have ha : star (Pi.single 0 1 : Fin 3 → ℂ) ⬝ᵥ Pi.single 0 1 = 1 ∧
      star (Pi.single 1 1 : Fin 3 → ℂ) ⬝ᵥ Pi.single 1 1 = 1 ∧
      star (Pi.single 2 1 : Fin 3 → ℂ) ⬝ᵥ Pi.single 2 1 = 1 :=
    ⟨star_single_dot _, star_single_dot _, star_single_dot _⟩
  have hθ := fun b₀ b₁ θ (h0 : star b₀ ⬝ᵥ b₀ = 1) (h1 : star b₁ ⬝ᵥ b₁ = 1)
    (h01 : star b₀ ⬝ᵥ b₁ = 0) => star_bloch_dot (ι := Fin 3) h0 h1 h01 θ 0
  -- the pairwise bounds for both parties
  have A1 := S.margA_pair_le (k := 0) (j := 1) (by decide) ha.1 ha.1 (hu 0) (hu 1)
  have A2 := S.margA_pair_le (k := 2) (j := 3) (by decide) ha.2.1 ha.2.1
    (hθ _ _ (π / 2) (hu 0) (hu 1) o01) (hθ _ _ (-(π / 2)) (hu 0) (hu 1) o01)
  have A3 := S.margA_pair_le (k := 4) (j := 0) (by decide) ha.1 ha.1 (hu 4) (hu 0)
  have A4 := S.margA_pair_le (k := 5) (j := 6) (by decide) ha.2.2 ha.2.2
    (hθ _ _ (π / 2) (hu 4) (hu 0) o40) (hθ _ _ (-(π / 2)) (hu 4) (hu 0) o40)
  have B1 := S.margB_pair_le (k := 0) (j := 1) (by decide) ha.1 ha.1 (hu 0) (hu 1)
  have B2 := S.margB_pair_le (k := 2) (j := 3) (by decide) ha.2.1 ha.2.1
    (hθ _ _ (π / 2) (hu 0) (hu 1) o01) (hθ _ _ (-(π / 2)) (hu 0) (hu 1) o01)
  have B3 := S.margB_pair_le (k := 4) (j := 0) (by decide) ha.1 ha.1 (hu 4) (hu 0)
  have B4 := S.margB_pair_le (k := 5) (j := 6) (by decide) ha.2.2 ha.2.2
    (hθ _ _ (π / 2) (hu 4) (hu 0) o40) (hθ _ _ (-(π / 2)) (hu 4) (hu 0) o40)
  simp only [traceDist_self, add_zero] at A1 A2 A3 A4 B1 B2 B3 B4
  -- the uncertainty constraints
  obtain ⟨c1, c2⟩ := ur_constraints S.V_isometry (hu 0) (hu 1) (π / 2) (-(π / 2)) 0 0
  obtain ⟨c3, c4⟩ := ur_constraints S.V_isometry (hu 4) (hu 0) (π / 2) (-(π / 2)) 0 0
  rw [norm_zOne_pi_div_two, zTwo_pi_div_two, abs_zero, zero_mul, add_zero, one_mul]
    at c1 c2 c3 c4
  have hV : ∀ k, star (S.V *ᵥ obbBob k) ⬝ᵥ (S.V *ᵥ obbBob k) = 1 :=
    fun k => by rw [star_mulVec_dot_isometry S.V_isometry, hu]
  have dX : ∀ k j, 0 ≤ traceDist (margX (S.V *ᵥ obbBob k) (S.V *ᵥ obbBob k))
      (margX (S.V *ᵥ obbBob j) (S.V *ᵥ obbBob j)) ∧
      traceDist (margX (S.V *ᵥ obbBob k) (S.V *ᵥ obbBob k))
        (margX (S.V *ᵥ obbBob j) (S.V *ᵥ obbBob j)) ≤ 1 :=
    fun k j => ⟨div_nonneg (traceNorm_nonneg _) zero_le_two,
      traceDist_le_one (isDensity_margX (hV k)).1 (isDensity_margX (hV j)).1
        (isDensity_margX (hV k)).2 (isDensity_margX (hV j)).2⟩
  have dY : ∀ k j, 0 ≤ traceDist (margY (S.V *ᵥ obbBob k) (S.V *ᵥ obbBob k))
      (margY (S.V *ᵥ obbBob j) (S.V *ᵥ obbBob j)) ∧
      traceDist (margY (S.V *ᵥ obbBob k) (S.V *ᵥ obbBob k))
        (margY (S.V *ᵥ obbBob j) (S.V *ᵥ obbBob j)) ≤ 1 :=
    fun k j => ⟨div_nonneg (traceNorm_nonneg _) zero_le_two,
      traceDist_le_one (isDensity_margY (hV k)).1 (isDensity_margY (hV j)).1
        (isDensity_margY (hV k)).2 (isDensity_margY (hV j)).2⟩
  have q1 := add_sqrt_one_sub_sq_le (dX 0 1).1 (dX 0 1).2
  have q2 := add_sqrt_one_sub_sq_le (dY 0 1).1 (dY 0 1).2
  have q3 := add_sqrt_one_sub_sq_le (dX 4 0).1 (dX 4 0).2
  have q4 := add_sqrt_one_sub_sq_le (dY 4 0).1 (dY 4 0).2
  -- the success probability
  have pA := fun a b k => S.prob_le_margA (K := Fin 7) a b k
  have pB := fun a b k => S.prob_le_margB (K := Fin 7) a b k
  rw [Fin.sum_univ_seven]
  simp only [obbPrior, obbCls, Matrix.cons_val]
  rw [hb2, hb3, hb5, hb6]
  nlinarith [pA (Pi.single 0 1) (obbBob 0) 0, pA (Pi.single 0 1) (obbBob 1) 1,
    pA (Pi.single 1 1) (bloch (obbBob 0) (obbBob 1) (π / 2) 0) 2,
    pA (Pi.single 1 1) (bloch (obbBob 0) (obbBob 1) (-(π / 2)) 0) 3,
    pA (Pi.single 0 1) (obbBob 4) 4,
    pA (Pi.single 2 1) (bloch (obbBob 4) (obbBob 0) (π / 2) 0) 5,
    pA (Pi.single 2 1) (bloch (obbBob 4) (obbBob 0) (-(π / 2)) 0) 6,
    pB (Pi.single 0 1) (obbBob 0) 0, pB (Pi.single 0 1) (obbBob 1) 1,
    pB (Pi.single 1 1) (bloch (obbBob 0) (obbBob 1) (π / 2) 0) 2,
    pB (Pi.single 1 1) (bloch (obbBob 0) (obbBob 1) (-(π / 2)) 0) 3,
    pB (Pi.single 0 1) (obbBob 4) 4,
    pB (Pi.single 2 1) (bloch (obbBob 4) (obbBob 0) (π / 2) 0) 5,
    pB (Pi.single 2 1) (bloch (obbBob 4) (obbBob 0) (-(π / 2)) 0) 6]

/-! ### Error per state and `S_cq` -/

/-- **`Δ_LOSQC(S_BB) = (2 - √2)/16 < 0.03662`** (uniform prior), as stated after
`thm:Overlapping-BB84`. -/
theorem error_per_state_BB84 :
    (1 - losqcValue (fun _ => 1 / 4) (fun k => qket (bbCls k)) (bbTheta (π / 2) 0)) / 4 =
      (2 - √2) / 16 ∧ (2 - √2) / 16 < 0.03662 := by
  rw [BB84_losqcValue]
  refine ⟨by ring, ?_⟩
  have h : (1.4142 : ℝ) < √2 := by
    rw [show (1.4142 : ℝ) = √(1.4142 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **The claim `Δ_LOSQC(S_OBB) > 0.05663` is false**: `Δ_LOSQC(S_OBB) ≤ 1/28` since the
standard-basis strategy reaches `3/4`; in fact `Δ_LOSQC(S_OBB) < Δ_LOSQC(S_BB)`. -/
theorem error_per_state_OBB :
    (1 - losqcValue obbPrior (fun k => (Pi.single (obbCls k) 1 : Fin 3 → ℂ)) obbBob) / 7 ≤
        1 / 28 ∧ (1 : ℝ) / 28 < 0.05663 ∧
      (1 - losqcValue obbPrior (fun k => (Pi.single (obbCls k) 1 : Fin 3 → ℂ)) obbBob) / 7 <
        (1 - losqcValue (fun _ => 1 / 4) (fun k => qket (bbCls k)) (bbTheta (π / 2) 0)) / 4 := by
  have h := obb_losqcValue_ge
  have hBB := error_per_state_BB84.1
  have h2 : √2 < 1.4143 := by
    rw [show (1.4143 : ℝ) = √(1.4143 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by linarith, by norm_num, ?_⟩
  rw [hBB]
  linarith

/-- **`Pr_LOSQC[S_cq] ≥ Pr_LOSCC[S_cq] ≥ cos²(π/8)`** for every prior. -/
theorem cq_losqc_ge_loscc_ge {p : Fin 7 → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    Real.cos (π / 8) ^ 2 ≤
        losccValue p (fun k => (Pi.single (cqCls k) 1 : Fin 3 → ℂ)) cqBob ∧
      losccValue p (fun k => (Pi.single (cqCls k) 1 : Fin 3 → ℂ)) cqBob ≤
        losqcValue p (fun k => (Pi.single (cqCls k) 1 : Fin 3 → ℂ)) cqBob :=
  ⟨cq_losccValue_ge hp0 hp1,
    losccValue_le_losqcValue hp0 (fun _ => star_single_dot _) cqBob_unit⟩

end NLQC.Papers.GeorgeOrthogonalityBroadcasting
