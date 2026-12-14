module

public import NLQC.Core.Games.QPVBounds

@[expose] public section

/-!
# The guessing-probability program of `prop:SDP-version-of-Thm-4`
-/

namespace NLQC.Core.Broadcast

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math
open scoped ComplexOrder MatrixOrder Kronecker

/-! ### The program -/

/-- The optimal guessing probability `(1 + √(1 - |⟨u|v⟩|²))/2` of two equiprobable pure states. -/
noncomputable def pgPure {ι : Type} [Fintype ι] (u v : ι → ℂ) : ℝ :=
  (1 + √(1 - ‖star u ⬝ᵥ v‖ ^ 2)) / 2

/-- Feasibility in `eq:thm-4-sdp`: `r = (r₀, r₁)` are Alice's guessing probabilities for
`(β₀, β₁)` and `(β_θ, β_ω)`, `s` Bob's, constrained by `cor:guessing-probability-UR`. -/
def SdpFeasible (z₁ z₂ : ℝ) (r s : ℝ × ℝ) : Prop :=
  0 ≤ r.1 ∧ r.1 ≤ 1 ∧ 0 ≤ r.2 ∧ r.2 ≤ 1 ∧ 0 ≤ s.1 ∧ s.1 ≤ 1 ∧ 0 ≤ s.2 ∧ s.2 ≤ 1 ∧
    r.2 ≤ (z₁ * √(1 - (2 * s.1 - 1) ^ 2) + z₂ * (2 * r.1 - 1) + 1) / 2 ∧
    s.2 ≤ (z₁ * √(1 - (2 * r.1 - 1) ^ 2) + z₂ * (2 * s.1 - 1) + 1) / 2

/-- `f(p, S, x) = p (p_g(a₀, a₁) + x₀) + (1 - p)(p_g(a₂, a₃) + x₁)`. -/
def sdpF (p c₀₁ c₂₃ : ℝ) (x : ℝ × ℝ) : ℝ := p * (c₀₁ + x.1) + (1 - p) * (c₂₃ + x.2)

/-- The value of the program as printed (objective `min(f(r), f(s)) - 1`). -/
noncomputable def sdpValueSource (p c₀₁ c₂₃ z₁ z₂ : ℝ) : ℝ :=
  sSup {v | ∃ r s, SdpFeasible z₁ z₂ r s ∧ v = min (sdpF p c₀₁ c₂₃ r) (sdpF p c₀₁ c₂₃ s) - 1}

/-! ### The bound -/

section Bound

/-- **A pair identified by one POVM**: `Tr(E_k ρ) + Tr(E_j σ) ≤ 1 + D(ρ, σ)` for `j ≠ k`. -/
theorem re_trace_pair_le {Z K : Type} [Fintype Z] [DecidableEq Z] [Fintype K] [DecidableEq K]
    (E : FinitePOVM Z K) {k j : K} (hkj : k ≠ j) {ρ σ : Matrix Z Z ℂ} (hρ1 : trace ρ = 1)
    (hσ : σ.PosSemidef) (hσ1 : trace σ = 1) :
    (trace (E.effect k * ρ)).re + (trace (E.effect j * σ)).re ≤ 1 + traceDist ρ σ := by
  have hsum : (1 - (E.effect k + E.effect j)).PosSemidef := by
    have hmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨Ne.symm hkj, Finset.mem_univ j⟩
    have : 1 - (E.effect k + E.effect j) = ∑ l ∈ (Finset.univ.erase k).erase j, E.effect l := by
      rw [← E.normalized, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ _ hmem]
      abel
    rw [this]
    exact posSemidef_sum _ fun l _ => E.positive l
  have h0 := trace_mul_re_nonneg hsum hσ
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, trace_sub, trace_add, hσ1,
    Complex.sub_re, Complex.add_re, Complex.one_re] at h0
  have hD := re_trace_mul_sub_le (E.positive k) (one_sub_effect_psd E k) hρ1 hσ1
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at hD
  linarith

variable {ιA ιB A₀ B₁ B₀ A₁ K : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
  [DecidableEq ιB] [Fintype A₀] [DecidableEq A₀] [Fintype B₁] [DecidableEq B₁] [Fintype B₀]
  [DecidableEq B₀] [Fintype A₁] [DecidableEq A₁] [Fintype K]

omit [Fintype ιA] [DecidableEq ιA] [DecidableEq ιB] [Fintype B₀] [DecidableEq B₀] [Fintype A₁]
  [DecidableEq A₁] in
theorem mulVec_bloch (V : Matrix (B₀ × A₁) ιB ℂ) (b₀ b₁ : ιB → ℂ) (θ φ : ℝ) :
    V *ᵥ bloch b₀ b₁ θ φ =
      (Real.cos (θ / 2) : ℂ) • (V *ᵥ b₀) +
        ((Real.sin (θ / 2) : ℂ) * Complex.exp (φ * Complex.I)) • (V *ᵥ b₁) := by
  rw [bloch, mulVec_add, mulVec_smul, mulVec_smul]

omit [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] in
/-- The trace distance of the `A`-marginals of two unit vectors is at most
`2 p_g(u, v) - 1 = √(1 - |⟨u|v⟩|²)`. -/
theorem traceDist_margX_le_pgPure {u v : A₀ × B₁ → ℂ} (hu : star u ⬝ᵥ u = 1)
    (hv : star v ⬝ᵥ v = 1) : traceDist (margX u u) (margX v v) ≤ 2 * pgPure u v - 1 := by
  have := traceDist_le_of_le_rootFidelity (isDensity_margX hu).1 (isDensity_margX hv).1
    (isDensity_margX hu).2 (isDensity_margX hv).2 (norm_nonneg _)
    (norm_dot_le_rootFidelity_margX u v)
  unfold pgPure
  linarith

omit [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] in
theorem traceDist_margY_le_pgPure {u v : A₀ × B₁ → ℂ} (hu : star u ⬝ᵥ u = 1)
    (hv : star v ⬝ᵥ v = 1) : traceDist (margY u u) (margY v v) ≤ 2 * pgPure u v - 1 := by
  have := traceDist_le_of_le_rootFidelity (isDensity_margY hu).1 (isDensity_margY hv).1
    (isDensity_margY hu).2 (isDensity_margY hv).2 (norm_nonneg _)
    (norm_dot_le_rootFidelity_margY u v)
  unfold pgPure
  linarith

theorem pgPure_mulVec_isometry {n m : Type} [Fintype n] [Fintype m] [DecidableEq m]
    {F : Matrix n m ℂ} (hF : IsIsometry F) (u v : m → ℂ) :
    pgPure (F *ᵥ u) (F *ᵥ v) = pgPure u v := by
  rw [pgPure, pgPure, star_mulVec_dot_mulVec_isometry hF]

/-- **The uncertainty constraints for a broadcast**: with `v = V|b⟩`,
`D(v_θ^{A₁}, v_ω^{A₁}) ≤ |z₁| √(1 - D(v₀^{B₀}, v₁^{B₀})²) + |z₂| D(v₀^{A₁}, v₁^{A₁})`, and the
same with the parties exchanged. -/
theorem ur_constraints {V : Matrix (B₀ × A₁) ιB ℂ} (hV : IsIsometry V) {b₀ b₁ : ιB → ℂ}
    (hb₀ : star b₀ ⬝ᵥ b₀ = 1) (hb₁ : star b₁ ⬝ᵥ b₁ = 1) (θ ω φ φ' : ℝ) :
    traceDist (margY (V *ᵥ bloch b₀ b₁ θ φ) (V *ᵥ bloch b₀ b₁ θ φ))
        (margY (V *ᵥ bloch b₀ b₁ ω φ') (V *ᵥ bloch b₀ b₁ ω φ')) ≤
      ‖zOne θ ω φ φ'‖ * √(1 - traceDist (margX (V *ᵥ b₀) (V *ᵥ b₀))
          (margX (V *ᵥ b₁) (V *ᵥ b₁)) ^ 2) +
        |zTwo θ ω| * traceDist (margY (V *ᵥ b₀) (V *ᵥ b₀)) (margY (V *ᵥ b₁) (V *ᵥ b₁)) ∧
    traceDist (margX (V *ᵥ bloch b₀ b₁ θ φ) (V *ᵥ bloch b₀ b₁ θ φ))
        (margX (V *ᵥ bloch b₀ b₁ ω φ') (V *ᵥ bloch b₀ b₁ ω φ')) ≤
      ‖zOne θ ω φ φ'‖ * √(1 - traceDist (margY (V *ᵥ b₀) (V *ᵥ b₀))
          (margY (V *ᵥ b₁) (V *ᵥ b₁)) ^ 2) +
        |zTwo θ ω| * traceDist (margX (V *ᵥ b₀) (V *ᵥ b₀)) (margX (V *ᵥ b₁) (V *ᵥ b₁)) := by
  have hv₀ : star (V *ᵥ b₀) ⬝ᵥ (V *ᵥ b₀) = 1 := by rw [star_mulVec_dot_isometry hV, hb₀]
  have hv₁ : star (V *ᵥ b₁) ⬝ᵥ (V *ᵥ b₁) = 1 := by rw [star_mulVec_dot_isometry hV, hb₁]
  have hz := norm_nonneg (zOne θ ω φ φ')
  have hUR := uncertainty_relation (V *ᵥ b₀) (V *ᵥ b₁) θ ω φ φ'
  rw [← mulVec_bloch, ← mulVec_bloch] at hUR
  have hUR' := uncertainty_relation (swapV (V *ᵥ b₀)) (swapV (V *ᵥ b₁)) θ ω φ φ'
  rw [← swapV_mulVec_bloch, ← swapV_mulVec_bloch, margY_swapV, margY_swapV, margX_swapV,
    margX_swapV, margY_swapV, margY_swapV] at hUR'
  have hF := rootFidelity_le_sqrt (isDensity_margX hv₀).1 (isDensity_margX hv₁).1
    (isDensity_margX hv₀).2 (isDensity_margX hv₁).2
  have hF' := rootFidelity_le_sqrt (isDensity_margY hv₀).1 (isDensity_margY hv₁).1
    (isDensity_margY hv₀).2 (isDensity_margY hv₁).2
  exact ⟨hUR.trans (add_le_add (mul_le_mul_of_nonneg_left hF hz) le_rfl),
    hUR'.trans (add_le_add (mul_le_mul_of_nonneg_left hF' hz) le_rfl)⟩

/-- **Alice's pairwise bound**: for outcomes `k ≠ j`, Alice's marginal success on `|a⟩|b⟩` and
`|a'⟩|b'⟩` sums to at most `1 + D(x^{A₀}, x'^{A₀}) + D(v^{A₁}, v'^{A₁})` with `x = U|a⟩`,
`v = V|b⟩`. -/
theorem LOSQCStrategy.margA_pair_le (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) [DecidableEq K]
    {k j : K} (hkj : k ≠ j) {a a' : ιA → ℂ} {b b' : ιB → ℂ} (ha : star a ⬝ᵥ a = 1)
    (ha' : star a' ⬝ᵥ a' = 1) (hb : star b ⬝ᵥ b = 1) (hb' : star b' ⬝ᵥ b' = 1) :
    S.margA a b k + S.margA a' b' j ≤ 1 +
      traceDist (margX (S.U *ᵥ a) (S.U *ᵥ a)) (margX (S.U *ᵥ a') (S.U *ᵥ a')) +
      traceDist (margY (S.V *ᵥ b) (S.V *ᵥ b)) (margY (S.V *ᵥ b') (S.V *ᵥ b')) := by
  have hx := isDensity_margX (show star (S.U *ᵥ a) ⬝ᵥ (S.U *ᵥ a) = 1 by
    rw [star_mulVec_dot_isometry S.U_isometry, ha])
  have hx' := isDensity_margX (show star (S.U *ᵥ a') ⬝ᵥ (S.U *ᵥ a') = 1 by
    rw [star_mulVec_dot_isometry S.U_isometry, ha'])
  have hv := isDensity_margY (show star (S.V *ᵥ b) ⬝ᵥ (S.V *ᵥ b) = 1 by
    rw [star_mulVec_dot_isometry S.V_isometry, hb])
  have hv' := isDensity_margY (show star (S.V *ᵥ b') ⬝ᵥ (S.V *ᵥ b') = 1 by
    rw [star_mulVec_dot_isometry S.V_isometry, hb'])
  rw [S.margA_eq, S.margA_eq]
  refine (re_trace_pair_le S.alice hkj (by rw [trace_kronecker, hx.2, hv.2, one_mul])
    (hx'.1.kronecker hv'.1) (by rw [trace_kronecker, hx'.2, hv'.2, one_mul])).trans ?_
  have := traceDist_kronecker_le (ρ := margX (S.U *ᵥ a) (S.U *ᵥ a))
    (σ' := margY (S.V *ᵥ b') (S.V *ᵥ b')) hx'.1 hv.1 hx'.2 hv.2
  linarith

/-- **Bob's pairwise bound**. -/
theorem LOSQCStrategy.margB_pair_le (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) [DecidableEq K]
    {k j : K} (hkj : k ≠ j) {a a' : ιA → ℂ} {b b' : ιB → ℂ} (ha : star a ⬝ᵥ a = 1)
    (ha' : star a' ⬝ᵥ a' = 1) (hb : star b ⬝ᵥ b = 1) (hb' : star b' ⬝ᵥ b' = 1) :
    S.margB a b k + S.margB a' b' j ≤ 1 +
      traceDist (margX (S.V *ᵥ b) (S.V *ᵥ b)) (margX (S.V *ᵥ b') (S.V *ᵥ b')) +
      traceDist (margY (S.U *ᵥ a) (S.U *ᵥ a)) (margY (S.U *ᵥ a') (S.U *ᵥ a')) := by
  have hx := isDensity_margY (show star (S.U *ᵥ a) ⬝ᵥ (S.U *ᵥ a) = 1 by
    rw [star_mulVec_dot_isometry S.U_isometry, ha])
  have hx' := isDensity_margY (show star (S.U *ᵥ a') ⬝ᵥ (S.U *ᵥ a') = 1 by
    rw [star_mulVec_dot_isometry S.U_isometry, ha'])
  have hv := isDensity_margX (show star (S.V *ᵥ b) ⬝ᵥ (S.V *ᵥ b) = 1 by
    rw [star_mulVec_dot_isometry S.V_isometry, hb])
  have hv' := isDensity_margX (show star (S.V *ᵥ b') ⬝ᵥ (S.V *ᵥ b') = 1 by
    rw [star_mulVec_dot_isometry S.V_isometry, hb'])
  rw [S.margB_eq, S.margB_eq]
  refine (re_trace_pair_le S.bob hkj (by rw [trace_kronecker, hv.2, hx.2, one_mul])
    (hv'.1.kronecker hx'.1) (by rw [trace_kronecker, hv'.2, hx'.2, one_mul])).trans ?_
  have := traceDist_kronecker_le (ρ := margX (S.V *ᵥ b) (S.V *ᵥ b))
    (σ' := margY (S.U *ᵥ a') (S.U *ᵥ a')) hv'.1 hx.1 hv'.2 hx.2
  linarith

/-- **`prop:SDP-version-of-Thm-4`, corrected**: for the four states of `thm:discrimination-cond`
with prior `p/2, p/2, (1-p)/2, (1-p)/2`, every LOSQC strategy (outcomes `k₀ ≠ k₁`, `k₂ ≠ k₃`)
succeeds with probability at most `min(f(r), f(s)) - 1/2` for some feasible `(r, s)`. -/
theorem sdp_bound (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) [DecidableEq K]
    {k₀ k₁ k₂ k₃ : K} (h01 : k₀ ≠ k₁) (h23 : k₂ ≠ k₃) {a₀ a₁ a₂ a₃ : ιA → ℂ}
    (ha₀ : star a₀ ⬝ᵥ a₀ = 1) (ha₁ : star a₁ ⬝ᵥ a₁ = 1) (ha₂ : star a₂ ⬝ᵥ a₂ = 1)
    (ha₃ : star a₃ ⬝ᵥ a₃ = 1) {b₀ b₁ : ιB → ℂ}
    (hb₀ : star b₀ ⬝ᵥ b₀ = 1) (hb₁ : star b₁ ⬝ᵥ b₁ = 1) {θ ω φ φ' : ℝ}
    (hθ : star (bloch b₀ b₁ θ φ) ⬝ᵥ bloch b₀ b₁ θ φ = 1)
    (hω : star (bloch b₀ b₁ ω φ') ⬝ᵥ bloch b₀ b₁ ω φ' = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ r s, SdpFeasible ‖zOne θ ω φ φ'‖ |zTwo θ ω| r s ∧
      p / 2 * S.prob a₀ b₀ k₀ + p / 2 * S.prob a₁ b₁ k₁ +
          (1 - p) / 2 * S.prob a₂ (bloch b₀ b₁ θ φ) k₂ +
          (1 - p) / 2 * S.prob a₃ (bloch b₀ b₁ ω φ') k₃ ≤
        min (sdpF p (pgPure a₀ a₁) (pgPure a₂ a₃) r) (sdpF p (pgPure a₀ a₁) (pgPure a₂ a₃) s) -
          1 / 2 := by
  have hU : ∀ a : ιA → ℂ, star a ⬝ᵥ a = 1 → star (S.U *ᵥ a) ⬝ᵥ (S.U *ᵥ a) = 1 :=
    fun a ha => by rw [star_mulVec_dot_isometry S.U_isometry, ha]
  have hV : ∀ b : ιB → ℂ, star b ⬝ᵥ b = 1 → star (S.V *ᵥ b) ⬝ᵥ (S.V *ᵥ b) = 1 :=
    fun b hb => by rw [star_mulVec_dot_isometry S.V_isometry, hb]
  have hY : ∀ b b' : ιB → ℂ, star b ⬝ᵥ b = 1 → star b' ⬝ᵥ b' = 1 →
      0 ≤ traceDist (margY (S.V *ᵥ b) (S.V *ᵥ b)) (margY (S.V *ᵥ b') (S.V *ᵥ b')) ∧
        traceDist (margY (S.V *ᵥ b) (S.V *ᵥ b)) (margY (S.V *ᵥ b') (S.V *ᵥ b')) ≤ 1 :=
    fun b b' hb hb' => ⟨div_nonneg (traceNorm_nonneg _) zero_le_two,
      traceDist_le_one (isDensity_margY (hV b hb)).1 (isDensity_margY (hV b' hb')).1
        (isDensity_margY (hV b hb)).2 (isDensity_margY (hV b' hb')).2⟩
  have hX : ∀ b b' : ιB → ℂ, star b ⬝ᵥ b = 1 → star b' ⬝ᵥ b' = 1 →
      0 ≤ traceDist (margX (S.V *ᵥ b) (S.V *ᵥ b)) (margX (S.V *ᵥ b') (S.V *ᵥ b')) ∧
        traceDist (margX (S.V *ᵥ b) (S.V *ᵥ b)) (margX (S.V *ᵥ b') (S.V *ᵥ b')) ≤ 1 :=
    fun b b' hb hb' => ⟨div_nonneg (traceNorm_nonneg _) zero_le_two,
      traceDist_le_one (isDensity_margX (hV b hb)).1 (isDensity_margX (hV b' hb')).1
        (isDensity_margX (hV b hb)).2 (isDensity_margX (hV b' hb')).2⟩
  obtain ⟨hr0, hr0'⟩ := hY b₀ b₁ hb₀ hb₁
  obtain ⟨hr1, hr1'⟩ := hY _ _ hθ hω
  obtain ⟨hs0, hs0'⟩ := hX b₀ b₁ hb₀ hb₁
  obtain ⟨hs1, hs1'⟩ := hX _ _ hθ hω
  obtain ⟨c1, c2⟩ := ur_constraints S.V_isometry hb₀ hb₁ θ ω φ φ'
  -- Alice's and Bob's guessing probabilities for Bob's broadcast
  refine ⟨((1 + traceDist (margY (S.V *ᵥ b₀) (S.V *ᵥ b₀)) (margY (S.V *ᵥ b₁) (S.V *ᵥ b₁))) / 2,
      (1 + traceDist (margY (S.V *ᵥ bloch b₀ b₁ θ φ) (S.V *ᵥ bloch b₀ b₁ θ φ))
        (margY (S.V *ᵥ bloch b₀ b₁ ω φ') (S.V *ᵥ bloch b₀ b₁ ω φ'))) / 2),
    ((1 + traceDist (margX (S.V *ᵥ b₀) (S.V *ᵥ b₀)) (margX (S.V *ᵥ b₁) (S.V *ᵥ b₁))) / 2,
      (1 + traceDist (margX (S.V *ᵥ bloch b₀ b₁ θ φ) (S.V *ᵥ bloch b₀ b₁ θ φ))
        (margX (S.V *ᵥ bloch b₀ b₁ ω φ') (S.V *ᵥ bloch b₀ b₁ ω φ'))) / 2), ?_, ?_⟩
  · have e1 : ∀ t : ℝ, 2 * ((1 + t) / 2) - 1 = t := fun t => by ring
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, ?_, ?_⟩ <;> simp only [e1] <;> linarith
  · have hA01 := S.margA_pair_le h01 ha₀ ha₁ hb₀ hb₁
    have hA23 := S.margA_pair_le h23 ha₂ ha₃ hθ hω
    have hB01 := S.margB_pair_le h01 ha₀ ha₁ hb₀ hb₁
    have hB23 := S.margB_pair_le h23 ha₂ ha₃ hθ hω
    have cA01 := traceDist_margX_le_pgPure (hU _ ha₀) (hU _ ha₁)
    have cA23 := traceDist_margX_le_pgPure (hU _ ha₂) (hU _ ha₃)
    have cB01 := traceDist_margY_le_pgPure (hU _ ha₀) (hU _ ha₁)
    have cB23 := traceDist_margY_le_pgPure (hU _ ha₂) (hU _ ha₃)
    rw [pgPure_mulVec_isometry S.U_isometry] at cA01 cA23 cB01 cB23
    have pA := fun a b k => S.prob_le_margA (K := K) a b k
    have pB := fun a b k => S.prob_le_margB (K := K) a b k
    have hq : 0 ≤ 1 - p := by linarith
    rw [le_sub_iff_add_le]
    refine le_min ?_ ?_
    · simp only [sdpF]
      nlinarith [pA a₀ b₀ k₀, pA a₁ b₁ k₁, pA a₂ (bloch b₀ b₁ θ φ) k₂,
        pA a₃ (bloch b₀ b₁ ω φ') k₃, mul_le_mul_of_nonneg_left hA01 hp0,
        mul_le_mul_of_nonneg_left hA23 hq, mul_le_mul_of_nonneg_left cA01 hp0,
        mul_le_mul_of_nonneg_left cA23 hq]
    · simp only [sdpF]
      nlinarith [pB a₀ b₀ k₀, pB a₁ b₁ k₁, pB a₂ (bloch b₀ b₁ θ φ) k₂,
        pB a₃ (bloch b₀ b₁ ω φ') k₃, mul_le_mul_of_nonneg_left hB01 hp0,
        mul_le_mul_of_nonneg_left hB23 hq, mul_le_mul_of_nonneg_left cB01 hp0,
        mul_le_mul_of_nonneg_left cB23 hq]

theorem pgPure_nonneg {ι : Type} [Fintype ι] (u v : ι → ℂ) : 1 / 2 ≤ pgPure u v := by
  unfold pgPure; linarith [Real.sqrt_nonneg (1 - ‖star u ⬝ᵥ v‖ ^ 2)]

/-- **`prop:SDP-version-of-Thm-4`, corrected, for `Pr_LOSQC`**: if every feasible point has
`min(f(r), f(s)) - 1/2 ≤ M`, then `Pr_LOSQC[S] ≤ M`. -/
theorem losqcValue_le_sdp {a₀ a₁ a₂ a₃ : ιA → ℂ}
    (ha₀ : star a₀ ⬝ᵥ a₀ = 1) (ha₁ : star a₁ ⬝ᵥ a₁ = 1) (ha₂ : star a₂ ⬝ᵥ a₂ = 1)
    (ha₃ : star a₃ ⬝ᵥ a₃ = 1) {b₀ b₁ : ιB → ℂ}
    (hb₀ : star b₀ ⬝ᵥ b₀ = 1) (hb₁ : star b₁ ⬝ᵥ b₁ = 1) {θ ω φ φ' : ℝ}
    (hθ : star (bloch b₀ b₁ θ φ) ⬝ᵥ bloch b₀ b₁ θ φ = 1)
    (hω : star (bloch b₀ b₁ ω φ') ⬝ᵥ bloch b₀ b₁ ω φ' = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {M : ℝ} (hM : ∀ r s, SdpFeasible ‖zOne θ ω φ φ'‖ |zTwo θ ω| r s →
      min (sdpF p (pgPure a₀ a₁) (pgPure a₂ a₃) r) (sdpF p (pgPure a₀ a₁) (pgPure a₂ a₃) s) -
        1 / 2 ≤ M) :
    losqcValue ![p / 2, p / 2, (1 - p) / 2, (1 - p) / 2] ![a₀, a₁, a₂, a₃]
      ![b₀, b₁, bloch b₀ b₁ θ φ, bloch b₀ b₁ ω φ'] ≤ M := by
  have hz := norm_nonneg (zOne θ ω φ φ')
  have hhalf : SdpFeasible ‖zOne θ ω φ φ'‖ |zTwo θ ω| (1 / 2, 1 / 2) (1 / 2, 1 / 2) := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, ?_, ?_⟩ <;> norm_num <;> linarith
  have hM0 : 0 ≤ M := by
    have := hM _ _ hhalf
    simp only [sdpF, min_self] at this
    nlinarith [pgPure_nonneg a₀ a₁, pgPure_nonneg a₂ a₃]
  refine Real.sSup_le ?_ hM0
  rintro _ ⟨A₀, B₁, B₀, A₁, _, _, _, _, _, _, _, _, S, rfl⟩
  obtain ⟨r, s, hrs, hle⟩ := sdp_bound S (k₀ := 0) (k₁ := 1) (k₂ := 2) (k₃ := 3) (by decide)
    (by decide) ha₀ ha₁ ha₂ ha₃ hb₀ hb₁ hθ hω hp0 hp1
  refine le_trans (le_of_eq ?_) (hle.trans (hM r s hrs))
  simp [Fin.sum_univ_four]

end Bound

/-! ### Evaluating the program -/

section Values

theorem add_half_sqrt_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x + √(1 - (2 * x - 1) ^ 2) / 2 ≤ 1 / 2 + √2 / 2 := by
  have h0 : 0 ≤ 1 - (2 * x - 1) ^ 2 := by nlinarith
  set w := √(1 - (2 * x - 1) ^ 2)
  have hw : w ^ 2 = 1 - (2 * x - 1) ^ 2 := Real.sq_sqrt h0
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have h2 : (2 * x - 1 + w) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (2 * x - 1 - w)]
  have h3 : 2 * x - 1 + w ≤ √2 := by
    rw [show √2 = √(√2 ^ 2) by rw [Real.sqrt_sq (Real.sqrt_nonneg 2)]]
    rw [Real.sq_sqrt zero_le_two]
    by_cases h : 0 ≤ 2 * x - 1 + w
    · exact Real.le_sqrt_of_sq_le h2
    · linarith [Real.sqrt_nonneg 2]
  linarith

/-- **BB84 through the corrected program**: with `|z₁| = 1`, `z₂ = 0`, `p_g(a₀, a₁) =
p_g(a₂, a₃) = 1/2` and `p = 1/2`, every feasible point has objective at most `(2 + √2)/4`. -/
theorem sdp_bb84_le {r s : ℝ × ℝ} (h : SdpFeasible 1 0 r s) :
    min (sdpF (1 / 2) (1 / 2) (1 / 2) r) (sdpF (1 / 2) (1 / 2) (1 / 2) s) - 1 / 2 ≤
      (2 + √2) / 4 := by
  obtain ⟨hr0, hr0', -, -, hs0, hs0', -, -, hr1, hs1⟩ := h
  have a1 := add_half_sqrt_le hr0 hr0'
  have a2 := add_half_sqrt_le hs0 hs0'
  have : min (sdpF (1 / 2) (1 / 2) (1 / 2) r) (sdpF (1 / 2) (1 / 2) (1 / 2) s) ≤
      (sdpF (1 / 2) (1 / 2) (1 / 2) r + sdpF (1 / 2) (1 / 2) (1 / 2) s) / 2 := by
    rcases min_choice (sdpF (1 / 2) (1 / 2) (1 / 2) r) (sdpF (1 / 2) (1 / 2) (1 / 2) s) with
      h | h <;> rw [h]
    · linarith [min_le_right (sdpF (1 / 2) (1 / 2) (1 / 2) r) (sdpF (1 / 2) (1 / 2) (1 / 2) s),
        h ▸ min_le_right (sdpF (1 / 2) (1 / 2) (1 / 2) r) (sdpF (1 / 2) (1 / 2) (1 / 2) s)]
    · linarith [h ▸ min_le_left (sdpF (1 / 2) (1 / 2) (1 / 2) r) (sdpF (1 / 2) (1 / 2) (1 / 2) s)]
  simp only [sdpF] at this hr1 hs1 ⊢
  linarith

/-- The feasible set of the program is compact. -/
theorem isCompact_sdpFeasible (z₁ z₂ : ℝ) :
    IsCompact {x : (ℝ × ℝ) × (ℝ × ℝ) | SdpFeasible z₁ z₂ x.1 x.2} := by
  refine (isCompact_Icc (a := ((0, 0), (0, 0))) (b := ((1, 1), (1, 1)))).of_isClosed_subset ?_ ?_
  · have hc : ∀ f g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Continuous f → Continuous g →
        IsClosed {x | f x ≤ g x} := fun f g hf hg => isClosed_le hf hg
    simp only [SdpFeasible, Set.ofPred_and]
    have h : ∀ f g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Continuous f → Continuous g →
        ∀ t : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsClosed t → IsClosed ({x | f x ≤ g x} ∩ t) :=
      fun f g hf hg t ht => (hc f g hf hg).inter ht
    refine h _ _ (by fun_prop) (by fun_prop) _ <| h _ _ (by fun_prop) (by fun_prop) _ <|
      h _ _ (by fun_prop) (by fun_prop) _ <| h _ _ (by fun_prop) (by fun_prop) _ <|
      h _ _ (by fun_prop) (by fun_prop) _ <| h _ _ (by fun_prop) (by fun_prop) _ <|
      h _ _ (by fun_prop) (by fun_prop) _ <| h _ _ (by fun_prop) (by fun_prop) _ <|
      h _ _ (by fun_prop) (by fun_prop) _ <| hc _ _ (by fun_prop) (by fun_prop)
  · rintro ⟨⟨r₀, r₁⟩, ⟨s₀, s₁⟩⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩
    exact ⟨⟨⟨h1, h3⟩, ⟨h5, h7⟩⟩, ⟨⟨h2, h4⟩, ⟨h6, h8⟩⟩⟩

/-- **The unity claim of `prop:SDP-version-of-Thm-4`, for the program as printed**: for
`0 < p < 1`, `p_g`-constants in `[1/2, 1]`, `|z₁| ≥ 0` and `0 ≤ |z₂| ≤ 1`, the value is `1` iff
`c₀₁ = c₂₃ = 1` and `|z₂| = 1`. -/
theorem sdpValueSource_eq_one_iff {p c₀₁ c₂₃ z₁ z₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc₀₁ : c₀₁ ≤ 1) (hc₂₃ : c₂₃ ≤ 1) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) (hz₂' : z₂ ≤ 1) :
    sdpValueSource p c₀₁ c₂₃ z₁ z₂ = 1 ↔ c₀₁ = 1 ∧ c₂₃ = 1 ∧ z₂ = 1 := by
  set T := {v | ∃ r s, SdpFeasible z₁ z₂ r s ∧
    v = min (sdpF p c₀₁ c₂₃ r) (sdpF p c₀₁ c₂₃ s) - 1}
  have hub : ∀ v ∈ T, v ≤ 1 := by
    rintro _ ⟨r, s, ⟨-, hr0, -, hr1, -, -, -, -, -, -⟩, rfl⟩
    have := min_le_left (sdpF p c₀₁ c₂₃ r) (sdpF p c₀₁ c₂₃ s)
    simp only [sdpF] at this ⊢
    nlinarith
  have hT : T = (fun x : (ℝ × ℝ) × (ℝ × ℝ) =>
      min (sdpF p c₀₁ c₂₃ x.1) (sdpF p c₀₁ c₂₃ x.2) - 1) ''
        {x | SdpFeasible z₁ z₂ x.1 x.2} := by
    ext v
    constructor
    · rintro ⟨r, s, h, rfl⟩; exact ⟨(r, s), h, rfl⟩
    · rintro ⟨⟨r, s⟩, h, rfl⟩; exact ⟨r, s, h, rfl⟩
  have hne : T.Nonempty := ⟨_, (1 / 2, 1 / 2), (1 / 2, 1 / 2),
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num; linarith, by norm_num; linarith⟩, rfl⟩
  constructor
  · intro h1
    have hcpt : IsCompact T := by
      rw [hT]
      exact (isCompact_sdpFeasible z₁ z₂).image (by unfold sdpF; fun_prop)
    have hmem := hcpt.sSup_mem hne
    change sSup T = 1 at h1
    rw [h1] at hmem
    obtain ⟨r, s, ⟨hr0, hr0', hr1, hr1', hs0, hs0', hs1, hs1', hc, -⟩, he⟩ := hmem
    have hm := min_le_left (sdpF p c₀₁ c₂₃ r) (sdpF p c₀₁ c₂₃ s)
    have hm' := min_le_right (sdpF p c₀₁ c₂₃ r) (sdpF p c₀₁ c₂₃ s)
    simp only [sdpF] at hm hm' he
    have e1 : c₀₁ + r.1 = 2 := by nlinarith
    have e2 : c₂₃ + r.2 = 2 := by nlinarith
    have e3 : c₀₁ + s.1 = 2 := by nlinarith
    refine ⟨by linarith, by linarith, ?_⟩
    have hr1e : r.2 = 1 := by linarith
    have hs1e : s.1 = 1 := by linarith
    have hr0e : r.1 = 1 := by linarith
    rw [hr1e, hs1e, hr0e] at hc
    norm_num at hc
    linarith
  · rintro ⟨rfl, rfl, rfl⟩
    refine le_antisymm (csSup_le hne hub) (le_csSup ⟨1, hub⟩ ⟨(1, 1), (1, 1), ?_, ?_⟩)
    · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, ?_, ?_⟩ <;> norm_num
    · simp only [sdpF, min_self]; ring

theorem traceDist_self {X : Type} [Fintype X] [DecidableEq X] (ρ : Matrix X X ℂ) :
    traceDist ρ ρ = 0 := by
  rw [traceDist, sub_self, traceNorm_zero, zero_div]

theorem add_sqrt_one_sub_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t + √(1 - t ^ 2) ≤ √2 := by
  have h := add_half_sqrt_le (x := (1 + t) / 2) (by linarith) (by linarith)
  rw [show 2 * ((1 + t) / 2) - 1 = t by ring] at h
  linarith

end Values

end NLQC.Core.Broadcast
