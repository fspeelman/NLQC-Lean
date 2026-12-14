module

public import NLQC.Core.Workspace.CommittedParallelRandom
public import NLQC.Core.Workspace.CommittedParallelMixed
public import NLQC.Papers.EscolaFarrasSkoricSpeelman.NetCount
public import NLQC.Papers.EscolaFarrasSkoricSpeelman.Chernoff

@[expose] public section

/-!
# Escolà-Farràs–Škorić–Speelman: the committed parallel protocol (`thm:main`)
-/

namespace NLQC.Papers.EscolaFarrasSkoricSpeelman

open Matrix NLQC NLQC.Core NLQC.Core.BoundedWorkspace NLQC.Core.DecoderScore
  NLQC.Core.CommittedBB84 NLQC.Core.LabelInstrument Real
open scoped ComplexOrder

section Model

variable {X Y WA WB SA SB : Type} {KA MA : SA → Type} {KB MB : SB → Type} {m : ℕ}
  [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB] [∀ s, Fintype (KA s)]
  [∀ s, Fintype (MA s)] [∀ s, Fintype (KB s)] [∀ s, Fintype (MB s)] [∀ s, DecidableEq (KA s)]
  [∀ s, DecidableEq (MA s)] [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)]

/-- **`eq:isometry`** ([EFSS26]): the stacked Kraus operators `W_A^x = Σ_j |j⟩ ⊗ K_j^x` of a
committed attack form an isometry. -/
theorem eq_isometry (S : CommittedParallelStrategy X Y WA WB SA SB KA MA KB MB m) (x : X) :
    IsIsometry (S.krausStackA x) :=
  S.isIsometry_krausStackA x

/-- **`lem:strategy-form`** ([EFSS26, Lem. strategy-form]): for every `f`, every committed attack
with finitely many outcomes is matched or outperformed by a reweighted attack with record types
`Fin (|W_A|²)`, `Fin (|W_B|²)` (at most `d²` outcomes per local input), each outcome keeping the
commitment, split and final POVMs of an original outcome. -/
theorem lem_strategy_form [Fintype X] [Fintype Y]
    (S : CommittedParallelStrategy X Y WA WB SA SB KA MA KB MB m) (k : ℕ) (γ : ℝ)
    (f : X × Y → (Fin m → Bool)) :
    ∃ (gA : X → Fin (Fintype.card WA ^ 2) → S.JA) (gB : Y → Fin (Fintype.card WB ^ 2) → S.JB)
      (wA : X → Fin (Fintype.card WA ^ 2) → ℝ) (wB : Y → Fin (Fintype.card WB ^ 2) → ℝ)
      (hwA : ∀ x i, 0 ≤ wA x i) (hwB : ∀ y l, 0 ≤ wB y l)
      (hA : ∀ x, ∑ i, (wA x i : ℂ) • ((S.krausA x (gA x i))ᴴ * S.krausA x (gA x i)) = 1)
      (hB : ∀ y, ∑ l, (wB y l : ℂ) • ((S.krausB y (gB y l))ᴴ * S.krausB y (gB y l)) = 1),
      S.acceptProb k γ f ≤ (S.reweight gA gB wA wB hwA hwB hA hB).acceptProb k γ f :=
  S.exists_reweight_normalForm k γ f

/-- **`eq:acceptance-normal-form`**: `Pr[acc]` is the input average of
`Σ_{(j,l) ∈ 𝒟_{xy}} Tr(A_{C,f(x,y)}(P^{xyjl}, Q^{xyjl}) σ̃^{xy}_{jl})`. -/
theorem eq_acceptance_normal_form [Fintype X] [Fintype Y]
    (S : CommittedParallelStrategy X Y WA WB SA SB KA MA KB MB m) (k : ℕ) (γ : ℝ)
    (f : X × Y → (Fin m → Bool)) :
    S.acceptProb k γ f = inputAverage fun x y => ∑ j, ∑ l,
      committedTest m k γ (S.commitA x j) (S.commitB y l) (f (x, y))
        (S.povmA x y j l, S.povmB x y j l)
        (vecMulVec (S.branchVec x y j l) (star (S.branchVec x y j l))) :=
  S.acceptProb_eq k γ f

/-- **`eq:H`**: `H^S_{xy}(z) = Σ_{(j,l)} G_C(z, σ̃^{xy}_{jl})`, the final POVMs optimized
separately for every outcome pair. -/
theorem eq_H (S : CommittedParallelStrategy X Y WA WB SA SB KA MA KB MB m) (k : ℕ) (γ : ℝ)
    (x : X) (y : Y) (z : Fin m → Bool) :
    S.scoreH k γ x y z = ∑ j, ∑ l,
      optScore (committedTest m k γ (S.commitA x j) (S.commitB y l) z)
        (vecMulVec (S.branchVec x y j l) (star (S.branchVec x y j l))) :=
  S.scoreH_eq k γ x y z

/-- **`lem:continuation`** ([EFSS26, Lem. continuation]): `Pr_{𝒜,f}[acc] ≤ F_f(S)`. -/
theorem lem_continuation [Fintype X] [Fintype Y]
    (S : CommittedParallelStrategy X Y WA WB SA SB KA MA KB MB m) (k : ℕ) (γ : ℝ)
    (f : X × Y → (Fin m → Bool)) : S.acceptProb k γ f ≤ S.scoreF k γ f :=
  S.acceptProb_le_scoreF k γ f

/-- **`eq:mean`**: for `0 ≤ γ ≤ 1/2` and `λ_γ ≤ 1`, `0 ≤ H^S_{xy}(z) ≤ 1` and
`2^{-m} Σ_z H^S_{xy}(z) ≤ λ_γ^k = ε`. -/
theorem eq_mean (S : CommittedParallelStrategy X Y WA WB SA SB KA MA KB MB m) {k : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) (hlam : lambdaGamma γ ≤ 1) (x : X) (y : Y) :
    (∀ z, S.scoreH k γ x y z ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ z, S.scoreH k γ x y z) / 2 ^ m ≤ lambdaGamma γ ^ k := by
  unfold CommittedParallelStrategy.scoreH
  have hs := fun p => CommittedParallelStrategy.isLabelGameBound_committedGame (KA := KA)
    (MA := MA) (KB := KB) (MB := MB) (m := m) (k := k) hγ0 hγ hlam p
  refine ⟨fun z => labelNetScore_mem_Icc (fun p z => (hs p).isDecoderTest z)
    S.isLabelNetCentre_toNetDesc (x, y) z, ?_⟩
  have h := labelNetScore_mean_le hs S.isLabelNetCentre_toNetDesc (x, y)
  rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at h

end Model

/-- **`lem:monogamy`** ([EFSS26, Lem. monogamy], `eq:monogamy`), for every tested set `C`
(including `C = ∅`) and `0 ≤ γ ≤ 1/2`: for every positive semidefinite `σ̃` on the attackers'
final registers and the verifier's `m` qubits,
`2^{-m} Σ_z G_C(z, σ̃) ≤ λ_γ^{|C|} Tr σ̃`. -/
theorem lem_monogamy {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {m : ℕ}
    (C : Finset (Fin m)) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2)
    {σ : Matrix ((A × B) × (Fin m → Fin 2)) ((A × B) × (Fin m → Fin 2)) ℂ}
    (hσ : σ.PosSemidef) :
    (∑ z, optScore (commitTest (A := A) (B := B) m C γ z) σ) / 2 ^ m ≤
      lambdaGamma γ ^ C.card * (trace σ).re := by
  have h := ((isLabelGameBound_commitTest (A := A) (B := B) C hγ0).mono
    (card_errorPatterns_mul_beta_pow_le hγ0 hγ C.card)).optScore_mean_le_re_trace hσ
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

/-- **The sum form of `lem:monogamy`**: `Σ_z Tr(A_{C,z}(P^z, Q^z) ρ) ≤ 2^{m-|C|} |B_r|
(1 + 1/√2)^{|C|}` for every density matrix and all final POVMs chosen per basis string,
`r = ⌊γ|C|⌋` (TFKW on the tested qubits, the untested verifier qubits given to Alice). -/
theorem lem_monogamy_sum {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {m : ℕ} (C : Finset (Fin m)) {γ : ℝ} (hγ : 0 ≤ γ)
    {ρ : Matrix ((A × B) × (Fin m → Fin 2)) ((A × B) × (Fin m → Fin 2)) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (g : (Fin m → Bool) → BB84Game.ParallelDecoder A B m) :
    ∑ z, commitTest m C γ z (g z) ρ ≤
      2 ^ (m - C.card) * ((NLQC.Math.errorPatterns C.card ⌊γ * C.card⌋₊).card *
        (1 + (Real.sqrt 2)⁻¹) ^ C.card) :=
  commitTest_sum_le C hγ hρ hρ1 g

section Fixed

variable {X Y WA WB JA JB SA SB : Type} {KA MA : SA → Type} {KB MB : SB → Type} {m : ℕ}
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB] [Fintype JA] [Fintype JB]
  [∀ s, Fintype (KA s)] [∀ s, Fintype (MA s)] [∀ s, Fintype (KB s)] [∀ s, Fintype (MB s)]
  [∀ s, DecidableEq (KA s)] [∀ s, DecidableEq (MA s)] [∀ s, DecidableEq (KB s)]
  [∀ s, DecidableEq (MB s)]

/-- **`lem:fixed-strategy` with commitments** ([EFSS26, Lem. fixed-strategy], `eq:tail`): for a
preparation strategy `S` (normalized state, labelled isometries with commitments and splits)
fixed before the uniformly random `f : X × Y → {0,1}^m`, `0 ≤ γ ≤ 1/2`, `λ_γ ≤ 1` and
`ε = λ_γ^k`: `Pr_f[F_f(S) > 2ε] ≤ exp(-ε |X||Y|/3)`. -/
theorem lem_fixed_strategy_committed {k : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2)
    (hlam : lambdaGamma γ ≤ 1)
    {c : LabelNetDesc X Y WA WB (Fin m → Fin 2) JA JB (Finset (Fin m) × SA)
      (Finset (Fin m) × SB) (fun p => KA p.2) (fun p => MA p.2) (fun p => KB p.2)
      (fun p => MB p.2)} (hc : IsLabelNetCentre c) :
    (Finset.card {f : X × Y → (Fin m → Bool) | 2 * lambdaGamma γ ^ k <
        (∑ i, labelNetScore (CommittedParallelStrategy.committedGame KA MA KB MB k γ) c i (f i)) /
          Fintype.card (X × Y)} : ℝ) / Fintype.card (X × Y → (Fin m → Bool)) ≤
      Real.exp (-(lambdaGamma γ ^ k * Fintype.card (X × Y) / 3)) := by
  have hs := fun p => CommittedParallelStrategy.isLabelGameBound_committedGame (KA := KA)
    (MA := MA) (KB := KB) (MB := MB) (m := m) (k := k) hγ0 hγ hlam p
  exact lem_fixed_strategy (I := X × Y) (L := Fin m → Bool)
    (labelNetScore (CommittedParallelStrategy.committedGame KA MA KB MB k γ) c)
    (fun i z => (labelNetScore_mem_Icc (fun p z => (hs p).isDecoderTest z) hc i z).1)
    (fun i z => (labelNetScore_mem_Icc (fun p z => (hs p).isDecoderTest z) hc i z).2)
    (fun i => labelNetScore_mean_le hs hc i)

omit [DecidableEq X] [DecidableEq Y] in
/-- **`lem:continuity`** ([EFSS26, Lem. continuity]): two preparation strategies with the same
commitment and split labels, `‖ψ - ψ'‖ ≤ η` and all isometries `η`-close in operator norm have
`|F_f(S) - F_f(S')| ≤ 3η` (`= ε/2` at the source's `η = ε/6`), for every `f`. -/
theorem lem_continuity {k : ℕ} {γ : ℝ} {ψ ψ' : (WA × WB) × (Fin m → Fin 2) → ℂ}
    {σ : X → JA → Finset (Fin m) × SA} {τ : Y → JB → Finset (Fin m) × SB}
    {W W' : (x : X) → Matrix (Σ j, KA (σ x j).2 × MA (σ x j).2) WA ℂ}
    {V V' : (y : Y) → Matrix (Σ l, KB (τ y l).2 × MB (τ y l).2) WB ℂ}
    (hψ : IsUnitVector ψ) (hψ' : IsUnitVector ψ') (hW : ∀ x, IsIsometry (W x))
    (hW' : ∀ x, IsIsometry (W' x)) (hV : ∀ y, IsIsometry (V y)) (hV' : ∀ y, IsIsometry (V' y))
    {η : ℝ} (hψη : vecNorm (ψ - ψ') ≤ η) (hWη : ∀ x, opNorm (W x - W' x) ≤ η)
    (hVη : ∀ y, opNorm (V y - V' y) ≤ η) (f : X × Y → (Fin m → Bool)) :
    |inputAverage (fun x y => labelGameScore (CommittedParallelStrategy.committedGame KA MA KB MB
        k γ) ψ ⟨σ x, W x⟩ ⟨τ y, V y⟩ (f (x, y))) -
      inputAverage (fun x y => labelGameScore (CommittedParallelStrategy.committedGame KA MA KB
        MB k γ) ψ' ⟨σ x, W' x⟩ ⟨τ y, V' y⟩ (f (x, y)))| ≤ 3 * η := by
  have hs : ∀ (p : (Finset (Fin m) × SA) × (Finset (Fin m) × SB)) (z : Fin m → Bool),
      IsDecoderTest (CommittedParallelStrategy.committedGame KA MA KB MB k γ p z) :=
    fun p z => CommittedParallelStrategy.isDecoderTest_committedGame k γ p z
  have hpt : ∀ x y, |labelGameScore (CommittedParallelStrategy.committedGame KA MA KB MB k γ) ψ
      ⟨σ x, W x⟩ ⟨τ y, V y⟩ (f (x, y)) - labelGameScore
        (CommittedParallelStrategy.committedGame KA MA KB MB k γ) ψ' ⟨σ x, W' x⟩ ⟨τ y, V' y⟩
          (f (x, y))| ≤ 3 * η := fun x y => by
    have h1 := labelGameScore_le_add hs hψ hψ' (hW x) (hW' x) (hV y) (hV' y) (f (x, y))
    have h2 := labelGameScore_le_add hs hψ' hψ (hW' x) (hW x) (hV' y) (hV y) (f (x, y))
    rw [vecNorm_sub_comm ψ' ψ, opNorm_sub_comm_rect (W' x), opNorm_sub_comm_rect (V' y)] at h2
    rw [abs_le]
    constructor <;> linarith [hψη, hWη x, hVη y]
  rw [inputAverage, inputAverage, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ * |∑ x, ∑ y, _| ≤
      ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ * ∑ _x : X, ∑ _y : Y, 3 * η := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun y _ => hpt x y))) (by positivity)
    _ ≤ 3 * η := by
        have hη0 : 0 ≤ η := (vecNorm_nonneg _).trans hψη
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rcases (show (0 : ℝ) ≤ (Fintype.card X : ℝ) * Fintype.card Y by positivity).eq_or_lt
          with h0 | hpos
        · rw [show (Fintype.card X : ℝ) * (Fintype.card Y * (3 * η)) =
            (Fintype.card X * Fintype.card Y) * (3 * η) by ring, ← h0, _root_.inv_zero,
            zero_mul]
          linarith
        · rw [show (Fintype.card X : ℝ) * (Fintype.card Y * (3 * η)) =
            (Fintype.card X * Fintype.card Y) * (3 * η) by ring, ← mul_assoc,
            inv_mul_cancel₀ hpos.ne', one_mul]

end Fixed

/-! ### The uniform bound and `thm:main` -/

section Main

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- **`eq:netcount`** with commitments: at budget `q`, `|X| = |Y| = 2^n`, records `Fin (d²)`,
labels `(c, s) ∈ 2^{[m]} × {0, …, q}`, the net of `exists_labelInstrumentNet` has size
`exp(2 · 2^m d² Λ + 2N (d² (m ln 2 + ln(q + 1)) + 2 d⁴ Λ))`, `Λ = ln(1 + 2/δ)`. -/
theorem eq_netcount {n : ℕ} (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n)
    (q m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    labelNetBound X Y (Fin (2 ^ q)) (Fin (2 ^ q)) (Fin m → Fin 2)
        (Fin (Fintype.card (Fin (2 ^ q)) ^ 2)) (Fin (Fintype.card (Fin (2 ^ q)) ^ 2))
        (Finset (Fin m) × Fin (q + 1)) (Finset (Fin m) × Fin (q + 1)) (2 ^ q) (2 ^ q) δ =
      Real.exp (2 * 2 ^ m * ((2 : ℝ) ^ q) ^ 2 * Real.log (1 + 2 / δ) +
        2 * 2 ^ n * (((2 : ℝ) ^ q) ^ 2 * (m * Real.log 2 + Real.log (q + 1)) +
          2 * ((2 : ℝ) ^ q) ^ 4 * Real.log (1 + 2 / δ))) :=
  labelNetBound_committedAtBudget_eq_exp hX hY q m hδ

/-- **`lem:uniform`** ([EFSS26, Lem. uniform], `eq:uniform`, at budget `q`): for `0 ≤ γ ≤ 1/2`
with `λ_γ ≤ 1` and `ε = λ_γ^k`, the probability over `f` that some BE(q) attack has
`Pr[acc] > 3ε` is at most `exp(ln|𝒩| - εN²/3)`, `|𝒩|` the net of `eq:netcount` at radius
`η = ε/6`. -/
theorem lem_uniform {n : ℕ} (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n)
    (q m k : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) (hlam : lambdaGamma γ ≤ 1) :
    ParallelWorkspace.labelFunctionProb (fun f : X × Y → (Fin m → Bool) =>
        ∃ S : CommittedAtBudget X Y q m, 3 * lambdaGamma γ ^ k < S.acceptProb k γ f) ≤
      Real.exp (committedNetExponent n q m (lambdaGamma γ ^ k / 6) -
        lambdaGamma γ ^ k * 2 ^ (2 * n) / 3) := by
  have hβ : 0 < BB84Game.beta := lt_of_lt_of_le (by norm_num) BB84Game.half_lt_beta.le
  have hε : 0 < lambdaGamma γ ^ k := pow_pos (lt_of_lt_of_le hβ
    (beta_le_lambdaGamma hγ0 (by linarith))) k
  refine le_trans (ParallelWorkspace.labelFunctionProb_mono fun f hf => ?_)
    (labelFunctionProb_committedAtBudget_gt_le hX hY q m k hγ0 hγ hlam (by positivity :
      (0 : ℝ) < lambdaGamma γ ^ k / 6))
  obtain ⟨S, hS⟩ := hf
  exact ⟨S, by linarith⟩

/-- `λ_γ ≥ λ_0 > 2^{-1/4}`, hence `ε = λ_γ^k ≥ 2^{-k/4}` (`thm:main`). -/
theorem two_rpow_neg_div_four_le_lambdaGamma_pow {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1) (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℝ) / 4) ≤ lambdaGamma γ ^ k := by
  have hb0 : 0 ≤ BB84Game.beta := le_trans (by norm_num) BB84Game.half_lt_beta.le
  have h1 : (2 : ℝ) ^ (-(k : ℝ) / 4) = ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have h2 : (2 : ℝ) ^ (-(1 : ℝ) / 4) ≤ BB84Game.beta := by
    by_contra h
    have h4 := pow_lt_pow_left₀ (not_le.mp h) hb0 (by norm_num : (4 : ℕ) ≠ 0)
    have h4' : ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ 4 = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4'] at h4
    linarith [half_lt_beta_pow_four]
  rw [h1]
  exact pow_le_pow_left₀ (by positivity) (h2.trans (beta_le_lambdaGamma hγ0 hγ)) k

/-- **`thm:main`** ([EFSS26, Thm. main]): let `0 ≤ γ < 1/2`, `1 ≤ k ≤ m < n` and
`4q ≤ n - k/4 - log₂ n - 7`. For a uniformly random `f : {0,1}^n × {0,1}^n → {0,1}^m`, with
probability at least `1 - 2^(-n)`, every BE(q) attack on `c-QPV_BB84^{f,m}` (general instruments
with any finite classical records, commitments, outcome-dependent splits, final POVMs) satisfies
`Pr[acc] ≤ 3 λ_γ^k`: the probability of the complementary event is at most `2^(-n)`. -/
theorem thm_main {n q k m : ℕ} (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m < n)
    (hcond : 4 * (q : ℝ) ≤ n - k / 4 - Real.logb 2 n - 7) :
    ParallelWorkspace.labelFunctionProb (fun f : X × Y → (Fin m → Bool) =>
        ∃ S : CommittedAtBudget X Y q m, 3 * lambdaGamma γ ^ k < S.acceptProb k γ f) ≤
      (2 : ℝ) ^ (-(n : ℝ)) := by
  classical
  by_cases hlam : lambdaGamma γ ≤ 1
  · set ε := lambdaGamma γ ^ k with hεdef
    have hε1 : ε ≤ 1 := pow_le_one₀ (lambdaGamma_nonneg γ) hlam
    have hεk : (2 : ℝ) ^ (-(k : ℝ) / 4) ≤ ε :=
      two_rpow_neg_div_four_le_lambdaGamma_pow hγ0 (by linarith) k
    have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hεk
    have h1 := lem_uniform (X := X) (Y := Y) hX hY q m k hγ0 hγ.le hlam
    have h2 := thm_main_arith hk hkm hmn hε1 hεk hcond
    have e : committedNetExponent n q m (ε / 6) - ε * 2 ^ (2 * n) / 3 =
        2 * 2 ^ m * ((2 : ℝ) ^ q) ^ 2 * Real.log (1 + 12 / ε) +
          2 * 2 ^ n * (((2 : ℝ) ^ q) ^ 2 * (m * Real.log 2 + Real.log (q + 1)) +
            2 * ((2 : ℝ) ^ q) ^ 4 * Real.log (1 + 12 / ε)) - ε * ((2 : ℝ) ^ n) ^ 2 / 3 := by
      have h12 : 2 / (ε / 6) = 12 / ε := by field_simp; ring
      rw [committedNetExponent, h12, pow_mul']
    rw [← hεdef, e] at h1
    refine h1.trans ?_
    rw [Real.rpow_def_of_pos two_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  · replace hlam := not_le.mp hlam
    have hpow : 1 ≤ lambdaGamma γ ^ k := one_le_pow₀ hlam.le
    have hempty : ∀ f : X × Y → (Fin m → Bool), ¬ ∃ S : CommittedAtBudget X Y q m,
        3 * lambdaGamma γ ^ k < S.acceptProb k γ f := fun f ⟨S, hS⟩ => by
      have := S.acceptProb_le_one k γ f
      linarith
    have h0 : ParallelWorkspace.labelFunctionProb (fun f : X × Y → (Fin m → Bool) =>
        ∃ S : CommittedAtBudget X Y q m, 3 * lambdaGamma γ ^ k < S.acceptProb k γ f) = 0 := by
      unfold ParallelWorkspace.labelFunctionProb
      rw [Finset.filter_false_of_mem fun f _ => hempty f, Finset.card_empty, Nat.cast_zero,
        zero_div]
    rw [h0]
    positivity

/-- **`thm:main` for mixed initial states and shared randomness** (the appendix's first two
reductions): with the hypotheses of `thm_main`, except with probability `≤ 2^(-n)` over `f`,
every convex combination (shared randomness, any finite index set) of BE(q) attacks started from
arbitrary density matrices on `(W_A × W_B) × V` has acceptance probability `≤ 3 λ_γ^k`. -/
theorem thm_main_mixed {n q k m : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) (hk : 1 ≤ k)
    (hkm : k ≤ m) (hmn : m < n) (hcond : 4 * (q : ℝ) ≤ n - k / 4 - Real.logb 2 n - 7) :
    ParallelWorkspace.labelFunctionProb (fun f : X × Y → (Fin m → Bool) =>
        ∃ (R : Type) (_ : Fintype R) (p : R → ℝ) (S : R → CommittedAtBudget X Y q m)
          (ρ : R → Matrix ((Fin (2 ^ q) × Fin (2 ^ q)) × (Fin m → Fin 2))
            ((Fin (2 ^ q) × Fin (2 ^ q)) × (Fin m → Fin 2)) ℂ),
          (∀ r, 0 ≤ p r) ∧ ∑ r, p r = 1 ∧ (∀ r, (ρ r).PosSemidef ∧ trace (ρ r) = 1) ∧
          3 * lambdaGamma γ ^ k < ∑ r, p r * (S r).acceptProbMixed (ρ r) k γ f) ≤
      (2 : ℝ) ^ (-(n : ℝ)) := by
  refine le_trans (ParallelWorkspace.labelFunctionProb_mono fun f hf => ?_)
    (thm_main (X := X) (Y := Y) hX hY hγ0 hγ hk hkm hmn hcond)
  obtain ⟨R, _, p, S, ρ, hp0, hp1, hρ, hgt⟩ := hf
  by_contra hno
  have hle : ∀ r, (S r).acceptProbMixed (ρ r) k γ f ≤ 3 * lambdaGamma γ ^ k := fun r => by
    obtain ⟨φ, hφ, h⟩ := (S r).exists_acceptProbMixed_le (hρ r).1 (hρ r).2 k γ f
    exact h.trans (not_lt.mp fun hlt => hno ⟨_, hlt⟩)
  have : ∑ r, p r * (S r).acceptProbMixed (ρ r) k γ f ≤ 3 * lambdaGamma γ ^ k := by
    calc ∑ r, p r * (S r).acceptProbMixed (ρ r) k γ f ≤ ∑ r, p r * (3 * lambdaGamma γ ^ k) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hle r) (hp0 r)
      _ = 3 * lambdaGamma γ ^ k := by rw [← Finset.sum_mul, hp1, one_mul]
  linarith

end Main

end NLQC.Papers.EscolaFarrasSkoricSpeelman
