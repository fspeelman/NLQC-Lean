module

public import NLQC.Core.Workspace.InstrumentNet
public import NLQC.Core.Workspace.ParallelBB84Workspace

@[expose] public section

/-!
# Labelled instrument nets for finite-label games on an arbitrary reference register
-/

namespace NLQC.Core

open Matrix NLQC BoundedWorkspace
open scoped Kronecker ComplexOrder

/-! ### Label games on unnormalized states -/

namespace DecoderScore

variable {ι D Z : Type} [Fintype ι] [DecidableEq ι] [Fintype Z] {s : Z → D → Matrix ι ι ℂ → ℝ}
  {b : ℝ}

/-- **Label-game bound for unnormalized states**: `(1/|Z|) Σ_z s_z(ρ) ≤ b Re Tr ρ` for every
positive semidefinite `ρ`. -/
theorem IsLabelGameBound.optScore_mean_le_re_trace (h : IsLabelGameBound s b)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (∑ z, optScore (s z) ρ) / Fintype.card Z ≤ b * (trace ρ).re := by
  set t := (trace ρ).re with ht
  have ht0 : 0 ≤ t := posSemidef_re_trace_nonneg hρ
  have him : (trace ρ).im = 0 := (Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm
  rcases ht0.eq_or_lt with h0 | hpos
  · have hz : ∀ z, optScore (s z) ρ = 0 := fun z => le_antisymm
      (by rw [h0, ht]; exact (h.isDecoderTest z).optScore_le_re_trace hρ)
      ((h.isDecoderTest z).optScore_nonneg_of_posSemidef hρ)
    simp only [hz, Finset.sum_const_zero, zero_div, ← h0, mul_zero, le_refl]
  · set σ := ((t⁻¹ : ℝ) : ℂ) • ρ
    have hσ : σ.PosSemidef := hρ.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr ht0))
    have htrace : trace ρ = (t : ℂ) := Complex.ext rfl (by simp [him])
    have hσ1 : trace σ = 1 := by
      rw [trace_smul, htrace, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
        Complex.ofReal_one]
    have hρσ : ρ = ((t : ℝ) : ℂ) • σ := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one,
        one_smul]
    have hmean := h.optScore_mean_le σ hσ hσ1
    rw [hρσ]
    simp only [fun z => (h.isDecoderTest z).optScore_ofReal_smul ht0 σ]
    rw [← Finset.mul_sum, mul_div_assoc]
    have := mul_le_mul_of_nonneg_left hmean ht0
    linarith

end DecoderScore

section OpNorm

open scoped Matrix.Norms.L2Operator

/-- `‖A - B‖ = ‖B - A‖` in operator norm, rectangular matrices. -/
theorem opNorm_sub_comm_rect {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (A B : Matrix α β ℂ) :
    opNorm (A - B) = opNorm (B - A) := by
  rw [opNorm_eq_l2_opNorm, opNorm_eq_l2_opNorm, norm_sub_rev]

end OpNorm

namespace LabelInstrument

open DecoderScore

/-! ### Blocks of labelled stacked isometries -/

section Blocks

variable {WA WB R JA JB SA SB : Type} {KA MA : SA → Type} {KB MB : SB → Type}
  [Fintype WA] [Fintype WB] [Fintype R] [DecidableEq R] [Fintype JA] [Fintype JB]
  [∀ s, Fintype (KA s)] [∀ s, Fintype (MA s)] [∀ s, Fintype (KB s)] [∀ s, Fintype (MB s)]

/-- The stacked post-instrument vector `((W ⊗ V) ⊗ 1_R)ψ`, records included. -/
noncomputable def labelStackVec {σ : JA → SA} {τ : JB → SB}
    (W : Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ) (V : Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ)
    (ψ : (WA × WB) × R → ℂ) :
    ((Σ j, KA (σ j) × MA (σ j)) × (Σ l, KB (τ l) × MB (τ l))) × R → ℂ :=
  ((W ⊗ₖ V) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ

variable (R) (σ : JA → SA) (τ : JB → SB) in
/-- The position of the branch `(j, l)`, written after the exchange (Alice holds `K_A × M_B`,
Bob `K_B × M_A`), inside the stacked register. -/
def labelBlockEmb (j : JA) (l : JB) :
    ((KA (σ j) × MB (τ l)) × (KB (τ l) × MA (σ j))) × R →
      ((Σ j, KA (σ j) × MA (σ j)) × (Σ l, KB (τ l) × MB (τ l))) × R :=
  fun i => ((⟨j, (i.1.1.1, i.1.2.2)⟩, ⟨l, (i.1.2.1, i.1.1.2)⟩), i.2)

variable (R) (σ : JA → SA) (τ : JB → SB) in
/-- The stacked register is the disjoint union of the branch registers. -/
def labelBlockEquiv :
    (Σ p : JA × JB, ((KA (σ p.1) × MB (τ p.2)) × (KB (τ p.2) × MA (σ p.1))) × R) ≃
      ((Σ j, KA (σ j) × MA (σ j)) × (Σ l, KB (τ l) × MB (τ l))) × R where
  toFun z := labelBlockEmb R σ τ z.1.1 z.1.2 z.2
  invFun u := ⟨(u.1.1.1, u.1.2.1), (((u.1.1.2.1, u.1.2.2.2), (u.1.2.2.1, u.1.1.2.2)), u.2)⟩
  left_inv := by rintro ⟨⟨j, l⟩, ⟨⟨⟨k, mb⟩, ⟨kb, m⟩⟩, r⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨j, ⟨k, m⟩⟩, ⟨l, ⟨kb, mb⟩⟩⟩, r⟩; rfl

/-- **The branch vector** `v_{jl}` of the labelled isometries `W`, `V` and the state `ψ`: the
`(j, l)` block of `((W ⊗ V) ⊗ 1)ψ` after the exchange, i.e. `((K_j ⊗ L_l) ⊗ 1)ψ`. -/
noncomputable def labelBlockVec {σ : JA → SA} {τ : JB → SB}
    (W : Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ) (V : Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ)
    (ψ : (WA × WB) × R → ℂ) (j : JA) (l : JB) :
    ((KA (σ j) × MB (τ l)) × (KB (τ l) × MA (σ j))) × R → ℂ :=
  labelStackVec W V ψ ∘ labelBlockEmb R σ τ j l

theorem vecNorm_sq_eq_sum_normSq {ι : Type} [Fintype ι] (v : ι → ℂ) :
    vecNorm v ^ 2 = ∑ i, Complex.normSq (v i) := by
  rw [vecNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)]

omit [DecidableEq R] in
/-- **The branch norms add up**: `Σ_{j,l} ‖u ∘ ι_{jl}‖² = ‖u‖²`. -/
theorem sum_vecNorm_sq_comp_labelBlockEmb (σ : JA → SA) (τ : JB → SB)
    (u : ((Σ j, KA (σ j) × MA (σ j)) × (Σ l, KB (τ l) × MB (τ l))) × R → ℂ) :
    ∑ j, ∑ l, vecNorm (u ∘ labelBlockEmb R σ τ j l) ^ 2 = vecNorm u ^ 2 := by
  simp only [vecNorm_sq_eq_sum_normSq]
  rw [← Equiv.sum_comp (labelBlockEquiv R σ τ), Fintype.sum_sigma, Fintype.sum_prod_type]
  rfl

theorem isUnitVector_labelStackVec [DecidableEq WA] [DecidableEq WB] {σ : JA → SA}
    {τ : JB → SB} {W : Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ}
    {V : Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ} {ψ : (WA × WB) × R → ℂ} (hW : IsIsometry W)
    (hV : IsIsometry V) (hψ : IsUnitVector ψ) : IsUnitVector (labelStackVec W V ψ) := by
  classical
  rw [isUnitVector_iff_star_dotProduct_self]
  have hM : IsIsometry ((W ⊗ₖ V) ⊗ₖ (1 : Matrix R R ℂ)) :=
    (hW.kronecker hV).kronecker isIsometry_one
  rw [labelStackVec, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
    show _ = (1 : Matrix _ _ ℂ) from hM, vecMul_one]
  exact (isUnitVector_iff_star_dotProduct_self ψ).mp hψ

theorem sum_vecNorm_sq_labelBlockVec [DecidableEq WA] [DecidableEq WB] {σ : JA → SA}
    {τ : JB → SB} {W : Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ}
    {V : Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ} {ψ : (WA × WB) × R → ℂ} (hW : IsIsometry W)
    (hV : IsIsometry V) (hψ : IsUnitVector ψ) :
    ∑ j, ∑ l, vecNorm (labelBlockVec W V ψ j l) ^ 2 = 1 := by
  simp only [labelBlockVec]
  rw [sum_vecNorm_sq_comp_labelBlockEmb, vecNorm_of_isUnitVector
    (isUnitVector_labelStackVec hW hV hψ), one_pow]

end Blocks

/-! ### Scores of labelled isometries -/

section Scores

variable {WA WB R JA JB SA SB Z : Type} {KA MA : SA → Type} {KB MB : SB → Type}
  [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB] [Fintype R] [DecidableEq R]
  [Fintype JA] [Fintype JB] [∀ s, Fintype (KA s)] [∀ s, Fintype (MA s)] [∀ s, Fintype (KB s)]
  [∀ s, Fintype (MB s)] [∀ s, DecidableEq (KA s)] [∀ s, DecidableEq (MA s)]
  [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)] [Fintype Z]

variable (R KA MA KB MB) in
/-- The register of the branch with labels `p = (ℓ_A, ℓ_B)` after the exchange:
`((K_A(ℓ_A) × M_B(ℓ_B)) × (K_B(ℓ_B) × M_A(ℓ_A))) × R`. -/
abbrev LabelBlockIdx (p : SA × SB) : Type :=
  ((KA p.1 × MB p.2) × (KB p.2 × MA p.1)) × R

variable {D : SA × SB → Type}
  {s : (p : SA × SB) → Z → D p → Matrix (LabelBlockIdx R KA MA KB MB p)
    (LabelBlockIdx R KA MA KB MB p) ℂ → ℝ}

variable (s) in
/-- **The score of labelled isometries** for a game family `s` (one finite-label game for every
pair of labels): `Σ_{j,l} s_z^{(σ j, τ l)}(|v_{jl}⟩⟨v_{jl}|)`, decoders optimized separately for
every outcome pair (`eq:H`). -/
noncomputable def labelGameScore (ψ : (WA × WB) × R → ℂ)
    (a : Σ σ : JA → SA, Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ)
    (c : Σ τ : JB → SB, Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ) (z : Z) : ℝ :=
  ∑ j, ∑ l, optScore (s (a.1 j, c.1 l) z)
    (vecMulVec (labelBlockVec a.2 c.2 ψ j l) (star (labelBlockVec a.2 c.2 ψ j l)))

omit [Fintype Z] in
/-- Scores of normalized labelled isometries lie in `[0, 1]`. -/
theorem labelGameScore_mem_Icc (hs : ∀ p z, IsDecoderTest (s p z))
    {ψ : (WA × WB) × R → ℂ} {σ : JA → SA} {τ : JB → SB}
    {W : Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ} {V : Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ}
    (hψ : IsUnitVector ψ) (hW : IsIsometry W) (hV : IsIsometry V) (z : Z) :
    labelGameScore s ψ ⟨σ, W⟩ ⟨τ, V⟩ z ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
    (hs _ z).optScore_nonneg_of_posSemidef (vecMulVec_star_self_posSemidef _), ?_⟩
  calc labelGameScore s ψ ⟨σ, W⟩ ⟨τ, V⟩ z ≤
      ∑ j, ∑ l, vecNorm (labelBlockVec W V ψ j l) ^ 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => by
          rw [← re_trace_vecMulVec_star_self_eq_sq]
          exact (hs _ z).optScore_le_re_trace (vecMulVec_star_self_posSemidef _)
    _ = 1 := sum_vecNorm_sq_labelBlockVec hW hV hψ

/-- **Mean over the targets `≤ b`** for normalized labelled isometries, when every label pair
carries a label game with bound `b` (`eq:mean`). -/
theorem labelGameScore_mean_le {b : ℝ} (hs : ∀ p, IsLabelGameBound (s p) b)
    {ψ : (WA × WB) × R → ℂ} {σ : JA → SA} {τ : JB → SB}
    {W : Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ} {V : Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ}
    (hψ : IsUnitVector ψ) (hW : IsIsometry W) (hV : IsIsometry V) :
    (∑ z, labelGameScore s ψ ⟨σ, W⟩ ⟨τ, V⟩ z) / Fintype.card Z ≤ b := by
  calc (∑ z, labelGameScore s ψ ⟨σ, W⟩ ⟨τ, V⟩ z) / Fintype.card Z =
      ∑ j, ∑ l, (∑ z, optScore (s (σ j, τ l) z)
          (vecMulVec (labelBlockVec W V ψ j l) (star (labelBlockVec W V ψ j l)))) /
        Fintype.card Z := by
        simp only [labelGameScore, Finset.sum_div]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ j, ∑ l, b * vecNorm (labelBlockVec W V ψ j l) ^ 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => by
          rw [← re_trace_vecMulVec_star_self_eq_sq]
          exact (hs _).optScore_mean_le_re_trace (vecMulVec_star_self_posSemidef _)
    _ = b := by
        simp only [← Finset.mul_sum]
        rw [sum_vecNorm_sq_labelBlockVec hW hV hψ, mul_one]

omit [Fintype Z] in
/-- **Continuity with classical records** (`lem:continuity`). Same labels, unit states and
isometries: the score moves by at most `‖ψ - ψ'‖ + ‖W - W'‖ + ‖V - V'‖` (the source's `6η` in
trace norm and `3η` in score). -/
theorem labelGameScore_le_add (hs : ∀ p z, IsDecoderTest (s p z))
    {ψ ψ' : (WA × WB) × R → ℂ} {σ : JA → SA} {τ : JB → SB}
    {W W' : Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ}
    {V V' : Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ} (hψ : IsUnitVector ψ)
    (hψ' : IsUnitVector ψ') (hW : IsIsometry W) (hW' : IsIsometry W') (hV : IsIsometry V)
    (hV' : IsIsometry V') (z : Z) :
    labelGameScore s ψ ⟨σ, W⟩ ⟨τ, V⟩ z ≤
      labelGameScore s ψ' ⟨σ, W'⟩ ⟨τ, V'⟩ z +
        (vecNorm (ψ - ψ') + opNorm (W - W') + opNorm (V - V')) := by
  classical
  set u := labelStackVec W V ψ
  set u' := labelStackVec W' V' ψ'
  have hu : vecNorm u = 1 := vecNorm_of_isUnitVector (isUnitVector_labelStackVec hW hV hψ)
  have hu' : vecNorm u' = 1 :=
    vecNorm_of_isUnitVector (isUnitVector_labelStackVec hW' hV' hψ')
  have hsub : vecNorm (u - u') ≤ vecNorm (ψ - ψ') + opNorm (W - W') + opNorm (V - V') :=
    vecNorm_kronecker_mulVec_sub_le_rect hW.opNorm_le_one hV.opNorm_le_one hW'.opNorm_le_one
      ψ ψ' (vecNorm_of_isUnitVector hψ').le
  have hadd : vecNorm (u + u') ≤ 2 := by
    have := vecNorm_add_le u u'
    linarith
  have key := sum_optScore_vecMulVec_le (β := JA × JB)
    (κ := fun p => LabelBlockIdx R KA MA KB MB (σ p.1, τ p.2))
    (s := fun p => s (σ p.1, τ p.2) z) (fun p => hs _ z)
    (fun p => u ∘ labelBlockEmb R σ τ p.1 p.2) (fun p => u' ∘ labelBlockEmb R σ τ p.1 p.2)
  simp only [Fintype.sum_prod_type] at key
  have e1 : ∑ j, ∑ l, vecNorm (u ∘ labelBlockEmb R σ τ j l - u' ∘ labelBlockEmb R σ τ j l)
      ^ 2 = vecNorm (u - u') ^ 2 := by
    rw [← sum_vecNorm_sq_comp_labelBlockEmb σ τ (u - u')]
    rfl
  have e2 : ∑ j, ∑ l, vecNorm (u ∘ labelBlockEmb R σ τ j l + u' ∘ labelBlockEmb R σ τ j l)
      ^ 2 = vecNorm (u + u') ^ 2 := by
    rw [← sum_vecNorm_sq_comp_labelBlockEmb σ τ (u + u')]
    rfl
  have e3 := sum_vecNorm_sq_comp_labelBlockEmb σ τ u
  have e4 := sum_vecNorm_sq_comp_labelBlockEmb σ τ u'
  rw [e1, e2, e3, e4, Real.sqrt_sq (vecNorm_nonneg _), Real.sqrt_sq (vecNorm_nonneg _), hu,
    hu'] at key
  simp only [labelGameScore, labelBlockVec]
  have h0 := vecNorm_nonneg (u - u')
  have hprod : vecNorm (u - u') * vecNorm (u + u') ≤
      (vecNorm (ψ - ψ') + opNorm (W - W') + opNorm (V - V')) * 2 :=
    mul_le_mul hsub hadd (vecNorm_nonneg _) (h0.trans hsub)
  linarith

end Scores

/-! ### Net descriptions and the uniform bound -/

section Net

variable (X Y WA WB R JA JB SA SB : Type) (KA MA : SA → Type) (KB MB : SB → Type)
  [Fintype JA] [Fintype JB] [∀ s, Fintype (KA s)] [∀ s, Fintype (MA s)]
  [∀ s, Fintype (KB s)] [∀ s, Fintype (MB s)] in
/-- **A net description**: an initial state on `(W_A × W_B) × R` and, for every input, a
labelling of the outcomes with its stacked isometry. -/
abbrev LabelNetDesc : Type :=
  ((WA × WB) × R → ℂ) × (X → Σ σ : JA → SA, Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ) ×
    (Y → Σ τ : JB → SB, Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ)

variable {X Y WA WB R JA JB SA SB Z : Type} {KA MA : SA → Type} {KB MB : SB → Type}
  [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB] [Fintype R] [DecidableEq R]
  [Fintype JA] [Fintype JB] [∀ s, Fintype (KA s)] [∀ s, Fintype (MA s)] [∀ s, Fintype (KB s)]
  [∀ s, Fintype (MB s)] [∀ s, DecidableEq (KA s)] [∀ s, DecidableEq (MA s)]
  [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)]

/-- A description with a normalized state and isometric stacked instruments. -/
def IsLabelNetCentre (c : LabelNetDesc X Y WA WB R JA JB SA SB KA MA KB MB) : Prop :=
  IsUnitVector c.1 ∧ (∀ x, IsIsometry (c.2.1 x).2) ∧ ∀ y, IsIsometry (c.2.2 y).2

variable {D : SA × SB → Type}
  {s : (p : SA × SB) → Z → D p → Matrix (LabelBlockIdx R KA MA KB MB p)
    (LabelBlockIdx R KA MA KB MB p) ℂ → ℝ}

variable (s) in
/-- **The score table of a description** on the input pair `i = (x, y)`: `H_{xy}(z)`. -/
noncomputable def labelNetScore (c : LabelNetDesc X Y WA WB R JA JB SA SB KA MA KB MB)
    (i : X × Y) (z : Z) : ℝ :=
  labelGameScore s c.1 (c.2.1 i.1) (c.2.2 i.2) z

theorem labelNetScore_mem_Icc (hs : ∀ p z, IsDecoderTest (s p z))
    {c : LabelNetDesc X Y WA WB R JA JB SA SB KA MA KB MB} (hc : IsLabelNetCentre c)
    (i : X × Y) (z : Z) : labelNetScore s c i z ∈ Set.Icc (0 : ℝ) 1 :=
  labelGameScore_mem_Icc hs hc.1 (hc.2.1 i.1) (hc.2.2 i.2) z

theorem labelNetScore_mean_le [Fintype Z] {b : ℝ} (hs : ∀ p, IsLabelGameBound (s p) b)
    {c : LabelNetDesc X Y WA WB R JA JB SA SB KA MA KB MB} (hc : IsLabelNetCentre c)
    (i : X × Y) : (∑ z, labelNetScore s c i z) / Fintype.card Z ≤ b :=
  labelGameScore_mean_le hs hc.1 (hc.2.1 i.1) (hc.2.2 i.2)

omit [DecidableEq R] in
/-- **The net with labels** (`eq:netcount`): for `δ > 0` a finite family `C` of normalized
descriptions with
`|C| ≤ (1 + 2/δ)^(2|ι|) (|S_A|^|J_A| (1 + 2/δ)^(2 |J_A| d_A |W_A|))^|X|
(|S_B|^|J_B| (1 + 2/δ)^(2 |J_B| d_B |W_B|))^|Y|`, `ι = (W_A × W_B) × R`, such that every normalized
description has a centre with the **same labels**, `δ`-close in the state and in every
isometry. -/
theorem exists_labelInstrumentNet [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype SA] [Fintype SB] [DecidableEq SA] [DecidableEq SB] {dA dB : ℕ}
    (hdA : ∀ s, Fintype.card (KA s) * Fintype.card (MA s) ≤ dA)
    (hdB : ∀ s, Fintype.card (KB s) * Fintype.card (MB s) ≤ dB) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Finset (LabelNetDesc X Y WA WB R JA JB SA SB KA MA KB MB),
      (C.card : ℝ) ≤ (1 + 2 / δ) ^ (2 * Fintype.card ((WA × WB) × R)) *
        ((Fintype.card SA : ℝ) ^ Fintype.card JA *
          (1 + 2 / δ) ^ (2 * (Fintype.card JA * dA * Fintype.card WA))) ^ Fintype.card X *
        ((Fintype.card SB : ℝ) ^ Fintype.card JB *
          (1 + 2 / δ) ^ (2 * (Fintype.card JB * dB * Fintype.card WB))) ^ Fintype.card Y ∧
      (∀ c ∈ C, IsLabelNetCentre c) ∧
      ∀ d : LabelNetDesc X Y WA WB R JA JB SA SB KA MA KB MB, IsLabelNetCentre d →
        ∃ c ∈ C, vecNorm (d.1 - c.1) ≤ δ ∧
          (∀ x, ∃ W', c.2.1 x = ⟨(d.2.1 x).1, W'⟩ ∧ opNorm ((d.2.1 x).2 - W') ≤ δ) ∧
          ∀ y, ∃ V', c.2.2 y = ⟨(d.2.2 y).1, V'⟩ ∧ opNorm ((d.2.2 y).2 - V') ≤ δ := by
  classical
  obtain ⟨FS, hFS, hFScard, hFSnet⟩ := exists_unitVector_net ((WA × WB) × R) hδ
  obtain ⟨FA, hFA, hFAcard, hFAnet⟩ :=
    BoundedIOInstrument.exists_labelledIsometry_net (JA := JA) (KA := KA) (MA := MA)
      (WA := WA) hdA hδ
  obtain ⟨FB, hFB, hFBcard, hFBnet⟩ :=
    BoundedIOInstrument.exists_labelledIsometry_net (JA := JB) (KA := KB) (MA := MB)
      (WA := WB) hdB hδ
  refine ⟨FS ×ˢ (Fintype.piFinset fun _ : X => FA) ×ˢ (Fintype.piFinset fun _ : Y => FB),
    ?_, ?_, ?_⟩
  · rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset,
      Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ]
    push_cast
    rw [← mul_assoc]
    gcongr
  · intro c hc
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hc
    exact ⟨hFS _ hc.1, fun x => hFA _ (hc.2.1 x), fun y => hFB _ (hc.2.2 y)⟩
  · intro d hd
    obtain ⟨w, hw, hwd⟩ := hFSnet d.1 hd.1
    choose WA' hWA' _ hWAd using fun x => hFAnet (d.2.1 x).1 (d.2.1 x).2 (hd.2.1 x)
    choose VB' hVB' _ hVBd using fun y => hFBnet (d.2.2 y).1 (d.2.2 y).2 (hd.2.2 y)
    refine ⟨(w, fun x => ⟨(d.2.1 x).1, WA' x⟩, fun y => ⟨(d.2.2 y).1, VB' y⟩), ?_, hwd,
      fun x => ⟨WA' x, rfl, hWAd x⟩, fun y => ⟨VB' y, rfl, hVBd y⟩⟩
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨hw, hWA', hVB'⟩

/-- **Approximation by the net**: every normalized description `d` has a centre `c ∈ C` whose
score is within `3δ` on every input pair and target. -/
theorem labelNetScore_le_add_of_net (hs : ∀ p z, IsDecoderTest (s p z))
    {C : Finset (LabelNetDesc X Y WA WB R JA JB SA SB KA MA KB MB)}
    (hcen : ∀ c ∈ C, IsLabelNetCentre c) {δ : ℝ}
    {d c : LabelNetDesc X Y WA WB R JA JB SA SB KA MA KB MB} (hd : IsLabelNetCentre d)
    (hc : c ∈ C) (hψ : vecNorm (d.1 - c.1) ≤ δ)
    (hW : ∀ x, ∃ W', c.2.1 x = ⟨(d.2.1 x).1, W'⟩ ∧ opNorm ((d.2.1 x).2 - W') ≤ δ)
    (hV : ∀ y, ∃ V', c.2.2 y = ⟨(d.2.2 y).1, V'⟩ ∧ opNorm ((d.2.2 y).2 - V') ≤ δ)
    (i : X × Y) (z : Z) : labelNetScore s d i z ≤ labelNetScore s c i z + 3 * δ := by
  obtain ⟨W', hcW, hWd⟩ := hW i.1
  obtain ⟨V', hcV, hVd⟩ := hV i.2
  have hcc := hcen c hc
  have hW'iso : IsIsometry W' := by
    have := hcc.2.1 i.1
    rw [hcW] at this
    exact this
  have hV'iso : IsIsometry V' := by
    have := hcc.2.2 i.2
    rw [hcV] at this
    exact this
  have h := labelGameScore_le_add hs hd.1 hcc.1 (hd.2.1 i.1) hW'iso (hd.2.2 i.2) hV'iso z
    (σ := (d.2.1 i.1).1) (τ := (d.2.2 i.2).1) (W := (d.2.1 i.1).2) (V := (d.2.2 i.2).2)
  change labelGameScore s d.1 (d.2.1 i.1) (d.2.2 i.2) z ≤
    labelGameScore s c.1 (c.2.1 i.1) (c.2.2 i.2) z + 3 * δ
  rw [hcW, hcV]
  linarith

variable (X Y WA WB R JA JB SA SB) in
/-- The net count of `exists_labelInstrumentNet` with `d_A`, `d_B` the output dimensions. -/
noncomputable def labelNetBound [Fintype X] [Fintype Y] [Fintype SA] [Fintype SB] (dA dB : ℕ)
    (δ : ℝ) : ℝ :=
  (1 + 2 / δ) ^ (2 * Fintype.card ((WA × WB) × R)) *
    ((Fintype.card SA : ℝ) ^ Fintype.card JA *
      (1 + 2 / δ) ^ (2 * (Fintype.card JA * dA * Fintype.card WA))) ^ Fintype.card X *
    ((Fintype.card SB : ℝ) ^ Fintype.card JB *
      (1 + 2 / δ) ^ (2 * (Fintype.card JB * dB * Fintype.card WB))) ^ Fintype.card Y

/-- **The uniform multiplicative bound** (`lem:fixed-strategy` for every centre with the
`(1 + t)` Chernoff bound, the union bound and `eq:bad-event-inclusion`). If every label pair
carries a label game with bound `ε ≥ 0`, then for a uniformly random `f : X × Y → Z`, `t ≥ 0`
and `δ > 0`, `Pr_f[∃ normalized d, (1/|X||Y|) Σ_{xy} H^d_{xy}(f(x,y)) > (1 + t)ε + 3δ] ≤
M_δ exp(-t²ε|X||Y|/(2 + t))`. -/
theorem labelFunctionProb_exists_labelNetScore_gt_le_mul [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype SA] [Fintype SB] [DecidableEq SA] [DecidableEq SB] [Fintype Z]
    [DecidableEq Z] [Nonempty Z] {ε : ℝ} (hε : 0 ≤ ε) (hs : ∀ p, IsLabelGameBound (s p) ε)
    {dA dB : ℕ}
    (hdA : ∀ s, Fintype.card (KA s) * Fintype.card (MA s) ≤ dA)
    (hdB : ∀ s, Fintype.card (KB s) * Fintype.card (MB s) ≤ dB) {δ : ℝ} (hδ : 0 < δ) {t : ℝ}
    (ht : 0 ≤ t) :
    ParallelWorkspace.labelFunctionProb (fun f : X × Y → Z =>
        ∃ d : LabelNetDesc X Y WA WB R JA JB SA SB KA MA KB MB, IsLabelNetCentre d ∧
          (1 + t) * ε + 3 * δ < (∑ i, labelNetScore s d i (f i)) / Fintype.card (X × Y)) ≤
      labelNetBound X Y WA WB R JA JB SA SB dA dB δ *
        Real.exp (-(t ^ 2 * (ε * Fintype.card (X × Y)) / (2 + t))) := by
  classical
  have hdt : ∀ p z, IsDecoderTest (s p z) := fun p z => (hs p).isDecoderTest z
  obtain ⟨C, hcard, hcen, hnet⟩ := exists_labelInstrumentNet (X := X) (Y := Y) (WA := WA)
    (WB := WB) (R := R) (JA := JA) (JB := JB) (KA := KA) (MA := MA) (KB := KB) (MB := MB)
    hdA hdB hδ
  have hN0 : (0 : ℝ) ≤ Fintype.card (X × Y) := Nat.cast_nonneg _
  -- event inclusion
  have hsub : ∀ f : X × Y → Z, (∃ d : LabelNetDesc X Y WA WB R JA JB SA SB KA MA KB MB,
      IsLabelNetCentre d ∧
        (1 + t) * ε + 3 * δ < (∑ i, labelNetScore s d i (f i)) / Fintype.card (X × Y)) →
      ∃ c ∈ C, (1 + t) * (ε * Fintype.card (X × Y)) ≤ ∑ i, labelNetScore s c i (f i) := by
    rintro f ⟨d, hd, hgt⟩
    obtain ⟨c, hc, hψ, hW, hV⟩ := hnet d hd
    refine ⟨c, hc, ?_⟩
    have hle : ∀ i, labelNetScore s d i (f i) ≤ labelNetScore s c i (f i) + 3 * δ :=
      fun i => labelNetScore_le_add_of_net hdt hcen hd hc hψ hW hV i (f i)
    rcases (Fintype.card (X × Y)).eq_zero_or_pos with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero] at hgt
      nlinarith
    · have hN : (0 : ℝ) < Fintype.card (X × Y) := by exact_mod_cast hpos
      rw [lt_div_iff₀ hN] at hgt
      have hsum : ∑ i, labelNetScore s d i (f i) ≤
          ∑ i, labelNetScore s c i (f i) + 3 * δ * Fintype.card (X × Y) := by
        calc ∑ i, labelNetScore s d i (f i) ≤ ∑ i, (labelNetScore s c i (f i) + 3 * δ) :=
              Finset.sum_le_sum fun i _ => hle i
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                mul_comm]
      nlinarith
  unfold ParallelWorkspace.labelFunctionProb
  have hcount := NLQC.Math.alphabetScore_card_exists_le C
    (fun c f => (1 + t) * (ε * Fintype.card (X × Y)) ≤ ∑ i, labelNetScore s c i (f i))
    (B := (Fintype.card Z : ℝ) ^ Fintype.card (X × Y) *
      Real.exp (-(t ^ 2 * (ε * Fintype.card (X × Y)) / (2 + t)))) fun c hc => by
      have h := NLQC.Math.alphabetScore_prob_sum_ge_le_mul (labelNetScore s c)
        (fun i z => (labelNetScore_mem_Icc hdt (hcen c hc) i z).1)
        (fun i z => (labelNetScore_mem_Icc hdt (hcen c hc) i z).2)
        (μ := ε * Fintype.card (X × Y)) (by
          calc ∑ i, (∑ z, labelNetScore s c i z) / Fintype.card Z ≤ ∑ _i : X × Y, ε :=
                Finset.sum_le_sum fun i _ => labelNetScore_mean_le hs (hcen c hc) i
            _ = ε * Fintype.card (X × Y) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]) ht
      have hpos : (0 : ℝ) < Fintype.card (X × Y → Z) := by exact_mod_cast Fintype.card_pos
      rw [div_le_iff₀ hpos, NLQC.Math.alphabetScore_card_fun] at h
      push_cast at h
      linarith [h]
  have h1 : 0 < 1 + 2 / δ := by have := div_pos two_pos hδ; linarith
  have hB0 : 0 ≤ labelNetBound X Y WA WB R JA JB SA SB dA dB δ := by
    unfold labelNetBound
    exact mul_nonneg (mul_nonneg (pow_nonneg h1.le _) (pow_nonneg (mul_nonneg
      (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg h1.le _)) _)) (pow_nonneg (mul_nonneg
      (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg h1.le _)) _)
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (mul_nonneg hB0 (Real.exp_pos _).le) ?_
  calc (((Finset.univ.filter fun f : X × Y → Z =>
        ∃ d : LabelNetDesc X Y WA WB R JA JB SA SB KA MA KB MB, IsLabelNetCentre d ∧
          (1 + t) * ε + 3 * δ <
            (∑ i, labelNetScore s d i (f i)) / Fintype.card (X × Y)).card : ℕ) : ℝ)
      ≤ (Finset.univ.filter fun f : X × Y → Z =>
          ∃ c ∈ C, (1 + t) * (ε * Fintype.card (X × Y)) ≤ ∑ i, labelNetScore s c i (f i)).card := by
        exact_mod_cast Finset.card_le_card fun f hf => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          exact hsub f hf
    _ ≤ C.card * ((Fintype.card Z : ℝ) ^ Fintype.card (X × Y) *
          Real.exp (-(t ^ 2 * (ε * Fintype.card (X × Y)) / (2 + t)))) := hcount
    _ ≤ labelNetBound X Y WA WB R JA JB SA SB dA dB δ *
          ((Fintype.card Z : ℝ) ^ Fintype.card (X × Y) *
            Real.exp (-(t ^ 2 * (ε * Fintype.card (X × Y)) / (2 + t)))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = labelNetBound X Y WA WB R JA JB SA SB dA dB δ *
          Real.exp (-(t ^ 2 * (ε * Fintype.card (X × Y)) / (2 + t))) *
            Fintype.card (X × Y → Z) := by
        rw [NLQC.Math.alphabetScore_card_fun]
        push_cast
        ring

/-- **The uniform doubling bound** (`t = 1`): `Pr_f[∃ normalized d, (1/|X||Y|) Σ_{xy}
H^d_{xy}(f(x,y)) > 2ε + 3δ] ≤ M_δ exp(-ε|X||Y|/3)`. -/
theorem labelFunctionProb_exists_labelNetScore_gt_le [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype SA] [Fintype SB] [DecidableEq SA] [DecidableEq SB] [Fintype Z]
    [DecidableEq Z] [Nonempty Z] {ε : ℝ} (hε : 0 ≤ ε) (hs : ∀ p, IsLabelGameBound (s p) ε)
    {dA dB : ℕ}
    (hdA : ∀ s, Fintype.card (KA s) * Fintype.card (MA s) ≤ dA)
    (hdB : ∀ s, Fintype.card (KB s) * Fintype.card (MB s) ≤ dB) {δ : ℝ} (hδ : 0 < δ) :
    ParallelWorkspace.labelFunctionProb (fun f : X × Y → Z =>
        ∃ d : LabelNetDesc X Y WA WB R JA JB SA SB KA MA KB MB, IsLabelNetCentre d ∧
          2 * ε + 3 * δ < (∑ i, labelNetScore s d i (f i)) / Fintype.card (X × Y)) ≤
      labelNetBound X Y WA WB R JA JB SA SB dA dB δ *
        Real.exp (-(ε * Fintype.card (X × Y) / 3)) := by
  have h := labelFunctionProb_exists_labelNetScore_gt_le_mul (X := X) (Y := Y) (WA := WA)
    (WB := WB) (R := R) (JA := JA) (JB := JB) (KA := KA) (MA := MA) (KB := KB) (MB := MB)
    (s := s) hε hs hdA hdB hδ zero_le_one
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) + 1 = 3 by norm_num, one_pow,
    one_mul] at h
  exact h

end Net

end LabelInstrument

end NLQC.Core
