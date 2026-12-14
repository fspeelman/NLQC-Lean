module

public import NLQC.Core.Entropy.Continuity
public import NLQC.Core.Protocols.GateTeleportation
public import NLQC.Papers.CleveMay.ControllableCorrelation
public import NLQC.Papers.WakakuwaSoedaMurao.ChoiCost
public import NLQC.Core.Models.ClassicalCommunication.CoherentConversion
public import NLQC.Core.Rigidity.FrozenDilation

@[expose] public section

/-!
# The Choi-state lower bound for exact LOSCC protocols

Source: Wakakuwa–Soeda–Murao, arXiv:1810.08447v2, section "Unitaries with no
trade-off": the converse `E(U) ≥ K(U)` "follows from the monotonicity of
entanglement under LOCC" for the input `|Φ⟩_{A R_A} |Φ⟩_{B R_B}`.

Single-shot version for one-round LOSCC with a pure resource: every protocol
implementing `U` exactly has `S(R) ≥ S(Choi(U))` (`choiEntropy_le_resourceEntropy`).

* `wEnt M = tr M · S(M / tr M)`: weighted entropy of a positive matrix;
  superadditive (`wEnt_add_le`, concavity of `S`), hence `∑ wEnt Mᵢ ≤ wEnt (∑ Mᵢ)`.
* `ent w = wEnt (Tr_A |w⟩⟨w|)`: weighted entanglement of a bipartite vector;
  equal on both sides (`ent_eq_ptraceB`).
* A local Kraus measurement does not increase the average entanglement
  (`sum_ent_kraus_left_le`, `sum_ent_kraus_right_le`), local isometries do not
  change it (`ent_kronecker_isometry`).
-/

namespace NLQC.Entropy

open Matrix hiding vonNeumannEntropy
open NLQC NLQC.Math
open scoped Kronecker ComplexOrder

section Weighted

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Weighted entropy `tr M · S(M / tr M)` of a positive matrix (`0` for `M = 0`). -/
noncomputable def wEnt (M : Matrix n n ℂ) : ℝ :=
  M.trace.re * vonNeumannEntropy ((((M.trace.re)⁻¹ : ℝ) : ℂ) • M)

omit [DecidableEq n] in
theorem re_trace_nonneg {M : Matrix n n ℂ} (hM : M.PosSemidef) : 0 ≤ M.trace.re :=
  (Complex.nonneg_iff.mp hM.trace_nonneg).1

omit [DecidableEq n] in
theorem trace_eq_ofReal_re {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    M.trace = ((M.trace.re : ℝ) : ℂ) :=
  Complex.ext rfl ((Complex.nonneg_iff.mp hM.trace_nonneg).2.symm)

omit [DecidableEq n] in
theorem isDensity_normalize {M : Matrix n n ℂ} (hM : M.PosSemidef) (h0 : M.trace.re ≠ 0) :
    IsDensity ((((M.trace.re)⁻¹ : ℝ) : ℂ) • M) := by
  refine ⟨hM.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (re_trace_nonneg hM))), ?_⟩
  rw [trace_smul, smul_eq_mul, trace_eq_ofReal_re hM, Complex.ofReal_re, ← Complex.ofReal_mul,
    inv_mul_cancel₀ h0, Complex.ofReal_one]

theorem wEnt_zero : wEnt (0 : Matrix n n ℂ) = 0 := by simp [wEnt]

omit [DecidableEq n] in
theorem eq_zero_of_re_trace_eq_zero {M : Matrix n n ℂ} (hM : M.PosSemidef) (h0 : M.trace.re = 0) :
    M = 0 := by
  rw [← hM.trace_eq_zero_iff, trace_eq_ofReal_re hM, h0, Complex.ofReal_zero]

/-- `wEnt (t ρ) = t S(ρ)` for a density matrix `ρ` and `t ≥ 0`. -/
theorem wEnt_smul {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) {t : ℝ} (ht : 0 ≤ t) :
    wEnt (((t : ℝ) : ℂ) • ρ) = t * vonNeumannEntropy ρ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [wEnt]
  · have htr : ((((t : ℝ) : ℂ) • ρ).trace).re = t := by
      rw [trace_smul, hρ.trace_eq]; simp
    rw [wEnt, htr, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne', Complex.ofReal_one,
      one_smul]

/-- **Superadditivity** (concavity of the entropy). -/
theorem wEnt_add_le {M N : Matrix n n ℂ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    wEnt M + wEnt N ≤ wEnt (M + N) := by
  have ha := re_trace_nonneg hM
  have hb := re_trace_nonneg hN
  rcases ha.eq_or_lt with ha0 | ha0
  · rw [eq_zero_of_re_trace_eq_zero hM ha0.symm, wEnt_zero, zero_add, zero_add]
  rcases hb.eq_or_lt with hb0 | hb0
  · rw [eq_zero_of_re_trace_eq_zero hN hb0.symm, wEnt_zero, add_zero, add_zero]
  set a := M.trace.re with ha_def
  set b := N.trace.re with hb_def
  set ρ := (((a⁻¹ : ℝ)) : ℂ) • M
  set σ := (((b⁻¹ : ℝ)) : ℂ) • N
  have hρ : IsDensity ρ := isDensity_normalize hM ha0.ne'
  have hσ : IsDensity σ := isDensity_normalize hN hb0.ne'
  have hab : 0 < a + b := by positivity
  set p := a / (a + b) with hp_def
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp_def, div_le_one hab]; linarith
  have hsum : M + N = (((a + b : ℝ)) : ℂ) • mix p ρ σ := by
    ext i j
    simp only [mix, ρ, σ, hp_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
    have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
    have hab' : ((a : ℂ) + b) ≠ 0 := by exact_mod_cast hab.ne'
    push_cast
    field_simp
    ring
  have hmix := vonNeumannEntropy_mix_ge hp0 hp1 hρ hσ
  rw [hsum, wEnt_smul (hρ.mix hp0 hp1 hσ) hab.le]
  have e1 : wEnt M = a * vonNeumannEntropy ρ := rfl
  have e2 : wEnt N = b * vonNeumannEntropy σ := rfl
  have e3 : a = (a + b) * p := by rw [hp_def]; field_simp
  have e4 : b = (a + b) * (1 - p) := by rw [hp_def]; field_simp; ring
  rw [e1, e2]
  nth_rewrite 1 [e3]
  nth_rewrite 2 [e4]
  nlinarith [mul_le_mul_of_nonneg_left hmix hab.le]

theorem sum_wEnt_le {ι : Type*} (s : Finset ι) {M : ι → Matrix n n ℂ} (hM : ∀ i, (M i).PosSemidef) :
    ∑ i ∈ s, wEnt (M i) ≤ wEnt (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wEnt_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs : (∑ j ∈ s, M j).PosSemidef := Matrix.posSemidef_sum s fun j _ => hM j
    linarith [wEnt_add_le (hM i) hs]

theorem wEnt_nonneg {M : Matrix n n ℂ} (hM : M.PosSemidef) : 0 ≤ wEnt M := by
  rcases (re_trace_nonneg hM).eq_or_lt with h0 | h0
  · rw [eq_zero_of_re_trace_eq_zero hM h0.symm, wEnt_zero]
  · exact mul_nonneg h0.le (vonNeumannEntropy_nonneg (isDensity_normalize hM h0.ne'))

/-- Conjugation by an isometry does not change the weighted entropy. -/
theorem wEnt_conj_isometry {M : Matrix n n ℂ} (hM : M.PosSemidef) {V : Matrix m n ℂ}
    (hV : Vᴴ * V = 1) : wEnt (V * M * Vᴴ) = wEnt M := by
  have htr : (V * M * Vᴴ).trace = M.trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  rcases (re_trace_nonneg hM).eq_or_lt with h0 | h0
  · rw [eq_zero_of_re_trace_eq_zero hM h0.symm, Matrix.mul_zero, Matrix.zero_mul, wEnt_zero,
      wEnt_zero]
  · rw [wEnt, wEnt, htr, ← Matrix.smul_mul, ← Matrix.mul_smul,
      vonNeumannEntropy_conj_isometry (isDensity_normalize hM h0.ne') hV]

end Weighted

section Vectors

variable {α β α' β' : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']

omit [DecidableEq α] [DecidableEq α'] in
/-- Cyclicity of the partial trace over the first factor. -/
theorem ptraceA_kronecker_one_mul (A : Matrix α' α ℂ) (C : Matrix α α' ℂ)
    (ρ : Matrix (α × β) (α × β) ℂ) :
    ptraceA α' β ((A ⊗ₖ (1 : Matrix β β ℂ)) * ρ * (C ⊗ₖ (1 : Matrix β β ℂ))) =
      ptraceA α β (((C * A) ⊗ₖ (1 : Matrix β β ℂ)) * ρ) := by
  ext b b'
  simp only [ptraceA_apply, Matrix.mul_apply, kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_mul]
  have h1 : ∀ a x, (∑ x₁ : β, ∑ x₂ : α, if x₁ = b' then A a x₂ * ρ (x₂, b) (x, x₁) * C x a else 0) =
      ∑ x₂, A a x₂ * ρ (x₂, b) (x, b') * C x a := fun a x => by
    rw [Finset.sum_eq_single b']
    · simp
    · intro y _ hy; simp [hy]
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun a _ => by ring

omit [DecidableEq β] [DecidableEq β'] in
/-- Cyclicity of the partial trace over the second factor. -/
theorem ptraceB_one_kronecker_mul (L : Matrix β' β ℂ) (C : Matrix β β' ℂ)
    (ρ : Matrix (α × β) (α × β) ℂ) :
    ptraceB α β' (((1 : Matrix α α ℂ) ⊗ₖ L) * ρ * ((1 : Matrix α α ℂ) ⊗ₖ C)) =
      ptraceB α β (((1 : Matrix α α ℂ) ⊗ₖ (C * L)) * ρ) := by
  ext a a'
  simp only [ptraceB_apply, Matrix.mul_apply, kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_mul, one_mul]
  have hL : ∀ b : β', (∑ x : α, ∑ x₁ : β, ∑ x₂ : α, ∑ x₃ : β, if a = x₂ then (if x = a' then
      L b x₃ * ρ (x₂, x₃) (x, x₁) * C x₁ b else 0) else 0) =
      ∑ x₁, ∑ x₃, L b x₃ * ρ (a, x₃) (a', x₁) * C x₁ b := fun b => by
    rw [Finset.sum_eq_single a']
    · refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · simp
    · intro y _ hy; simp [hy]
    · simp
  have hR : ∀ b : β, (∑ x : α, ∑ x₁ : β, if a = x then ∑ i, C b i * L i x₁ * ρ (x, x₁) (a', b)
      else 0) = ∑ x₁, ∑ i, C b i * L i x₁ * ρ (a, x₁) (a', b) := fun b => by
    rw [Finset.sum_eq_single a]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  simp only [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  exact Finset.sum_congr rfl fun b _ => by ring

omit [DecidableEq α'] in
/-- A local Kraus family on the first factor leaves the second marginal unchanged. -/
theorem sum_ptraceA_kraus {ι : Type*} [Fintype ι] (K : ι → Matrix α' α ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (ρ : Matrix (α × β) (α × β) ℂ) :
    ∑ i, ptraceA α' β ((K i ⊗ₖ (1 : Matrix β β ℂ)) * ρ * (K i ⊗ₖ (1 : Matrix β β ℂ))ᴴ) =
      ptraceA α β ρ := by
  simp only [conjTranspose_kronecker, conjTranspose_one, ptraceA_kronecker_one_mul]
  rw [← map_sum, ← Finset.sum_mul, ← NLQC.Core.sum_kronecker, hK, one_kronecker_one, Matrix.one_mul]

omit [DecidableEq β'] in
/-- A local Kraus family on the second factor leaves the first marginal unchanged. -/
theorem sum_ptraceB_kraus {ι : Type*} [Fintype ι] (L : ι → Matrix β' β ℂ)
    (hL : ∑ i, (L i)ᴴ * L i = 1) (ρ : Matrix (α × β) (α × β) ℂ) :
    ∑ i, ptraceB α β' (((1 : Matrix α α ℂ) ⊗ₖ L i) * ρ * ((1 : Matrix α α ℂ) ⊗ₖ L i)ᴴ) =
      ptraceB α β ρ := by
  simp only [conjTranspose_kronecker, conjTranspose_one, ptraceB_one_kronecker_mul]
  rw [← map_sum, ← Finset.sum_mul, ← NLQC.Core.kronecker_sum, hL, one_kronecker_one, Matrix.one_mul]

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem ptraceA_vecMulVec_eq_sum (w : α × β → ℂ) :
    ptraceA α β (vecMulVec w (star w)) =
      ∑ a, vecMulVec (fun b => w (a, b)) (star fun b => w (a, b)) := by
  ext b b'
  simp [Matrix.sum_apply, vecMulVec_apply]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem ptraceB_vecMulVec_eq_sum (w : α × β → ℂ) :
    ptraceB α β (vecMulVec w (star w)) =
      ∑ b, vecMulVec (fun a => w (a, b)) (star fun a => w (a, b)) := by
  ext a a'
  simp [Matrix.sum_apply, vecMulVec_apply]

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem posSemidef_ptraceA_vecMulVec (w : α × β → ℂ) :
    (ptraceA α β (vecMulVec w (star w))).PosSemidef := by
  rw [ptraceA_vecMulVec_eq_sum]
  exact Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_vecMulVec_self_star _

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem posSemidef_ptraceB_vecMulVec (w : α × β → ℂ) :
    (ptraceB α β (vecMulVec w (star w))).PosSemidef := by
  rw [ptraceB_vecMulVec_eq_sum]
  exact Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_vecMulVec_self_star _

/-- Weighted entanglement `‖w‖² · S(Tr_A |ŵ⟩⟨ŵ|)` of a bipartite vector. -/
noncomputable def ent (w : α × β → ℂ) : ℝ := wEnt (ptraceA α β (vecMulVec w (star w)))

omit [DecidableEq α] [DecidableEq β] in
theorem re_trace_ptraceA_vecMulVec (w : α × β → ℂ) :
    (ptraceA α β (vecMulVec w (star w))).trace.re = ∑ q, Complex.normSq (w q) := by
  rw [ptraceA_vecMulVec_eq_sum, trace_sum, Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [vecMulVec_apply, Complex.mul_conj]

omit [DecidableEq α] [DecidableEq β] in
theorem re_trace_ptraceB_vecMulVec (w : α × β → ℂ) :
    (ptraceB α β (vecMulVec w (star w))).trace.re = ∑ q, Complex.normSq (w q) := by
  rw [ptraceB_vecMulVec_eq_sum, trace_sum, Complex.re_sum, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [vecMulVec_apply, Complex.mul_conj]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem vecMulVec_real_smul (c : ℝ) (w : α × β → ℂ) :
    vecMulVec ((c : ℂ) • w) (star ((c : ℂ) • w)) = ((c ^ 2 : ℝ) : ℂ) • vecMulVec w (star w) := by
  ext p q
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply]
  push_cast
  ring

/-- Both marginals of a bipartite vector have the same weighted entropy. -/
theorem ent_eq_ptraceB (w : α × β → ℂ) : ent w = wEnt (ptraceB α β (vecMulVec w (star w))) := by
  set t := ∑ q, Complex.normSq (w q) with ht
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
  rcases ht0.eq_or_lt with h0 | h0
  · have hw : w = 0 := by
      funext q
      have := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => Complex.normSq_nonneg (w q)).mp h0.symm q
        (Finset.mem_univ _)
      simpa using this
    simp [ent, hw, wEnt]
  set c : ℝ := (Real.sqrt t)⁻¹
  have hc : c ^ 2 = t⁻¹ := by rw [inv_pow, Real.sq_sqrt ht0]
  have hu : IsUnitVector ((c : ℂ) • w) := by
    unfold IsUnitVector
    simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
      ← Finset.mul_sum]
    rw [← ht, ← sq, hc, inv_mul_cancel₀ h0.ne']
  have h := vonNeumannEntropy_ptraceA_pure hu
  rw [vecMulVec_real_smul, map_smul, map_smul, hc] at h
  unfold ent wEnt
  rw [re_trace_ptraceA_vecMulVec, re_trace_ptraceB_vecMulVec, ← ht, h]

omit [DecidableEq α'] in
/-- **A local measurement on the first factor does not increase the average
entanglement.** -/
theorem sum_ent_kraus_left_le {ι : Type*} [Fintype ι] (K : ι → Matrix α' α ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (w : α × β → ℂ) :
    ∑ i, ent ((K i ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w) ≤ ent w := by
  unfold ent
  refine (sum_wEnt_le _ fun i => posSemidef_ptraceA_vecMulVec _).trans_eq ?_
  simp only [vecMulVec_mulVec]
  rw [sum_ptraceA_kraus K hK]

/-- **A local measurement on the second factor does not increase the average
entanglement.** -/
theorem sum_ent_kraus_right_le {ι : Type*} [Fintype ι] (L : ι → Matrix β' β ℂ)
    (hL : ∑ i, (L i)ᴴ * L i = 1) (w : α × β → ℂ) :
    ∑ i, ent (((1 : Matrix α α ℂ) ⊗ₖ L i) *ᵥ w) ≤ ent w := by
  simp only [ent_eq_ptraceB]
  refine (sum_wEnt_le _ fun i => posSemidef_ptraceB_vecMulVec _).trans_eq ?_
  simp only [vecMulVec_mulVec]
  rw [sum_ptraceB_kraus L hL]

omit [DecidableEq α'] in
/-- Local isometries do not change the entanglement. -/
theorem ent_kronecker_isometry {D : Matrix α' α ℂ} (hD : Dᴴ * D = 1) {D' : Matrix β' β ℂ}
    (hD' : D'ᴴ * D' = 1) (w : α × β → ℂ) : ent ((D ⊗ₖ D') *ᵥ w) = ent w := by
  unfold ent
  rw [vecMulVec_mulVec, ptraceA_kronecker_conj hD, wEnt_conj_isometry
    (posSemidef_ptraceA_vecMulVec w) hD']

omit [DecidableEq α'] in
theorem sum_normSq_kraus_left {ι : Type*} [Fintype ι] (K : ι → Matrix α' α ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (w : α × β → ℂ) :
    ∑ i, ∑ q, Complex.normSq (((K i ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w) q) =
      ∑ q, Complex.normSq (w q) := by
  simp only [← re_trace_ptraceA_vecMulVec, vecMulVec_mulVec]
  rw [← Complex.re_sum, ← trace_sum, sum_ptraceA_kraus K hK]

omit [DecidableEq β'] in
theorem sum_normSq_kraus_right {ι : Type*} [Fintype ι] (L : ι → Matrix β' β ℂ)
    (hL : ∑ i, (L i)ᴴ * L i = 1) (w : α × β → ℂ) :
    ∑ i, ∑ q, Complex.normSq ((((1 : Matrix α α ℂ) ⊗ₖ L i) *ᵥ w) q) =
      ∑ q, Complex.normSq (w q) := by
  simp only [← re_trace_ptraceB_vecMulVec, vecMulVec_mulVec]
  rw [← Complex.re_sum, ← trace_sum, sum_ptraceB_kraus L hL]

omit [DecidableEq α'] [DecidableEq β'] in
theorem sum_normSq_kronecker_isometry {D : Matrix α' α ℂ} (hD : Dᴴ * D = 1)
    {D' : Matrix β' β ℂ} (hD' : D'ᴴ * D' = 1) (w : α × β → ℂ) :
    ∑ q, Complex.normSq (((D ⊗ₖ D') *ᵥ w) q) = ∑ q, Complex.normSq (w q) := by
  rw [← re_trace_ptraceA_vecMulVec, ← re_trace_ptraceA_vecMulVec, vecMulVec_mulVec,
    ptraceA_kronecker_conj hD, trace_mul_comm, ← Matrix.mul_assoc, hD', Matrix.one_mul]

omit [DecidableEq α] in
theorem ent_nonneg (w : α × β → ℂ) : 0 ≤ ent w := wEnt_nonneg (posSemidef_ptraceA_vecMulVec w)

end Vectors

section Product

variable {α₁ β₁ α₂ β₂ : Type*} [Fintype α₁] [DecidableEq α₁] [Fintype β₁] [DecidableEq β₁]
  [Fintype α₂] [DecidableEq α₂] [Fintype β₂] [DecidableEq β₂]

omit [DecidableEq α₁] [DecidableEq α₂] [Fintype β₁] [DecidableEq β₁] [Fintype β₂]
  [DecidableEq β₂] in
theorem ptraceA_vecMulVec_prodResource (u : α₁ × β₁ → ℂ) (γ : α₂ × β₂ → ℂ) :
    ptraceA (α₁ × α₂) (β₁ × β₂) (vecMulVec (NLQC.Core.prodResource u γ)
      (star (NLQC.Core.prodResource u γ))) =
      ptraceA α₁ β₁ (vecMulVec u (star u)) ⊗ₖ ptraceA α₂ β₂ (vecMulVec γ (star γ)) := by
  ext ⟨b₁, b₂⟩ ⟨b₁', b₂'⟩
  simp only [ptraceA_apply, vecMulVec_apply, NLQC.Core.prodResource, Pi.star_apply, star_mul',
    kronecker_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring

omit [DecidableEq α₁] [DecidableEq α₂] in
/-- **Entanglement of a product**: `E(u ⊗ γ) = ‖γ‖² S(u_B) + E(γ)` for a unit `u`. -/
theorem ent_prodResource {u : α₁ × β₁ → ℂ} (hu : IsUnitVector u) (γ : α₂ × β₂ → ℂ) :
    ent (NLQC.Core.prodResource u γ) = (∑ q, Complex.normSq (γ q)) *
      vonNeumannEntropy (ptraceA α₁ β₁ (vecMulVec u (star u))) + ent γ := by
  have hX := (IsDensity.vecMulVec hu).ptraceA
  set X := ptraceA α₁ β₁ (vecMulVec u (star u))
  set Y := ptraceA α₂ β₂ (vecMulVec γ (star γ))
  have hY : Y.PosSemidef := posSemidef_ptraceA_vecMulVec γ
  have ht : (∑ q, Complex.normSq (γ q)) = Y.trace.re := (re_trace_ptraceA_vecMulVec γ).symm
  unfold ent
  rw [ptraceA_vecMulVec_prodResource, ht]
  change wEnt (X ⊗ₖ Y) = Y.trace.re * vonNeumannEntropy X + wEnt Y
  rcases (re_trace_nonneg hY).eq_or_lt with h0 | h0
  · rw [eq_zero_of_re_trace_eq_zero hY h0.symm, kronecker_zero, wEnt_zero, wEnt_zero,
      trace_zero, Complex.zero_re, zero_mul, add_zero]
  have htr : (X ⊗ₖ Y).trace.re = Y.trace.re := by
    rw [trace_kronecker, hX.trace_eq, one_mul]
  have hŶ := isDensity_normalize hY h0.ne'
  rw [wEnt, htr, ← kronecker_smul, vonNeumannEntropy_kronecker hX hŶ, wEnt]
  ring

omit [DecidableEq α₁] in
/-- The entanglement of a unit vector is the entropy of its marginal. -/
theorem ent_of_unit {v : α₁ × β₁ → ℂ} (hv : IsUnitVector v) :
    ent v = vonNeumannEntropy (ptraceA α₁ β₁ (vecMulVec v (star v))) := by
  have hD := (IsDensity.vecMulVec hv).ptraceA
  unfold ent wEnt
  rw [hD.trace_eq]
  simp

omit [DecidableEq α₁] [Fintype β₁] [DecidableEq β₁] in
theorem ptraceA_vecMulVec_product (φ : α₁ → ℂ) (χ : β₁ → ℂ) :
    ptraceA α₁ β₁ (vecMulVec (fun q => φ q.1 * χ q.2) (star fun q => φ q.1 * χ q.2)) =
      ((∑ a, Complex.normSq (φ a) : ℝ) : ℂ) • vecMulVec χ (star χ) := by
  ext b b'
  simp only [ptraceA_apply, vecMulVec_apply, Pi.star_apply, star_mul', Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

end Product

section Frozen

open ClassicalCommunication

variable {ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB εA εB : Type}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB] [Fintype μA]
  [Fintype μB] [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB] [Fintype εA] [Fintype εB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA]
  [DecidableEq κB] [DecidableEq μA] [DecidableEq μB] [DecidableEq σA] [DecidableEq σB]
  [DecidableEq ηA] [DecidableEq ηB] [DecidableEq εA] [DecidableEq εB]

/-- **Frozen branches.** If a one-round protocol with classical outcomes implements
`U` exactly, every branch amplitude is `U ⊗ γ_{xyef}` for an environment vector
`γ_{xyef}`, and the branch weights `‖γ_{xyef}‖²` sum to one. -/
theorem exists_frozen_branches [Nonempty ιA] [Nonempty ιB]
    (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA ιB εA εB)
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ)
    (hex : P.operationalChannel = adConj U) :
    ∃ γ : σA → σB → ηA → ηB → εA × εB → ℂ,
      (∑ x, ∑ y, ∑ e, ∑ f, ∑ q, Complex.normSq (γ x y e f q)) = 1 ∧
      ∀ x y e f o u o' v i, P.branchAmplitude x y e f ((o, u), (o', v)) i =
        U (o, o') i * γ x y e f (u, v) := by
  have hUU : Uᴴ * U = 1 := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hU; exact hU
  have hUU' : U * Uᴴ = 1 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hU; exact hU
  have hF : channelOf (P.coherentProtocol.globalIsometry.submatrix
      (outputRegroup _ _ _ _) id) = adConj U := by
    rw [← hex, ← P.coherentProtocol_operationalChannel]; rfl
  obtain ⟨γ', hγ', hFγ⟩ := exists_frozen_unitary hUU hUU' hF
  have hentry : ∀ o u x y e o' v x' y' f i,
      (if x = x' ∧ y = y' then P.branchAmplitude x y e f ((o, u), (o', v)) i else 0) =
        U (o, o') i * γ' ((u, (x, (y, e))), (v, (x', (y', f)))) := by
    intro o u x y e o' v x' y' f i
    have h := congrFun (congrFun hFγ ((o, o'), ((u, (x, (y, e))), (v, (x', (y', f)))))) i
    rw [submatrix_apply, outputRegroup_apply, id, P.coherentProtocol_globalIsometry_apply] at h
    rw [h, Matrix.mul_apply, Finset.sum_eq_single (o, o')]
    · simp [mul_comm]
    · intro j _ hj
      rw [insertVector_apply, ite_eq_right (Ne.symm hj), zero_mul, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- a nonzero entry of `U`
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (ιA × ιB))
  obtain ⟨k₀, hk₀⟩ : ∃ k, U k i₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := congrFun (congrFun hUU i₀) i₀
    simp [Matrix.mul_apply, hcon] at this
  have hoff : ∀ u x y e v x' y' f, ¬ (x = x' ∧ y = y') →
      γ' ((u, (x, (y, e))), (v, (x', (y', f)))) = 0 := by
    intro u x y e v x' y' f hne
    have := hentry k₀.1 u x y e k₀.2 v x' y' f i₀
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hk₀
  refine ⟨fun x y e f q => γ' ((q.1, (x, (y, e))), (q.2, (x, (y, f)))), ?_, ?_⟩
  · let emb : σA × (σB × (ηA × (ηB × (εA × εB)))) ↪
        (εA × (σA × (σB × ηA))) × (εB × (σA × (σB × ηB))) :=
      ⟨fun t => ((t.2.2.2.2.1, (t.1, (t.2.1, t.2.2.1))), (t.2.2.2.2.2, (t.1, (t.2.1, t.2.2.2.1)))),
        by
          rintro ⟨x, y, e, f, u, v⟩ ⟨x', y', e', f', u', v'⟩ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, -, -, h6⟩⟩ := h
          subst h1 h2 h3 h4 h5 h6
          rfl⟩
    have h1 : ∑ q ∈ Finset.univ.map emb, Complex.normSq (γ' q) = ∑ q, Complex.normSq (γ' q) := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      rintro ⟨⟨u, x, y, e⟩, ⟨v, x', y', f⟩⟩ _ hq
      by_cases hd : x = x' ∧ y = y'
      · exfalso
        apply hq
        obtain ⟨rfl, rfl⟩ := hd
        exact Finset.mem_map.mpr ⟨(x, (y, (e, (f, (u, v))))), Finset.mem_univ _, rfl⟩
      · simp [hoff u x y e v x' y' f hd]
    rw [Finset.sum_map] at h1
    unfold IsUnitVector at hγ'
    rw [← hγ', ← h1]
    simp only [Fintype.sum_prod_type]
    rfl
  · intro x y e f o u o' v i
    have := hentry o u x y e o' v x y f i
    simpa using this

end Frozen

section Lift

variable {I R K E : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R] [Fintype K]
  [DecidableEq K] [Fintype E] [DecidableEq E]

/-- An operator on `(input, resource)` acting on `((reference, input), resource)`. -/
def liftKraus (M : Matrix K (I × R) ℂ) : Matrix (I × K) ((I × I) × R) ℂ :=
  ((1 : Matrix I I ℂ) ⊗ₖ M).submatrix id (Equiv.prodAssoc I I R)

/-- A decoder with output `(output, environment)` acting next to the reference. -/
def liftDec (D : Matrix (I × E) K ℂ) : Matrix ((I × I) × E) (I × K) ℂ :=
  ((1 : Matrix I I ℂ) ⊗ₖ D).submatrix (Equiv.prodAssoc I I E) id

omit [Fintype R] [DecidableEq K] in
theorem liftKraus_complete {ι : Type*} [Fintype ι] (M : ι → Matrix K (I × R) ℂ)
    (hM : ∑ i, (M i)ᴴ * M i = 1) : ∑ i, (liftKraus (M i))ᴴ * liftKraus (M i) = 1 := by
  simp only [liftKraus, conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  rw [← NLQC.Core.submatrix_sum, ← NLQC.Core.kronecker_sum, hM, one_kronecker_one,
    submatrix_one_equiv]

omit [Fintype K] [DecidableEq E] in
theorem liftDec_isometry {D : Matrix (I × E) K ℂ} (hD : Dᴴ * D = 1) :
    (liftDec D)ᴴ * liftDec D = 1 := by
  rw [liftDec, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hD, one_kronecker_one,
    submatrix_id_id]

end Lift

section Main

open ClassicalCommunication

variable {ιA ιB ρA ρB κA κB σA σB ηA ηB εA εB : Type}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
  [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB] [Fintype εA] [Fintype εB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA]
  [DecidableEq κB] [DecidableEq σA] [DecidableEq σB]
  [DecidableEq ηA] [DecidableEq ηB] [DecidableEq εA] [DecidableEq εB]
  (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB ηA ηB ιA ιB εA εB)

/-- The reference input `|Φ⟩_{R_A A} |Φ⟩_{R_B B}`, a product across Alice and Bob. -/
noncomputable def refInput (ιA ιB : Type) [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] : (ιA × ιA) × (ιB × ιB) → ℂ :=
  fun q => NLQC.Core.maxEntangled ιA q.1 * NLQC.Core.maxEntangled ιB q.2

/-- The branch `(x, y, e, f)` of the protocol applied to the reference input and
the resource, as a bipartite vector. -/
noncomputable def branchVec (x : σA) (y : σB) (e : ηA) (f : ηB) :
    ((ιA × ιA) × εA) × ((ιB × ιB) × εB) → ℂ :=
  ((liftDec (P.decA x y) * liftKraus (P.instrumentA.operator x e)) ⊗ₖ
    (liftDec (P.decB x y) * liftKraus (P.instrumentB.operator y f))) *ᵥ
      NLQC.Core.prodResource (refInput ιA ιB) P.resource

omit [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] [DecidableEq εA]
  [DecidableEq εB] in
theorem branchVec_apply (x : σA) (y : σB) (e : ηA) (f : ηB) (r o : ιA) (u : εA) (s o' : ιB)
    (v : εB) :
    branchVec P x y e f (((r, o), u), ((s, o'), v)) =
      NLQC.Core.invSqrtCard ιA * NLQC.Core.invSqrtCard ιB *
        P.branchAmplitude x y e f ((o, u), (o', v)) (r, s) := by
  rw [FiniteClassicalProtocol.branchAmplitude, globalIsometry_entry]
  simp only [branchVec, refInput, liftDec, liftKraus, NLQC.Core.prodResource,
    NLQC.Core.maxEntangled, Matrix.mulVec, dotProduct, Matrix.mul_apply, kronecker_apply,
    submatrix_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, id]
  simp [mul_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mul_sum, Finset.sum_mul]
  rw [NLQC.Core.sum_comm₄, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem isUnitVector_refInput [Nonempty ιA] [Nonempty ιB] : IsUnitVector (refInput ιA ιB) := by
  have hA := NLQC.Core.isUnitVector_maxEntangled' (A := ιA)
  have hB := NLQC.Core.isUnitVector_maxEntangled' (A := ιB)
  unfold IsUnitVector at *
  simp only [refInput, Complex.normSq_mul, Fintype.sum_prod_type (f := fun q =>
    Complex.normSq (NLQC.Core.maxEntangled ιA q.1) *
      Complex.normSq (NLQC.Core.maxEntangled ιB q.2))]
  rw [← Finset.sum_mul_sum, hA, hB, one_mul]

omit [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] [DecidableEq εA]
  [DecidableEq εB] in
/-- The initial state `Φ_{R_A A} ⊗ Φ_{R_B B} ⊗ η` has entanglement `S(η)`. -/
theorem ent_initial [Nonempty ιA] [Nonempty ιB] :
    ent (NLQC.Core.prodResource (refInput ιA ιB) P.resource) =
      NLQC.Core.resourceEntropy P.resource := by
  rw [ent_prodResource isUnitVector_refInput, ent_of_unit P.resource_unit,
    vonNeumannEntropy_ptraceA_pure P.resource_unit,
    NLQC.Papers.CleveMay.vonNeumannEntropy_ptraceB_eq_resourceEntropy]
  have h0 : vonNeumannEntropy (ptraceA (ιA × ιA) (ιB × ιB)
      (vecMulVec (refInput ιA ιB) (star (refInput ιA ιB)))) = 0 := by
    have hA := NLQC.Core.isUnitVector_maxEntangled' (A := ιA)
    unfold IsUnitVector at hA
    rw [show refInput ιA ιB = fun q => NLQC.Core.maxEntangled ιA q.1 *
      NLQC.Core.maxEntangled ιB q.2 from rfl, ptraceA_vecMulVec_product, hA, Complex.ofReal_one,
      one_smul, vonNeumannEntropy_pure NLQC.Core.isUnitVector_maxEntangled']
  rw [h0, mul_zero, zero_add]

/-- Alice's lifted Kraus operators, indexed by outcome and Kraus label. -/
noncomputable def krausA' (p : σA × ηA) : Matrix (ιA × (κA × Unit)) ((ιA × ιA) × ρA) ℂ :=
  liftKraus (P.instrumentA.operator p.1 p.2)

/-- Bob's lifted Kraus operators. -/
noncomputable def krausB' (p : σB × ηB) : Matrix (ιB × (κB × Unit)) ((ιB × ιB) × ρB) ℂ :=
  liftKraus (P.instrumentB.operator p.1 p.2)

omit [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] [DecidableEq εA]
  [DecidableEq εB] in
theorem krausA'_complete : ∑ p, (krausA' P p)ᴴ * krausA' P p = 1 := by
  refine liftKraus_complete (fun p : σA × ηA => P.instrumentA.operator p.1 p.2) ?_
  rw [Fintype.sum_prod_type]; exact P.instrumentA.normalized

omit [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] [DecidableEq εA]
  [DecidableEq εB] in
theorem krausB'_complete : ∑ p, (krausB' P p)ᴴ * krausB' P p = 1 := by
  refine liftKraus_complete (fun p : σB × ηB => P.instrumentB.operator p.1 p.2) ?_
  rw [Fintype.sum_prod_type]; exact P.instrumentB.normalized

omit [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] [DecidableEq εA]
  [DecidableEq εB] in
/-- A branch vector is a local isometry applied to a measured branch. -/
theorem branchVec_eq (x : σA) (y : σB) (e : ηA) (f : ηB) :
    branchVec P x y e f = (liftDec (P.decA x y) ⊗ₖ liftDec (P.decB x y)) *ᵥ
      (((1 : Matrix (ιA × (κA × Unit)) (ιA × (κA × Unit)) ℂ) ⊗ₖ krausB' P (y, f)) *ᵥ
        ((krausA' P (x, e) ⊗ₖ (1 : Matrix ((ιB × ιB) × ρB) ((ιB × ιB) × ρB) ℂ)) *ᵥ
          NLQC.Core.prodResource (refInput ιA ιB) P.resource)) := by
  simp only [branchVec, krausA', krausB', mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]

omit [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] [DecidableEq εA] in
/-- **Local measurements and decoders do not increase the entanglement**: the
branches of the protocol on `Φ ⊗ Φ ⊗ η` carry total entanglement at most `S(η)`. -/
theorem sum_ent_branchVec_le [Nonempty ιA] [Nonempty ιB] :
    ∑ x, ∑ y, ∑ e, ∑ f, ent (branchVec P x y e f) ≤ NLQC.Core.resourceEntropy P.resource := by
  set ψ := NLQC.Core.prodResource (refInput ιA ιB) P.resource
  have hbr : ∀ x y e f, ent (branchVec P x y e f) =
      ent (((1 : Matrix (ιA × (κA × Unit)) (ιA × (κA × Unit)) ℂ) ⊗ₖ krausB' P (y, f)) *ᵥ
        ((krausA' P (x, e) ⊗ₖ (1 : Matrix ((ιB × ιB) × ρB) ((ιB × ιB) × ρB) ℂ)) *ᵥ ψ)) :=
    fun x y e f => by
      rw [branchVec_eq, ent_kronecker_isometry (liftDec_isometry (P.decA_isometry x y))
        (liftDec_isometry (P.decB_isometry x y))]
  simp only [hbr]
  rw [← ent_initial P]
  calc ∑ x, ∑ y, ∑ e, ∑ f, ent (((1 : Matrix (ιA × (κA × Unit)) (ιA × (κA × Unit)) ℂ) ⊗ₖ
        krausB' P (y, f)) *ᵥ ((krausA' P (x, e) ⊗ₖ
          (1 : Matrix ((ιB × ιB) × ρB) ((ιB × ιB) × ρB) ℂ)) *ᵥ ψ))
      = ∑ p : σA × ηA, ∑ q : σB × ηB, ent (((1 : Matrix (ιA × (κA × Unit))
        (ιA × (κA × Unit)) ℂ) ⊗ₖ krausB' P q) *ᵥ ((krausA' P p ⊗ₖ
          (1 : Matrix ((ιB × ιB) × ρB) ((ιB × ιB) × ρB) ℂ)) *ᵥ ψ)) := by
        simp only [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ ≤ ∑ p : σA × ηA, ent ((krausA' P p ⊗ₖ
          (1 : Matrix ((ιB × ιB) × ρB) ((ιB × ιB) × ρB) ℂ)) *ᵥ ψ) :=
        Finset.sum_le_sum fun p _ => sum_ent_kraus_right_le _ (krausB'_complete P) _
    _ ≤ ent ψ := sum_ent_kraus_left_le _ (krausA'_complete P) ψ

omit [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] [DecidableEq εA]
  [DecidableEq εB] in
/-- The branch weights sum to one. -/
theorem sum_normSq_branchVec [Nonempty ιA] [Nonempty ιB] :
    ∑ x, ∑ y, ∑ e, ∑ f, ∑ q, Complex.normSq (branchVec P x y e f q) = 1 := by
  set ψ := NLQC.Core.prodResource (refInput ιA ιB) P.resource
  have hψ : IsUnitVector ψ := NLQC.Core.isUnitVector_prodResource isUnitVector_refInput
    P.resource_unit
  calc ∑ x, ∑ y, ∑ e, ∑ f, ∑ q, Complex.normSq (branchVec P x y e f q)
      = ∑ x, ∑ y, ∑ e, ∑ f, ∑ q, Complex.normSq ((((1 : Matrix (ιA × (κA × Unit))
        (ιA × (κA × Unit)) ℂ) ⊗ₖ krausB' P (y, f)) *ᵥ ((krausA' P (x, e) ⊗ₖ
          (1 : Matrix ((ιB × ιB) × ρB) ((ιB × ιB) × ρB) ℂ)) *ᵥ ψ)) q) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by
            rw [branchVec_eq, sum_normSq_kronecker_isometry
              (liftDec_isometry (P.decA_isometry x y)) (liftDec_isometry (P.decB_isometry x y))]
    _ = ∑ x, ∑ y, ∑ e, ∑ f, ∑ q, Complex.normSq ((((1 : Matrix (ιA × (κA × Unit))
        (ιA × (κA × Unit)) ℂ) ⊗ₖ krausB' P (y, f)) *ᵥ ((krausA' P (x, e) ⊗ₖ
          (1 : Matrix ((ιB × ιB) × ρB) ((ιB × ιB) × ρB) ℂ)) *ᵥ ψ)) q) := rfl
    _ = ∑ p : σA × ηA, ∑ r : σB × ηB, ∑ q, Complex.normSq ((((1 : Matrix (ιA × (κA × Unit))
        (ιA × (κA × Unit)) ℂ) ⊗ₖ krausB' P r) *ᵥ ((krausA' P p ⊗ₖ
          (1 : Matrix ((ιB × ιB) × ρB) ((ιB × ιB) × ρB) ℂ)) *ᵥ ψ)) q) := by
        simp only [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ p : σA × ηA, ∑ q, Complex.normSq (((krausA' P p ⊗ₖ
          (1 : Matrix ((ιB × ιB) × ρB) ((ιB × ιB) × ρB) ℂ)) *ᵥ ψ) q) :=
        Finset.sum_congr rfl fun p _ => sum_normSq_kraus_right _ (krausB'_complete P) _
    _ = 1 := by rw [sum_normSq_kraus_left _ (krausA'_complete P) ψ]; exact hψ

/-- **Wakakuwa–Soeda–Murao converse, single-shot.** Every one-round LOSCC
protocol with a pure resource that implements a unitary `U` exactly has
`S(R) ≥ S(Choi(U))`, the entanglement entropy of the Choi state of `U` across
Alice and Bob. -/
theorem choiEntropy_le_resourceEntropy [Nonempty ιA] [Nonempty ιB]
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ)
    (hex : P.operationalChannel = adConj U) :
    NLQC.Core.choiEntropy U ≤ NLQC.Core.resourceEntropy P.resource := by
  obtain ⟨γ, hγsum, hγ⟩ := exists_frozen_branches P hU hex
  have hchoi := NLQC.Core.isUnitVector_choiVector hU
  have hw : ∀ x y e f, branchVec P x y e f =
      NLQC.Core.prodResource (NLQC.Core.choiVector U) (γ x y e f) := by
    intro x y e f
    funext ⟨⟨⟨r, o⟩, u⟩, ⟨⟨s, o'⟩, v⟩⟩
    rw [branchVec_apply, hγ]
    simp only [NLQC.Core.prodResource, NLQC.Core.choiVector]
    ring
  have hS : vonNeumannEntropy (ptraceA (ιA × ιA) (ιB × ιB) (vecMulVec (NLQC.Core.choiVector U)
      (star (NLQC.Core.choiVector U)))) = NLQC.Core.choiEntropy U := by
    rw [vonNeumannEntropy_ptraceA_pure hchoi,
      NLQC.Papers.CleveMay.vonNeumannEntropy_ptraceB_eq_resourceEntropy]
    rfl
  -- lower: every branch carries at least its weight times the Choi entropy
  have hlow : NLQC.Core.choiEntropy U ≤ ∑ x, ∑ y, ∑ e, ∑ f, ent (branchVec P x y e f) := by
    calc NLQC.Core.choiEntropy U
        = ∑ x, ∑ y, ∑ e, ∑ f, (∑ q, Complex.normSq (γ x y e f q)) * NLQC.Core.choiEntropy U := by
          simp only [← Finset.sum_mul, hγsum, one_mul]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_
          rw [hw, ent_prodResource hchoi, hS]
          linarith [ent_nonneg (γ x y e f)]
  have hup := sum_ent_branchVec_le P
  linarith

end Main

/-- [WSM]'s converse, single shot: `NLQC.Papers.WakakuwaSoedaMurao.ChoiLowerBound`. -/
theorem choiLowerBound : NLQC.Papers.WakakuwaSoedaMurao.ChoiLowerBound :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hU P hex =>
    choiEntropy_le_resourceEntropy P hU hex

end NLQC.Entropy
