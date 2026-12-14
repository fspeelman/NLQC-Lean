module

public import NLQC.Core.CDQS.CDQS
public import NLQC.Core.Protocols.StateTests
public import NLQC.Core.Protocols.Teleportation
public import NLQC.Core.Protocols.Teleportation
public import NLQC.Core.Protocols.UnitaryErrorBasisTwirl
public import NLQC.Core.Protocols.Truncation

@[expose] public section

/-!
# CDQS and CDQS': the appendix `sec:CDQSproperties`
-/

namespace NLQC.Papers.BluhmComplexity

open Matrix NLQC NLQC.Core NLQC.Core.Broadcast
open scoped Kronecker ComplexOrder

variable {X Y S : Type} [Fintype S] [DecidableEq S]

theorem secretState_density (C : CDQS X Y S) (x : X) (y : Y) (s : S) :
    (C.secretState x y s).PosSemidef ∧ trace (C.secretState x y s) = 1 :=
  ⟨(C.isChannel_channel x y).posSemidef (posSemidef_single s), by
    rw [CDQS.secretState, (C.isChannel_channel x y).trace_eq, trace_single_eq_same]⟩

/-- **`thm:CDQStoCDQS'`**: CDQS gives CDQS' with the same protocol and errors. -/
theorem cdqs_to_cdqsPrime {C : CDQS X Y S} {f : X → Y → Bool} {ε δ : ℝ}
    (hc : C.Correct f ε) (hs : C.Secure f δ) : C.CorrectC f ε ∧ C.SecureC f δ := by
  constructor
  · intro x y hf
    obtain ⟨D, hD, herr⟩ := hc x y hf
    refine ⟨D, hD, fun s => ?_⟩
    have h1 := traceDist_apply_le_diamondError (D.comp (C.channel x y)) LinearMap.id
      (traceNorm_single_self s)
    have htr : trace (D (C.secretState x y s)) = 1 := by
      rw [hD.trace_eq, (secretState_density C x y s).2]
    have h2 := one_sub_re_le_traceDist_single htr s
    rw [traceDist_comm] at h2
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    unfold CDQS.secretState at h2 ⊢
    linarith
  · intro x y hf
    obtain ⟨σ, hσ, hσ1, herr⟩ := hs x y hf
    refine ⟨σ, hσ, hσ1, fun s => ?_⟩
    have h1 := traceDist_apply_le_diamondError (C.channel x y) (replaceMap σ)
      (traceNorm_single_self s)
    rw [replaceMap_apply, trace_single_eq_same, one_smul, traceDist_comm] at h1
    exact h1.trans herr

/-! ### `thm:CDQS'toCDQS`: the quantum one-time pad -/

section QuantumPad

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Alice's padded encoder: `|q⟩|r⟩ ↦ |S|^{-1/2} Σ_s W_s|q⟩ ⊗ A(|s⟩|r⟩) ⊗ |s⟩`, the key `s` kept in
her discarded register. -/
noncomputable def padEncA {MA EA RA : Type} (W : S → Matrix Q Q ℂ)
    (A : Matrix (MA × EA) (S × RA) ℂ) : Matrix ((Q × MA) × (S × EA)) (Q × RA) ℂ :=
  Matrix.of fun r p => invSqrtDim S * W r.2.1 r.1.1 p.1 * A (r.1.2, r.2.2) (r.2.1, p.2)

theorem isIsometry_padEncA {MA EA RA : Type} [Fintype MA] [Fintype EA] [Fintype RA]
    [DecidableEq RA] [Nonempty S] (W : S → Matrix Q Q ℂ) (hWu : ∀ s, (W s)ᴴ * W s = 1)
    {A : Matrix (MA × EA) (S × RA) ℂ} (hA : IsIsometry A) : IsIsometry (padEncA W A) := by
  unfold IsIsometry at hA ⊢
  ext ⟨q1, ra1⟩ ⟨q2, ra2⟩
  have hW : ∀ s, ∑ q', star (W s q' q1) * W s q' q2 = if q1 = q2 then 1 else 0 := fun s => by
    have := congrFun (congrFun (hWu s) q1) q2
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hAe : ∀ s, ∑ ma, ∑ ea, star (A (ma, ea) (s, ra1)) * A (ma, ea) (s, ra2) =
      if ra1 = ra2 then 1 else 0 := fun s => by
    have := congrFun (congrFun hA (s, ra1)) (s, ra2)
    simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] using this
  have e : ∀ s q' ma ea, star (padEncA W A ((q', ma), (s, ea)) (q1, ra1)) *
      padEncA W A ((q', ma), (s, ea)) (q2, ra2) = (invSqrtDim S * invSqrtDim S) *
        ((star (W s q' q1) * W s q' q2) *
          (star (A (ma, ea) (s, ra1)) * A (ma, ea) (s, ra2))) := fun s q' ma ea => by
    simp only [padEncA, Matrix.of_apply, star_mul', star_invSqrtDim]
    ring
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (γ := MA), e, ← Finset.mul_sum]
  have e2 : ∑ q', ∑ s, star (W s q' q1) * W s q' q2 *
      ∑ ea, ∑ ma, star (A (ma, ea) (s, ra1)) * A (ma, ea) (s, ra2) =
      ∑ _s : S, (if q1 = q2 then (1 : ℂ) else 0) * (if ra1 = ra2 then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← Finset.sum_mul, hW s', Finset.sum_comm, hAe s']
  rw [e2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    invSqrtDim_mul_self, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  by_cases h1 : q1 = q2 <;> by_cases h2 : ra1 = ra2 <;> simp [h1, h2]

/-- **The padded protocol** of `thm:CDQS'toCDQS`: Alice draws a key `s` (kept in her discarded
register), sends `W_s Q` and runs the CDQS' protocol on the secret `s`. One copy of the CDQS'
resource; the key ranges over a unitary error basis of `Q` (`|S| = d²`), so a single CDQS'
instance with secret type `S` replaces the paper's two `log d`-bit instances. -/
@[reducible] noncomputable def quantumPad [Nonempty S] (C : CDQS X Y S)
    (E : UnitaryErrorBasis Q S) :
    CDQS X Y Q where
  RA := C.RA
  RB := C.RB
  MA := Q × C.MA
  MB := C.MB
  EA := S × C.EA
  EB := C.EB
  resource := C.resource
  resource_unit := C.resource_unit
  encA x := padEncA E.W (C.encA x)
  encB := C.encB
  encA_isometry x := isIsometry_padEncA E.W E.conjTranspose_mul_self (C.encA_isometry x)
  encB_isometry := C.encB_isometry

variable [Nonempty S] (C : CDQS X Y S) (E : UnitaryErrorBasis Q S)

/-- The register regrouping `Q × (M_A × M_B) ≃ (Q × M_A) × M_B`. -/
abbrev padRegroup (Q MA MB : Type) : Q × (MA × MB) ≃ (Q × MA) × MB :=
  (Equiv.prodAssoc Q MA MB).symm

/-- The Stinespring shape of a padded protocol. -/
def padForm {MA MB EA EB : Type} (c : ℂ) (W : S → Matrix Q Q ℂ)
    (F : Matrix ((MA × MB) × (EA × EB)) S ℂ) :
    Matrix (((Q × MA) × MB) × ((S × EA) × EB)) Q ℂ :=
  Matrix.of fun r q => c * W r.2.1.1 r.1.1.1 q * F ((r.1.1.2, r.1.2), (r.2.1.2, r.2.2)) r.2.1.1

omit [DecidableEq Q] [Nonempty S] in
theorem channelOf_padForm {MA MB EA EB : Type} [Fintype MA] [Fintype MB] [Fintype EA]
    [Fintype EB] (c : ℂ) (W : S → Matrix Q Q ℂ) (F : Matrix ((MA × MB) × (EA × EB)) S ℂ)
    (Z : Matrix Q Q ℂ) :
    channelOf (padForm c W F) Z = ∑ s, (c * star c) •
      reindexMap (padRegroup Q MA MB)
        ((W s * Z * (W s)ᴴ) ⊗ₖ channelOf F (Matrix.single s s 1)) := by
  ext ⟨⟨q1, ma1⟩, mb1⟩ ⟨⟨q2, ma2⟩, mb2⟩
  simp only [channelOf_apply, ptraceB_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, reindexMap_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, padForm, Matrix.of_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.prodAssoc_apply, Matrix.single_apply, star_mul', ite_and]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

theorem quantumPad_stine (x : X) (y : Y) :
    ((quantumPad C E).stine x y : Matrix (((Q × C.MA) × C.MB) × ((S × C.EA) × C.EB)) Q ℂ) =
      padForm (invSqrtDim S) E.W (C.stine x y) := by
  ext ⟨⟨⟨q', ma⟩, mb⟩, ⟨⟨s, ea⟩, eb⟩⟩ q
  refine (CDQS.stine_apply (quantumPad C E) x y (q', ma) mb (s, ea) eb q).trans ?_
  simp only [padForm, Matrix.of_apply, CDQS.stine_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ra _ => Finset.sum_congr rfl fun rb _ => ?_
  change invSqrtDim S * E.W s q' q * C.encA x (ma, ea) (s, ra) * C.encB y (mb, eb) rb *
    C.resource (ra, rb) = _
  ring

/-- **The padded channel**: `N(Z) = |S|⁻¹ Σ_s W_s Z W_s† ⊗ ρ_M(s)`. -/
theorem quantumPad_channel_apply (x : X) (y : Y) (Z : Matrix Q Q ℂ) :
    (quantumPad C E).channel x y Z = ∑ s, (invSqrtDim S * invSqrtDim S) •
      reindexMap (padRegroup Q C.MA C.MB) ((E.W s * Z * (E.W s)ᴴ) ⊗ₖ C.secretState x y s) := by
  have h := channelOf_padForm (invSqrtDim S) E.W (C.stine x y) Z
  rw [star_invSqrtDim, ← quantumPad_stine] at h
  exact h

omit [Nonempty S] in
theorem isIsometry_errorBasis (s : S) : IsIsometry (E.W s) := E.conjTranspose_mul_self s

/-- **Security of the quantum one-time pad** (`thm:CDQS'toCDQS`, security): a `δ`-secure
CDQS' protocol with key space a unitary error basis gives a `δ`-secure CDQS protocol for `Q`
(the paper's `2δ` for two instances). -/
theorem quantumPad_secure [Nonempty Q] {f : X → Y → Bool} {δ : ℝ} (hs : C.SecureC f δ) :
    (quantumPad C E).Secure f δ := by
  intro x y hf
  obtain ⟨σ, hσ, hσ1, hd⟩ := hs x y hf
  set c2 : ℂ := invSqrtDim S * invSqrtDim S
  set e := padRegroup Q C.MA C.MB
  set σ' : Matrix ((Q × C.MA) × C.MB) ((Q × C.MA) × C.MB) ℂ :=
    reindexMap e (((Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ)) ⊗ₖ σ)
  have hdQ : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc2 : c2 * Fintype.card Q = (Fintype.card Q : ℂ)⁻¹ := by
    simp only [c2]
    rw [invSqrtDim_mul_self, card_errorBasis E]
    field_simp
  have hσ'psd : σ'.PosSemidef := by
    have h1 : ((Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ)).PosSemidef :=
      PosSemidef.one.smul (by positivity)
    exact (h1.kronecker hσ).submatrix _
  have hσ'1 : trace σ' = 1 := by
    simp only [σ', trace_reindexMap, trace_kronecker, trace_smul, trace_one, hσ1, smul_eq_mul,
      mul_one]
    exact inv_mul_cancel₀ hdQ
  refine ⟨σ', hσ'psd, hσ'1, ?_⟩
  have hB : ∀ Z : Matrix Q Q ℂ, replaceMap σ' Z =
      ∑ s, c2 • reindexMap e ((E.W s * Z * (E.W s)ᴴ) ⊗ₖ σ) := by
    intro Z
    have htw : ∑ s, c2 • (E.W s * Z * (E.W s)ᴴ) =
        (trace Z * (Fintype.card Q : ℂ)⁻¹) • (1 : Matrix Q Q ℂ) := by
      rw [← Finset.smul_sum, E.sum_mul_mul_conjTranspose, smul_smul, ← hc2]
      congr 1
      ring
    ext p q
    have hij := congrFun (congrFun htw (e.symm p).1) (e.symm q).1
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hij
    simp only [replaceMap_apply, σ', Matrix.smul_apply, Matrix.sum_apply, reindexMap_apply,
      Matrix.submatrix_apply, kroneckerMap_apply, smul_eq_mul]
    calc trace Z * ((Fintype.card Q : ℂ)⁻¹ * (1 : Matrix Q Q ℂ) (e.symm p).1 (e.symm q).1 *
          σ (e.symm p).2 (e.symm q).2)
        = (trace Z * (Fintype.card Q : ℂ)⁻¹ * (1 : Matrix Q Q ℂ) (e.symm p).1 (e.symm q).1) *
          σ (e.symm p).2 (e.symm q).2 := by ring
      _ = (∑ s, c2 * (E.W s * Z * (E.W s)ᴴ) (e.symm p).1 (e.symm q).1) *
          σ (e.symm p).2 (e.symm q).2 := by rw [hij]
      _ = _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by ring
  have key : (quantumPad C E).channel x y - replaceMap σ' = ∑ s, c2 •
      ((reindexMap e).comp ((appendMap (C.secretState x y s - σ)).comp (adConj (E.W s)))) := by
    apply LinearMap.ext
    intro Z
    rw [LinearMap.sub_apply]
    rw [quantumPad_channel_apply, hB, ← Finset.sum_sub_distrib, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext p q
    simp [kroneckerMap_apply, mul_sub]
    rfl
  have hnorm : ‖c2‖ = (Fintype.card S : ℝ)⁻¹ := by
    simp only [c2]
    rw [invSqrtDim_mul_self, norm_inv, Complex.norm_natCast]
  have hterm : ∀ s, diamondNorm (c2 •
      ((reindexMap e).comp ((appendMap (C.secretState x y s - σ)).comp (adConj (E.W s))))) ≤
        (Fintype.card S : ℝ)⁻¹ * (2 * δ) := by
    intro s
    rw [diamondNorm_smul, hnorm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (diamondNorm_channel_comp_le (isChannel_reindexMap e) _).trans
      ((diamondNorm_comp_channel_le (isChannel_adConj (isIsometry_errorBasis E s)) _).trans
        ((diamondNorm_appendMap_le _).trans ?_))
    have := hd s
    rw [traceDist_comm] at this
    unfold traceDist at this
    linarith
  unfold diamondError
  rw [key]
  have hS : (0 : ℝ) < Fintype.card S := by
    have : Nonempty S := ‹_›
    exact_mod_cast Fintype.card_pos
  calc diamondNorm (∑ s, c2 • ((reindexMap e).comp ((appendMap (C.secretState x y s - σ)).comp
        (adConj (E.W s))))) / 2
      ≤ (∑ _s : S, (Fintype.card S : ℝ)⁻¹ * (2 * δ)) / 2 :=
        div_le_div_of_nonneg_right ((diamondNorm_finsetSum_le _ _).trans
          (Finset.sum_le_sum fun s _ => hterm s)) (by norm_num)
    _ = δ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

/-- The controlled correction `Σ_s W_s† ⊗ |s⟩⟨s|`. -/
noncomputable def ctrlW (W : S → Matrix Q Q ℂ) : Matrix (Q × S) (Q × S) ℂ :=
  Matrix.of fun p r => if p.2 = r.2 then star (W p.2 r.1 p.1) else 0

omit [Nonempty S] in
theorem isIsometry_ctrlW (W : S → Matrix Q Q ℂ) (hW : ∀ s, W s * (W s)ᴴ = 1) :
    IsIsometry (ctrlW W) := by
  unfold IsIsometry
  ext ⟨q1, s1⟩ ⟨q2, s2⟩
  have hW : ∀ s, ∑ q', W s q1 q' * star (W s q2 q') = if q1 = q2 then 1 else 0 := fun s => by
    have := congrFun (congrFun (hW s) q1) q2
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [ctrlW, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, apply_ite star, star_star, star_zero, ite_mul, mul_ite, zero_mul,
    mul_zero, Matrix.one_apply]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_eq_single s1 (fun b _ hb => by simp [hb])
    (by simp)]
  by_cases h : s1 = s2
  · subst h
    simp only [↓reduceIte]
    rw [hW s1]
    by_cases hq : q1 = q2 <;> simp [hq]
  · simp [h]

omit [DecidableEq Q] [Nonempty S] in
/-- `Tr_S [C (Z ⊗ ω) C†] = Σ_s ω_{ss} W_s† Z W_s`. -/
theorem ptraceB_ctrlW (W : S → Matrix Q Q ℂ) (Z : Matrix Q Q ℂ) (ω : Matrix S S ℂ) :
    ptraceB Q S (ctrlW W * (Z ⊗ₖ ω) * (ctrlW W)ᴴ) = ∑ s, ω s s • ((W s)ᴴ * Z * W s) := by
  ext q1 q2
  simp only [ptraceB_apply, ctrlW, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, apply_ite star, star_star, star_zero, ite_mul, mul_ite,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => by ring

/-- **The referee's decoder**: the CDQS' decoder `D` on the messages, then the controlled
correction `W_{s'}†` and the key register discarded. -/
noncomputable def padDecoder {MA MB : Type} [Fintype MA] [Fintype MB] [DecidableEq MA]
    [DecidableEq MB] (W : S → Matrix Q Q ℂ)
    (D : Matrix (MA × MB) (MA × MB) ℂ →ₗ[ℂ] Matrix S S ℂ) :
    Matrix ((Q × MA) × MB) ((Q × MA) × MB) ℂ →ₗ[ℂ] Matrix Q Q ℂ :=
  (ptraceB Q S).comp ((adConj (ctrlW W)).comp ((kronMap LinearMap.id D).comp
    (reindexMap (padRegroup Q MA MB).symm)))

omit [Nonempty S] in
theorem isChannel_padDecoder {MA MB : Type} [Fintype MA] [Fintype MB] [DecidableEq MA]
    [DecidableEq MB] (W : S → Matrix Q Q ℂ) (hW : ∀ s, W s * (W s)ᴴ = 1)
    {D : Matrix (MA × MB) (MA × MB) ℂ →ₗ[ℂ] Matrix S S ℂ} (hD : IsChannel D) :
    IsChannel (padDecoder W D) := by
  have hB : IsChannel (ptraceB Q S) := by
    rw [ptraceB_eq_channelOf]
    exact isChannel_channelOf isIsometry_one
  exact hB.comp ((isChannel_adConj (isIsometry_ctrlW W hW)).comp
    ((isChannel_id.kronMap hD).comp (isChannel_reindexMap _)))

omit [Nonempty S] in
theorem padDecoder_apply {MA MB : Type} [Fintype MA] [Fintype MB] [DecidableEq MA]
    [DecidableEq MB] (W : S → Matrix Q Q ℂ)
    (D : Matrix (MA × MB) (MA × MB) ℂ →ₗ[ℂ] Matrix S S ℂ) (Z : Matrix Q Q ℂ)
    (τ : Matrix (MA × MB) (MA × MB) ℂ) :
    padDecoder W D (reindexMap (padRegroup Q MA MB) (Z ⊗ₖ τ)) =
      ∑ s, D τ s s • ((W s)ᴴ * Z * W s) := by
  have h : reindexMap (padRegroup Q MA MB).symm (reindexMap (padRegroup Q MA MB) (Z ⊗ₖ τ)) =
      Z ⊗ₖ τ := by
    ext p q; simp
  simp only [padDecoder, LinearMap.comp_apply, h, kronMap_kronecker, LinearMap.id_apply,
    adConj_apply, ptraceB_ctrlW]

/-- **Correctness of the quantum one-time pad** (`thm:CDQS'toCDQS`, correctness): an `ε`-correct
CDQS' protocol gives an `ε`-correct CDQS protocol (half-norm; the paper's `4ε` in full norm for
two instances of failure probability `ε` each). -/
theorem quantumPad_correct {f : X → Y → Bool} {ε : ℝ} (hc : C.CorrectC f ε) :
    (quantumPad C E).Correct f ε := by
  intro x y hf
  obtain ⟨D, hD, hsucc⟩ := hc x y hf
  refine ⟨padDecoder E.W D, isChannel_padDecoder E.W
    (fun s => mem_unitaryGroup_iff.mp (E.mem s)) hD, ?_⟩
  obtain ⟨c2, hc2def⟩ : ∃ c, c = invSqrtDim S * invSqrtDim S := ⟨_, rfl⟩
  have hS : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc2 : (Fintype.card S : ℂ) * c2 = 1 := by
    rw [hc2def, invSqrtDim_mul_self, mul_inv_cancel₀ hS]
  have hid : ∀ Z : Matrix Q Q ℂ, Z = ∑ s, ∑ s', (c2 * (if s' = s then 1 else 0)) •
      ((E.W s')ᴴ * E.W s * Z * ((E.W s')ᴴ * E.W s)ᴴ) := by
    intro Z
    simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, E.conjTranspose_mul_self, Matrix.one_mul, conjTranspose_one,
      Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hc2, one_smul]
  have h1 : ∀ Z : Matrix Q Q ℂ, padDecoder E.W D ((quantumPad C E).channel x y Z) =
      ∑ s, ∑ s', (c2 * D (C.secretState x y s) s' s') •
        ((E.W s')ᴴ * E.W s * Z * ((E.W s')ᴴ * E.W s)ᴴ) := by
    intro Z
    rw [quantumPad_channel_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, padDecoder_apply, Finset.smul_sum, ← hc2def]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [smul_smul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have key : (padDecoder E.W D).comp ((quantumPad C E).channel x y) - LinearMap.id =
      ∑ s, ∑ s', (c2 * (D (C.secretState x y s) s' s' - if s' = s then 1 else 0)) •
        adConj ((E.W s')ᴴ * E.W s) := by
    apply LinearMap.ext
    intro Z
    rw [LinearMap.sub_apply, LinearMap.comp_apply, h1, LinearMap.id_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, adConj_apply, mul_sub, sub_smul,
      Finset.sum_sub_distrib]
    congr 1
    exact hid Z
  have hnorm : ‖c2‖ = (Fintype.card S : ℝ)⁻¹ := by
    rw [hc2def, invSqrtDim_mul_self, norm_inv, Complex.norm_natCast]
  have hU : ∀ s s', IsIsometry ((E.W s')ᴴ * E.W s) := fun s s' => by
    have h : IsIsometry (E.W s')ᴴ := by
      unfold IsIsometry
      rw [conjTranspose_conjTranspose]
      exact mem_unitaryGroup_iff.mp (E.mem s')
    exact h.mul (isIsometry_errorBasis E s)
  have hsum : ∀ s, ∑ s', diamondNorm ((c2 * (D (C.secretState x y s) s' s' -
      if s' = s then 1 else 0)) • adConj ((E.W s')ᴴ * E.W s)) ≤
        (Fintype.card S : ℝ)⁻¹ * (2 * ε) := by
    intro s
    have hω := hD.posSemidef (secretState_density C x y s).1
    have hω1 : trace (D (C.secretState x y s)) = 1 := by
      rw [hD.trace_eq, (secretState_density C x y s).2]
    calc ∑ s', diamondNorm ((c2 * (D (C.secretState x y s) s' s' -
          if s' = s then 1 else 0)) • adConj ((E.W s')ᴴ * E.W s))
        ≤ ∑ s', ‖c2‖ * ‖D (C.secretState x y s) s' s' - if s' = s then 1 else 0‖ := by
          refine Finset.sum_le_sum fun s' _ => ?_
          rw [diamondNorm_smul, norm_mul]
          exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (diamondNorm_adConj_le_one (hU s s'))
      _ = ‖c2‖ * (2 * (1 - (D (C.secretState x y s) s s).re)) := by
          rw [← Finset.mul_sum, sum_norm_diag_sub_single hω hω1 s]
      _ ≤ (Fintype.card S : ℝ)⁻¹ * (2 * ε) := by
          rw [hnorm]
          have := hsucc s
          gcongr
          linarith
  unfold diamondError
  rw [key]
  calc diamondNorm (∑ s, ∑ s', (c2 * (D (C.secretState x y s) s' s' - if s' = s then 1 else 0)) •
        adConj ((E.W s')ᴴ * E.W s)) / 2
      ≤ (∑ _s : S, (Fintype.card S : ℝ)⁻¹ * (2 * ε)) / 2 := by
        refine div_le_div_of_nonneg_right ((diamondNorm_finsetSum_le _ _).trans
          (Finset.sum_le_sum fun s _ => ((diamondNorm_finsetSum_le _ _).trans (hsum s))))
          (by norm_num)
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        field_simp

/-- **`thm:CDQS'toCDQS`** (one instance, key space a unitary error basis of `Q`): an
`ε`-correct, `δ`-secure CDQS' protocol with secret type `S` gives an `ε`-correct, `δ`-secure
CDQS protocol for `Q` with the same resource (`quantumPad_resource`). -/
theorem cdqsPrime_to_cdqs [Nonempty Q] {f : X → Y → Bool} {ε δ : ℝ} (hc : C.CorrectC f ε)
    (hs : C.SecureC f δ) : (quantumPad C E).Correct f ε ∧ (quantumPad C E).Secure f δ :=
  ⟨quantumPad_correct C E hc, quantumPad_secure C E hs⟩

theorem quantumPad_resource : (quantumPad C E).resource = C.resource := rfl

end QuantumPad

end NLQC.Papers.BluhmComplexity
