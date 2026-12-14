module

public import NLQC.Core.Localization.MeasurementInterface
public import NLQC.Math.PartialIsometry

@[expose] public section

/-!
# Localizers under local channels on the resource; compression to `d × d` resources
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication
open scoped Kronecker ComplexOrder

/-! ### Kraus pullback of local POVMs -/

section KrausPOVM

variable {ι ρ ρ' σ τ : Type*} [Fintype ι] [Fintype ρ] [Fintype ρ'] [Fintype σ] [Fintype τ]
  [DecidableEq ι] [DecidableEq ρ] [DecidableEq ρ']

/-- The POVM `Σ_t (1 ⊗ K_t)† E_x (1 ⊗ K_t)` on `ι × ρ'`: the local channel with Kraus
operators `K_t : ℂ^{ρ'} → ℂ^ρ` on the resource register, followed by the POVM `E`. -/
noncomputable def krausPOVM (K : τ → Matrix ρ ρ' ℂ) (hK : ∑ t, (K t)ᴴ * K t = 1)
    (P : FinitePOVM (ι × ρ) σ) : FinitePOVM (ι × ρ') σ where
  effect x := ∑ t, ((1 : Matrix ι ι ℂ) ⊗ₖ K t)ᴴ * P.effect x * ((1 : Matrix ι ι ℂ) ⊗ₖ K t)
  positive x := Matrix.posSemidef_sum _ fun t _ => (P.positive x).conjTranspose_mul_mul_same _
  normalized := by
    rw [Finset.sum_comm]
    simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum, P.normalized, Matrix.mul_one,
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    rw [← kronecker_sum, hK, one_kronecker_one]

end KrausPOVM

section KrausScheme

variable {ιA ιB ρA ρB ρA' ρB' σA σB τA τB δ : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype ρA'] [Fintype ρB']
variable [Fintype σA] [Fintype σB] [Fintype τA] [Fintype τB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq ρA']
  [DecidableEq ρB']

/-- The scheme whose parties first apply local channels with Kraus operators `K_A`, `K_B` to
their resource registers and then perform the measurements of `L`; same referee. -/
noncomputable def krausScheme (KA : τA → Matrix ρA ρA' ℂ) (hKA : ∑ t, (KA t)ᴴ * KA t = 1)
    (KB : τB → Matrix ρB ρB' ℂ) (hKB : ∑ s, (KB s)ᴴ * KB s = 1)
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) :
    FiniteLocalizationScheme ιA ιB ρA' ρB' σA σB δ where
  povmA := krausPOVM KA hKA L.povmA
  povmB := krausPOVM KB hKB L.povmB
  report := L.report

omit [Fintype ρA] [Fintype ρB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq ρA']
  [DecidableEq ρB'] in
/-- Local operators on the resource registers move through the resource insertion:
`((1 ⊗ K) ⊗ (1 ⊗ K')) J_{γ'} = J_{(K ⊗ K')γ'}`. -/
theorem kronecker_one_mul_insertResource (K : Matrix ρA ρA' ℂ) (K' : Matrix ρB ρB' ℂ)
    (γ : ρA' × ρB' → ℂ) :
    ((1 : Matrix ιA ιA ℂ) ⊗ₖ K) ⊗ₖ ((1 : Matrix ιB ιB ℂ) ⊗ₖ K') * insertResource ιA ιB γ =
      insertResource ιA ιB ((K ⊗ₖ K') *ᵥ γ) := by
  ext p q
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    insertResource_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single q.1 (fun a _ ha => by simp [ha]) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single q.2 (fun b _ hb => by simp [hb]) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [ite_true]
  ring

omit [DecidableEq ιA] [DecidableEq ιB] in
/-- Conjugating a Kronecker product by a Kronecker product. -/
theorem kronecker_conj_kronecker {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n]
    [Fintype n'] (A : Matrix m m' ℂ) (B : Matrix n n' ℂ) (E : Matrix m m ℂ) (F : Matrix n n ℂ) :
    (Aᴴ * E * A) ⊗ₖ (Bᴴ * F * B) = (A ⊗ₖ B)ᴴ * (E ⊗ₖ F) * (A ⊗ₖ B) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- **Kraus pullback of a pair effect**: the pair effect of the pulled-back scheme with `γ'`
is the sum of the pair effects of `L` with the resources `(K_t ⊗ K'_s) γ'`. -/
theorem pairEffect_krausScheme (KA : τA → Matrix ρA ρA' ℂ) (hKA : ∑ t, (KA t)ᴴ * KA t = 1)
    (KB : τB → Matrix ρB ρB' ℂ) (hKB : ∑ s, (KB s)ᴴ * KB s = 1)
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) (γ : ρA' × ρB' → ℂ) (x : σA) (y : σB) :
    pairEffect (krausScheme KA hKA KB hKB L) γ x y =
      ∑ t, ∑ s, pairEffect L ((KA t ⊗ₖ KB s) *ᵥ γ) x y := by
  have hk : (krausScheme KA hKA KB hKB L).povmA.effect x ⊗ₖ
      (krausScheme KA hKA KB hKB L).povmB.effect y =
        ∑ t, ∑ s, (((1 : Matrix ιA ιA ℂ) ⊗ₖ KA t) ⊗ₖ ((1 : Matrix ιB ιB ℂ) ⊗ₖ KB s))ᴴ *
          (L.povmA.effect x ⊗ₖ L.povmB.effect y) *
            (((1 : Matrix ιA ιA ℂ) ⊗ₖ KA t) ⊗ₖ ((1 : Matrix ιB ιB ℂ) ⊗ₖ KB s)) := by
    simp only [krausScheme, krausPOVM]
    rw [sum_kronecker]
    simp only [kronecker_sum, kronecker_conj_kronecker]
  simp only [pairEffect, hk, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  rw [← kronecker_one_mul_insertResource, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype ρA'] [Fintype ρB'] [DecidableEq ρA'] [DecidableEq ρB'] in
/-- The pair effect as a linear function of the resource density matrix `|γ⟩⟨γ|`. -/
theorem pairEffect_apply_pureState (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ)
    (γ : ρA × ρB → ℂ) (x : σA) (y : σB) (q q' : ιA × ιB) :
    pairEffect L γ x y q q' = ∑ a : ρA × ρB, ∑ b : ρA × ρB, pureState γ b a *
      (L.povmA.effect x (q.1, a.1) (q'.1, b.1) * L.povmB.effect y (q.2, a.2) (q'.2, b.2)) := by
  rw [pairEffect_apply]
  simp only [Fintype.sum_prod_type, pureState_apply]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

omit [Fintype ρA'] [Fintype ρB'] [DecidableEq ρA'] [DecidableEq ρB'] in
/-- Pair effects depend only on the resource density matrix: if
`Σ_i |η_i⟩⟨η_i| = |γ⟩⟨γ|`, the pair effects of the `η_i` add up to that of `γ`. -/
theorem sum_pairEffect_of_sum_pureState {T : Type*} [Fintype T]
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) {η : T → ρA × ρB → ℂ}
    {γ : ρA × ρB → ℂ} (h : ∑ i, pureState (η i) = pureState γ) (x : σA) (y : σB) :
    ∑ i, pairEffect L (η i) x y = pairEffect L γ x y := by
  ext q q'
  rw [Matrix.sum_apply]
  simp only [pairEffect_apply_pureState]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, ← h, Matrix.sum_apply]

/-- **The pulled-back scheme has the same pair effects** when the local channels map
`|γ'⟩⟨γ'|` to `|γ⟩⟨γ|`. -/
theorem pairEffect_krausScheme_eq (KA : τA → Matrix ρA ρA' ℂ)
    (hKA : ∑ t, (KA t)ᴴ * KA t = 1) (KB : τB → Matrix ρB ρB' ℂ)
    (hKB : ∑ s, (KB s)ᴴ * KB s = 1) (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ)
    {γ' : ρA' × ρB' → ℂ} {γ : ρA × ρB → ℂ}
    (hγ : ∑ t, ∑ s, pureState ((KA t ⊗ₖ KB s) *ᵥ γ') = pureState γ) (x : σA) (y : σB) :
    pairEffect (krausScheme KA hKA KB hKB L) γ' x y = pairEffect L γ x y := by
  rw [pairEffect_krausScheme, ← sum_pairEffect_of_sum_pureState L
    (η := fun p : τA × τB => (KA p.1 ⊗ₖ KB p.2) *ᵥ γ') (by rwa [Fintype.sum_prod_type]) x y,
    Fintype.sum_prod_type]

/-- **Local channels on the resource are absorbed into the measurements**: the effective POVM
of the pulled-back scheme with `γ'` is that of `L` with `γ`. -/
theorem localizationEffect_krausScheme [DecidableEq δ] (KA : τA → Matrix ρA ρA' ℂ)
    (hKA : ∑ t, (KA t)ᴴ * KA t = 1) (KB : τB → Matrix ρB ρB' ℂ)
    (hKB : ∑ s, (KB s)ᴴ * KB s = 1) (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ)
    {γ' : ρA' × ρB' → ℂ} {γ : ρA × ρB → ℂ}
    (hγ : ∑ t, ∑ s, pureState ((KA t ⊗ₖ KB s) *ᵥ γ') = pureState γ) :
    localizationEffect (krausScheme KA hKA KB hKB L) γ' = localizationEffect L γ := by
  funext k
  simp only [localizationEffect_eq_sum_pairEffect, pairEffect_krausScheme_eq KA hKA KB hKB L hγ]
  rfl

/-- The same for a stochastic referee. -/
theorem stochasticEffect_krausScheme (KA : τA → Matrix ρA ρA' ℂ)
    (hKA : ∑ t, (KA t)ᴴ * KA t = 1) (KB : τB → Matrix ρB ρB' ℂ)
    (hKB : ∑ s, (KB s)ᴴ * KB s = 1) (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ)
    (p : σA → σB → δ → ℝ) {γ' : ρA' × ρB' → ℂ} {γ : ρA × ρB → ℂ}
    (hγ : ∑ t, ∑ s, pureState ((KA t ⊗ₖ KB s) *ᵥ γ') = pureState γ) :
    stochasticEffect (krausScheme KA hKA KB hKB L) p γ' = stochasticEffect L p γ := by
  funext k
  simp only [stochasticEffect, pairEffect_krausScheme_eq KA hKA KB hKB L hγ]

theorem LocalizesPOVM.krausScheme [DecidableEq δ] {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ}
    {γ : ρA × ρB → ℂ} {E : δ → Matrix (ιA × ιB) (ιA × ιB) ℂ} (h : LocalizesPOVM L γ E)
    (KA : τA → Matrix ρA ρA' ℂ) (hKA : ∑ t, (KA t)ᴴ * KA t = 1) (KB : τB → Matrix ρB ρB' ℂ)
    (hKB : ∑ s, (KB s)ᴴ * KB s = 1) {γ' : ρA' × ρB' → ℂ}
    (hγ : ∑ t, ∑ s, pureState ((KA t ⊗ₖ KB s) *ᵥ γ') = pureState γ) :
    LocalizesPOVM (NLQC.Core.krausScheme KA hKA KB hKB L) γ' E := by
  rw [localizesPOVM_iff] at h ⊢
  rw [localizationEffect_krausScheme KA hKA KB hKB L hγ, h]

theorem LocalizesPOVMStochastic.krausScheme [Fintype δ]
    {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ} {p : σA → σB → δ → ℝ}
    {γ : ρA × ρB → ℂ} {E : δ → Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (h : LocalizesPOVMStochastic L p γ E)
    (KA : τA → Matrix ρA ρA' ℂ) (hKA : ∑ t, (KA t)ᴴ * KA t = 1) (KB : τB → Matrix ρB ρB' ℂ)
    (hKB : ∑ s, (KB s)ᴴ * KB s = 1) {γ' : ρA' × ρB' → ℂ}
    (hγ : ∑ t, ∑ s, pureState ((KA t ⊗ₖ KB s) *ᵥ γ') = pureState γ) :
    LocalizesPOVMStochastic (NLQC.Core.krausScheme KA hKA KB hKB L) p γ' E :=
  ⟨h.1, h.2.1, by rw [stochasticEffect_krausScheme KA hKA KB hKB L p hγ, h.2.2]⟩

end KrausScheme

/-! ### Local isometries and partial isometries -/

section Isometry

variable {ιA ιB ρA ρB ρA' ρB' σA σB δ : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype ρA'] [Fintype ρB']
variable [Fintype σA] [Fintype σB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq ρA']
  [DecidableEq ρB']

omit [Fintype ρA] [Fintype ρB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq ρA']
  [DecidableEq ρB'] in
theorem pureState_zero : pureState (0 : ρA × ρB → ℂ) = 0 := by
  ext a b
  simp

/-- The scheme pulled back along local isometries `V_A : ℂ^{ρA'} → ℂ^{ρA}`,
`V_B : ℂ^{ρB'} → ℂ^{ρB}` (`V† V = 1`): measure `(1 ⊗ V)† E_x (1 ⊗ V)`. -/
noncomputable def isometryScheme (VA : Matrix ρA ρA' ℂ) (hVA : VAᴴ * VA = 1)
    (VB : Matrix ρB ρB' ℂ) (hVB : VBᴴ * VB = 1)
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) :
    FiniteLocalizationScheme ιA ιB ρA' ρB' σA σB δ :=
  krausScheme (fun _ : Unit => VA) (by simpa using hVA) (fun _ : Unit => VB) (by simpa using hVB)
    L

/-- **Invariance under local isometries.** The pulled-back scheme with `γ'` has exactly the
effective POVM of `L` with `(V_A ⊗ V_B) γ'`. -/
theorem localizationEffect_isometryScheme [DecidableEq δ] (VA : Matrix ρA ρA' ℂ)
    (hVA : VAᴴ * VA = 1) (VB : Matrix ρB ρB' ℂ) (hVB : VBᴴ * VB = 1)
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) (γ' : ρA' × ρB' → ℂ) :
    localizationEffect (isometryScheme VA hVA VB hVB L) γ' =
      localizationEffect L ((VA ⊗ₖ VB) *ᵥ γ') :=
  localizationEffect_krausScheme _ _ _ _ L (by simp)

/-- The scheme pulled back along the Kraus completions (`NLQC.Math.complKraus`) of partial
isometries `W_A`, `W_B`, at points `r_A`, `r_B` of the registers. -/
noncomputable def partialIsometryScheme (WA : Matrix ρA ρA' ℂ) (hWA : WA * WAᴴ * WA = WA)
    (rA : ρA) (WB : Matrix ρB ρB' ℂ) (hWB : WB * WBᴴ * WB = WB) (rB : ρB)
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) :
    FiniteLocalizationScheme ιA ιB ρA' ρB' σA σB δ :=
  krausScheme (NLQC.Math.complKraus WA rA) (NLQC.Math.sum_complKraus hWA rA)
    (NLQC.Math.complKraus WB rB) (NLQC.Math.sum_complKraus hWB rB) L

omit [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB] in
/-- The Kraus completions of partial isometries map `|γ'⟩⟨γ'|` to `|γ⟩⟨γ|` when
`γ = (W_A ⊗ W_B)γ'` and `γ'` lies in the initial spaces, `γ' = (W_A† ⊗ W_B†)γ`. -/
theorem sum_pureState_complKraus {WA : Matrix ρA ρA' ℂ} (hWA : WA * WAᴴ * WA = WA) (rA : ρA)
    {WB : Matrix ρB ρB' ℂ} (hWB : WB * WBᴴ * WB = WB) (rB : ρB) {γ' : ρA' × ρB' → ℂ}
    {γ : ρA × ρB → ℂ} (h1 : (WA ⊗ₖ WB) *ᵥ γ' = γ) (h2 : (WAᴴ ⊗ₖ WBᴴ) *ᵥ γ = γ') :
    ∑ t, ∑ s, pureState ((NLQC.Math.complKraus WA rA t ⊗ₖ NLQC.Math.complKraus WB rB s) *ᵥ γ') =
      pureState γ := by
  have hmv : ∀ t s, (NLQC.Math.complKraus WA rA t ⊗ₖ NLQC.Math.complKraus WB rB s) *ᵥ γ' =
      ((NLQC.Math.complKraus WA rA t * WAᴴ) ⊗ₖ (NLQC.Math.complKraus WB rB s * WBᴴ)) *ᵥ γ := by
    intro t s
    rw [← h2, mulVec_mulVec, mul_kronecker_mul]
  have hA : ∀ j s, (NLQC.Math.complKraus WA rA (some j) ⊗ₖ NLQC.Math.complKraus WB rB s) *ᵥ γ' =
      0 := by
    intro j s
    rw [hmv, NLQC.Math.complKraus_some_mul_conjTranspose hWA, zero_kronecker, zero_mulVec]
  have hB : ∀ t j, (NLQC.Math.complKraus WA rA t ⊗ₖ NLQC.Math.complKraus WB rB (some j)) *ᵥ γ' =
      0 := by
    intro t j
    rw [hmv, NLQC.Math.complKraus_some_mul_conjTranspose hWB, kronecker_zero, zero_mulVec]
  simp only [Fintype.sum_option]
  simp only [hA, hB, pureState_zero, Finset.sum_const_zero, add_zero]
  rw [NLQC.Math.complKraus_none, NLQC.Math.complKraus_none, h1]

/-- **Pullback along partial isometries.** If `γ = (W_A ⊗ W_B)γ'` and `γ' = (W_A† ⊗ W_B†)γ`,
the pulled-back scheme with `γ'` has the effective POVM of `L` with `γ`. -/
theorem localizationEffect_partialIsometryScheme [DecidableEq δ] {WA : Matrix ρA ρA' ℂ}
    (hWA : WA * WAᴴ * WA = WA) (rA : ρA) {WB : Matrix ρB ρB' ℂ} (hWB : WB * WBᴴ * WB = WB)
    (rB : ρB) (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) {γ' : ρA' × ρB' → ℂ}
    {γ : ρA × ρB → ℂ} (h1 : (WA ⊗ₖ WB) *ᵥ γ' = γ) (h2 : (WAᴴ ⊗ₖ WBᴴ) *ᵥ γ = γ') :
    localizationEffect (partialIsometryScheme WA hWA rA WB hWB rB L) γ' =
      localizationEffect L γ :=
  localizationEffect_krausScheme _ _ _ _ L (sum_pureState_complKraus hWA rA hWB rB h1 h2)

theorem stochasticEffect_partialIsometryScheme {WA : Matrix ρA ρA' ℂ}
    (hWA : WA * WAᴴ * WA = WA) (rA : ρA) {WB : Matrix ρB ρB' ℂ} (hWB : WB * WBᴴ * WB = WB)
    (rB : ρB) (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) (p : σA → σB → δ → ℝ)
    {γ' : ρA' × ρB' → ℂ} {γ : ρA × ρB → ℂ} (h1 : (WA ⊗ₖ WB) *ᵥ γ' = γ)
    (h2 : (WAᴴ ⊗ₖ WBᴴ) *ᵥ γ = γ') :
    stochasticEffect (partialIsometryScheme WA hWA rA WB hWB rB L) p γ' =
      stochasticEffect L p γ :=
  stochasticEffect_krausScheme _ _ _ _ L p (sum_pureState_complKraus hWA rA hWB rB h1 h2)

omit [DecidableEq ρA] in
/-- The adjoint of an isometry is a partial isometry. -/
theorem conjTranspose_partialIsometry {V : Matrix ρA ρA' ℂ} (hV : Vᴴ * V = 1) :
    Vᴴ * Vᴴᴴ * Vᴴ = Vᴴ := by
  rw [conjTranspose_conjTranspose, hV, Matrix.one_mul]

/-- **Pushforward along local isometries.** A scheme with resource `γ'` on `ρA' × ρB'` gives
a scheme with `(V_A ⊗ V_B)γ'` with the same effective POVM (the parties first apply `V_A†`,
`V_B†` on the range and discard the complement). -/
theorem localizationEffect_pushforward [DecidableEq δ] {VA : Matrix ρA ρA' ℂ}
    (hVA : VAᴴ * VA = 1) (rA : ρA') {VB : Matrix ρB ρB' ℂ} (hVB : VBᴴ * VB = 1) (rB : ρB')
    (L : FiniteLocalizationScheme ιA ιB ρA' ρB' σA σB δ) (γ' : ρA' × ρB' → ℂ) :
    localizationEffect (partialIsometryScheme VAᴴ (conjTranspose_partialIsometry hVA) rA VBᴴ
      (conjTranspose_partialIsometry hVB) rB L) ((VA ⊗ₖ VB) *ᵥ γ') = localizationEffect L γ' := by
  refine localizationEffect_partialIsometryScheme _ _ _ _ L ?_ ?_
  · rw [mulVec_mulVec, ← mul_kronecker_mul, hVA, hVB, one_kronecker_one, one_mulVec]
  · rw [conjTranspose_conjTranspose, conjTranspose_conjTranspose]

theorem stochasticEffect_pushforward {VA : Matrix ρA ρA' ℂ} (hVA : VAᴴ * VA = 1) (rA : ρA')
    {VB : Matrix ρB ρB' ℂ} (hVB : VBᴴ * VB = 1) (rB : ρB')
    (L : FiniteLocalizationScheme ιA ιB ρA' ρB' σA σB δ) (p : σA → σB → δ → ℝ)
    (γ' : ρA' × ρB' → ℂ) :
    stochasticEffect (partialIsometryScheme VAᴴ (conjTranspose_partialIsometry hVA) rA VBᴴ
      (conjTranspose_partialIsometry hVB) rB L) p ((VA ⊗ₖ VB) *ᵥ γ') =
        stochasticEffect L p γ' := by
  refine stochasticEffect_partialIsometryScheme _ _ _ _ L p ?_ ?_
  · rw [mulVec_mulVec, ← mul_kronecker_mul, hVA, hVB, one_kronecker_one, one_mulVec]
  · rw [conjTranspose_conjTranspose, conjTranspose_conjTranspose]

end Isometry

section IsometryInvariance

variable {ιA ιB ρA ρB ρA' ρB' Z : Type} [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB]
  [Fintype ρA'] [Fintype ρB'] [Fintype Z] [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA]
  [DecidableEq ρB] [DecidableEq ρA'] [DecidableEq ρB'] [DecidableEq Z]

omit [Fintype Z] in
/-- **Localizability is invariant under independent local isometries on the resource.** -/
theorem isLocalizable_isometry_iff [Nonempty ρA'] [Nonempty ρB'] {VA : Matrix ρA ρA' ℂ}
    (hVA : VAᴴ * VA = 1) {VB : Matrix ρB ρB' ℂ} (hVB : VBᴴ * VB = 1) (γ' : ρA' × ρB' → ℂ)
    (E : Z → Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    IsLocalizable ((VA ⊗ₖ VB) *ᵥ γ') E ↔ IsLocalizable γ' E := by
  constructor
  · rintro ⟨σA, σB, _, _, L, hL⟩
    refine ⟨σA, σB, _, _, isometryScheme VA hVA VB hVB L, ?_⟩
    rw [localizesPOVM_iff] at hL ⊢
    rw [localizationEffect_isometryScheme, hL]
  · rintro ⟨σA, σB, _, _, L, hL⟩
    refine ⟨σA, σB, _, _, partialIsometryScheme VAᴴ (conjTranspose_partialIsometry hVA)
      (Classical.arbitrary ρA') VBᴴ (conjTranspose_partialIsometry hVB)
      (Classical.arbitrary ρB') L, ?_⟩
    rw [localizesPOVM_iff] at hL ⊢
    rw [localizationEffect_pushforward hVA _ hVB _ L γ', hL]

end IsometryInvariance

/-! ### Compression to a `d × d` resource -/

section Compression

variable {ρA ρB QA QB : Type*} [Fintype ρA] [Fintype ρB] [DecidableEq ρA] [DecidableEq ρB]
  [Fintype QA] [Fintype QB] [DecidableEq QA] [DecidableEq QB]

omit [DecidableEq ρA] [DecidableEq ρB] in
theorem isUnitVector_iff_star_dotProduct (v : ρA × ρB → ℂ) :
    IsUnitVector v ↔ star v ⬝ᵥ v = 1 := by
  rw [isUnitVector_iff_sum, dotProduct]
  simp only [Pi.star_apply, mul_comm]

omit [DecidableEq QA] [DecidableEq QB] in
/-- **Compression of a Schmidt-rank-bounded resource.** A unit resource `γ` on arbitrary finite
registers with Schmidt rank at most `|Q_A|` and `|Q_B|` is `(W_A ⊗ W_B)γ'` for partial
isometries `W_A : ℂ^{Q_A} → ℂ^{ρA}`, `W_B : ℂ^{Q_B} → ℂ^{ρB}` and the unit vector
`γ' = (W_A† ⊗ W_B†)γ` on `Q_A × Q_B`. -/
theorem exists_compression {γ : ρA × ρB → ℂ} (hγ : IsUnitVector γ)
    (hA : schmidtRank γ ≤ Fintype.card QA) (hB : schmidtRank γ ≤ Fintype.card QB) :
    ∃ (WA : Matrix ρA QA ℂ) (WB : Matrix ρB QB ℂ), WA * WAᴴ * WA = WA ∧ WB * WBᴴ * WB = WB ∧
      (WA ⊗ₖ WB) *ᵥ ((WAᴴ ⊗ₖ WBᴴ) *ᵥ γ) = γ ∧ IsUnitVector ((WAᴴ ⊗ₖ WBᴴ) *ᵥ γ) := by
  classical
  obtain ⟨WA, hWA, hGA⟩ := NLQC.Math.exists_partialIsometry_range (resourceMatrix γ) hA
  obtain ⟨WB, hWB, hGB⟩ := NLQC.Math.exists_partialIsometry_range (resourceMatrix γ)ᵀ
    (by rw [rank_transpose]; exact hB)
  have hfix : (WA ⊗ₖ WB) *ᵥ ((WAᴴ ⊗ₖ WBᴴ) *ᵥ γ) = γ := by
    have hM : WA * WAᴴ * resourceMatrix γ * (WB * WBᴴ)ᵀ = resourceMatrix γ := by
      rw [hGA]
      have := congrArg transpose hGB
      rwa [transpose_mul, transpose_transpose] at this
    rw [mulVec_mulVec, ← mul_kronecker_mul]
    have h := kronecker_mulVec_coefficients (WA * WAᴴ) (WB * WBᴴ) (resourceMatrix γ)
    rw [hM] at h
    exact h
  refine ⟨WA, WB, hWA, hWB, hfix, ?_⟩
  rw [isUnitVector_iff_star_dotProduct] at hγ ⊢
  rw [star_mulVec, ← dotProduct_mulVec, conjTranspose_kronecker, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, hfix, hγ]

end Compression

section CompressScheme

variable {ιA ιB ρA ρB QA QB σA σB δ : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype QA] [Fintype QB]
variable [Fintype σA] [Fintype σB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq QA]
  [DecidableEq QB]

/-- **Compression of a localizer.** A scheme localizing `E` with a unit resource of Schmidt rank
at most `|Q_A|`, `|Q_B|` on arbitrary finite registers gives a scheme with the same outcome sets
and referee localizing `E` with a unit resource on `Q_A × Q_B`. -/
theorem LocalizesPOVM.compress [DecidableEq δ] {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ}
    {γ : ρA × ρB → ℂ} (hγ : IsUnitVector γ) (hA : schmidtRank γ ≤ Fintype.card QA)
    (hB : schmidtRank γ ≤ Fintype.card QB) {E : δ → Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (h : LocalizesPOVM L γ E) :
    ∃ (γ' : QA × QB → ℂ) (L' : FiniteLocalizationScheme ιA ιB QA QB σA σB δ),
      IsUnitVector γ' ∧ L'.report = L.report ∧ LocalizesPOVM L' γ' E := by
  obtain ⟨WA, WB, hWA, hWB, hfix, hunit⟩ := exists_compression (QA := QA) (QB := QB) hγ hA hB
  obtain ⟨⟨rA, rB⟩⟩ := Fintype.card_pos_iff.mp hγ.card_pos
  refine ⟨_, partialIsometryScheme WA hWA rA WB hWB rB L, hunit, rfl, ?_⟩
  rw [localizesPOVM_iff] at h ⊢
  rw [localizationEffect_partialIsometryScheme hWA rA hWB rB L hfix rfl, h]

/-- The same for a stochastic referee. -/
theorem LocalizesPOVMStochastic.compress [Fintype δ]
    {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ} {p : σA → σB → δ → ℝ}
    {γ : ρA × ρB → ℂ} (hγ : IsUnitVector γ) (hA : schmidtRank γ ≤ Fintype.card QA)
    (hB : schmidtRank γ ≤ Fintype.card QB) {E : δ → Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (h : LocalizesPOVMStochastic L p γ E) :
    ∃ (γ' : QA × QB → ℂ) (L' : FiniteLocalizationScheme ιA ιB QA QB σA σB δ),
      IsUnitVector γ' ∧ L'.report = L.report ∧ LocalizesPOVMStochastic L' p γ' E := by
  obtain ⟨WA, WB, hWA, hWB, hfix, hunit⟩ := exists_compression (QA := QA) (QB := QB) hγ hA hB
  obtain ⟨⟨rA, rB⟩⟩ := Fintype.card_pos_iff.mp hγ.card_pos
  refine ⟨_, partialIsometryScheme WA hWA rA WB hWB rB L, hunit, rfl, h.1, h.2.1, ?_⟩
  rw [stochasticEffect_partialIsometryScheme hWA rA hWB rB L p hfix rfl, h.2.2]

end CompressScheme

section CompressLocalizable

variable {ιA ιB ρA ρB Z : Type} [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype Z]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq Z]

omit [Fintype Z] in
/-- **Compression of localizability**: a resource of Schmidt rank at most `|Q|` on arbitrary
finite registers may be replaced by a unit resource on `Q × Q`. -/
theorem IsLocalizable.compress {γ : ρA × ρB → ℂ} (hγ : IsUnitVector γ) {Q : Type} [Fintype Q]
    [DecidableEq Q] (hr : schmidtRank γ ≤ Fintype.card Q) {E : Z → Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (h : IsLocalizable γ E) : ∃ γ' : Q × Q → ℂ, IsUnitVector γ' ∧ IsLocalizable γ' E := by
  obtain ⟨σA, σB, _, _, L, hL⟩ := h
  obtain ⟨γ', L', hγ', -, hL'⟩ := hL.compress (QA := Q) (QB := Q) hγ hr hr
  exact ⟨γ', hγ', σA, σB, _, _, L', hL'⟩

omit [DecidableEq Z] in
theorem IsLocalizableStochastic.compress {γ : ρA × ρB → ℂ} (hγ : IsUnitVector γ) {Q : Type}
    [Fintype Q] [DecidableEq Q] (hr : schmidtRank γ ≤ Fintype.card Q)
    {E : Z → Matrix (ιA × ιB) (ιA × ιB) ℂ} (h : IsLocalizableStochastic γ E) :
    ∃ γ' : Q × Q → ℂ, IsUnitVector γ' ∧ IsLocalizableStochastic γ' E := by
  obtain ⟨σA, σB, _, _, L, p, hL⟩ := h
  obtain ⟨γ', L', hγ', -, hL'⟩ := hL.compress (QA := Q) (QB := Q) hγ hr hr
  exact ⟨γ', hγ', σA, σB, _, _, L', p, hL'⟩

omit [Fintype Z] in
/-- **Schmidt rank at most `d` is a `d × d` resource**: `E` is localizable by a unit resource of
Schmidt rank at most `d` on some finite registers iff it is localizable by a unit resource on
`Fin d × Fin d`. -/
theorem isLocalizableWithSchmidtRank_iff (E : Z → Matrix (ιA × ιB) (ιA × ιB) ℂ) (d : ℕ) :
    IsLocalizableWithSchmidtRank E d ↔
      ∃ γ : Fin d × Fin d → ℂ, IsUnitVector γ ∧ IsLocalizable γ E := by
  constructor
  · rintro ⟨ρA, ρB, _, _, _, _, γ, hγ, hr, hE⟩
    exact hE.compress hγ (by simpa using hr)
  · rintro ⟨γ, hγ, hE⟩
    exact ⟨Fin d, Fin d, _, _, _, _, γ, hγ, by simpa using schmidtRank_le_card_left γ, hE⟩

end CompressLocalizable

end NLQC.Core
