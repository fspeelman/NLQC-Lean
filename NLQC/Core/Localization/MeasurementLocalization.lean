module

public import NLQC.Core.Protocols.LOSCC
public import NLQC.Core.Models.ClassicalCommunication.FiniteLocalization
public import NLQC.Core.Models.StinespringDiamondContractivity

@[expose] public section

/-!
# Destructive measurement localization
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication
open scoped Kronecker ComplexOrder

/-! ### Destructive measurement channels -/

section MeasChannel

variable {ι κ δ ζ τ ν : Type*}

/-- The destructive measurement channel of effects `E_k`: `X ↦ Σ_k Tr(E_k X) |k⟩⟨k|`.
Only the classical label is output. -/
def measChannel [Fintype ι] [DecidableEq δ] (E : δ → Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix δ δ ℂ where
  toFun X := diagonal fun k => trace (E k * X)
  map_add' X Y := by
    rw [diagonal_add]
    congr 1
    funext k
    rw [Matrix.mul_add, trace_add]
  map_smul' c X := by
    rw [RingHom.id_apply, ← diagonal_smul]
    congr 1
    funext k
    rw [Matrix.mul_smul, trace_smul]
    rfl

@[simp] theorem measChannel_apply [Fintype ι] [DecidableEq δ] (E : δ → Matrix ι ι ℂ)
    (X : Matrix ι ι ℂ) : measChannel E X = diagonal fun k => trace (E k * X) := rfl

/-- `Tr(E · |j⟩⟨i|) = E_{ij}`. -/
theorem trace_mul_single [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℂ) (i j : ι) :
    trace (E * single j i 1) = E i j := by
  simp [trace, Matrix.mul_apply, single_apply, ite_and, Finset.sum_ite_eq]

/-- A family of effects is determined by its Born probabilities. -/
theorem effects_eq_of_trace [Fintype ι] [DecidableEq ι] {E E' : δ → Matrix ι ι ℂ}
    (h : ∀ X k, trace (E k * X) = trace (E' k * X)) : E = E' := by
  funext k
  ext i j
  have := h (single j i 1) k
  rwa [trace_mul_single, trace_mul_single] at this

theorem measChannel_injective [Fintype ι] [DecidableEq ι] [DecidableEq δ]
    {E E' : δ → Matrix ι ι ℂ} (h : measChannel E = measChannel E') : E = E' := by
  refine effects_eq_of_trace fun X k => ?_
  have := congrArg (fun Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix δ δ ℂ => Φ X k k) h
  simpa using this

/-- Reading out after a conjugation measures the conjugated effects. -/
theorem measChannel_comp_adConj [Fintype ι] [Fintype κ] [DecidableEq δ]
    (E : δ → Matrix κ κ ℂ) (U : Matrix κ ι ℂ) :
    (measChannel E).comp (adConj U) = measChannel fun k => Uᴴ * E k * U := by
  ext X : 1
  simp only [LinearMap.comp_apply, measChannel_apply, adConj_apply]
  congr 1
  funext k
  rw [show E k * (U * X * Uᴴ) = (E k * U * X) * Uᴴ by simp only [Matrix.mul_assoc],
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem measChannel_sum [Fintype ι] [Fintype ν] [DecidableEq δ] (E : ν → δ → Matrix ι ι ℂ) :
    measChannel (fun k => ∑ t, E t k) = ∑ t, measChannel (E t) := by
  ext X : 1
  ext i j
  simp only [measChannel_apply, LinearMap.sum_apply, Finset.sum_mul, trace_sum,
    Matrix.sum_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [diagonal_apply_ne _ h]

/-- The Stinespring isometry of a readout with Kraus operators `R_z`: the environment keeps
a copy of the label and the post-measurement register. -/
def readoutDilation [DecidableEq ζ] (R : ζ → Matrix κ ι ℂ) : Matrix (ζ × (ζ × κ)) ι ℂ :=
  fun p i => if p.1 = p.2.1 then R p.1 p.2.2 i else 0

theorem isIsometry_readoutDilation [Fintype κ] [Fintype ζ] [DecidableEq ι] [DecidableEq ζ]
    {R : ζ → Matrix κ ι ℂ} (hR : ∑ z, (R z)ᴴ * R z = 1) :
    IsIsometry (readoutDilation R) := by
  rw [IsIsometry, ← hR]
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, readoutDilation, Matrix.sum_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single z]
  · simp
  · intro z' _ hz'
    simp [Ne.symm hz']
  · simp

/-- **Readout is a channel.** The dilation implements the destructive measurement channel of
the effects `R_z† R_z`. -/
theorem channelOf_readoutDilation [Fintype ι] [Fintype κ] [Fintype ζ] [DecidableEq ζ]
    (R : ζ → Matrix κ ι ℂ) :
    channelOf (readoutDilation R) = measChannel fun z => (R z)ᴴ * R z := by
  ext X : 1
  ext z w
  have key : ∀ z' k, (readoutDilation R * X * (readoutDilation R)ᴴ) (z, (z', k)) (w, (z', k)) =
      if z = z' ∧ w = z' then (R z * X * (R z)ᴴ) k k else 0 := by
    intro z' k
    by_cases h1 : z = z' <;> by_cases h2 : w = z'
    · subst h1 h2
      simp [Matrix.mul_apply, readoutDilation, conjTranspose_apply]
    · simp [Matrix.mul_apply, readoutDilation, conjTranspose_apply, h2]
    · simp [Matrix.mul_apply, readoutDilation, conjTranspose_apply, h1]
    · simp [Matrix.mul_apply, readoutDilation, conjTranspose_apply, h1]
  simp only [channelOf_apply, ptraceB_apply, measChannel_apply, Fintype.sum_prod_type, key]
  rw [Finset.sum_eq_single z]
  · by_cases hzw : z = w
    · subst hzw
      simp only [and_self, ite_true, diagonal_apply_eq]
      rw [← trace_mul_cycle]
      rfl
    · rw [diagonal_apply_ne _ hzw]
      simp [Ne.symm hzw]
  · intro z' _ hz'
    simp [Ne.symm hz']
  · simp

theorem adConj_one_eq_id [Fintype ι] [DecidableEq ι] :
    adConj (1 : Matrix ι ι ℂ) = LinearMap.id := by
  ext X : 1
  simp

/-- **Diamond-error monotonicity under terminal readout.** Composing two maps with a
readout (Kraus operators `R_z`, `Σ R_z† R_z = I`) does not increase the normalized diamond
error. -/
theorem diamondError_measChannel_comp_le [Fintype ι] [Fintype κ] [Fintype ζ] [Fintype τ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ζ] [DecidableEq τ]
    {R : ζ → Matrix κ ι ℂ} (hR : ∑ z, (R z)ᴴ * R z = 1)
    (Φ Ψ : Matrix τ τ ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    diamondError ((measChannel fun z => (R z)ᴴ * R z).comp Φ)
        ((measChannel fun z => (R z)ᴴ * R z).comp Ψ) ≤ diamondError Φ Ψ := by
  have h := diamondError_stinespring_isometry_sandwich_le Φ Ψ (E := (1 : Matrix τ τ ℂ))
    isIsometry_one (isIsometry_readoutDilation hR)
  rwa [adConj_one_eq_id, LinearMap.comp_id, LinearMap.comp_id,
    channelOf_readoutDilation] at h

end MeasChannel

end NLQC.Core

/-! ### Product readouts and readout channels of finite POVMs -/

namespace NLQC.ClassicalCommunication.FinitePOVM

open Matrix NLQC.Core
open scoped Kronecker ComplexOrder

variable {ι ιA ιB τA τB ζ τ : Type*}

/-- The product of two local readouts: effects `R^A_a ⊗ R^B_b`. -/
def prod [Fintype ιA] [Fintype ιB] [Fintype τA] [Fintype τB] [DecidableEq ιA] [DecidableEq ιB]
    (RA : FinitePOVM ιA τA) (RB : FinitePOVM ιB τB) :
    FinitePOVM (ιA × ιB) (τA × τB) where
  effect w := RA.effect w.1 ⊗ₖ RB.effect w.2
  positive w := (RA.positive w.1).kronecker (RB.positive w.2)
  normalized := by
    rw [Fintype.sum_prod_type]
    simp only [← kronecker_sum, ← sum_kronecker, RA.normalized, RB.normalized,
      one_kronecker_one]

theorem prod_effect [Fintype ιA] [Fintype ιB] [Fintype τA] [Fintype τB] [DecidableEq ιA]
    [DecidableEq ιB] (RA : FinitePOVM ιA τA) (RB : FinitePOVM ιB τB) (w : τA × τB) :
    (RA.prod RB).effect w = RA.effect w.1 ⊗ₖ RB.effect w.2 := rfl

/-- **Diamond-error monotonicity under terminal readout** for any finite POVM, through its
square-root measurement operators. -/
theorem diamondError_measChannel_comp_le [Fintype ι] [Fintype ζ] [Fintype τ] [DecidableEq ι]
    [DecidableEq ζ] [DecidableEq τ] (P : FinitePOVM ι ζ) (Φ Ψ : Matrix τ τ ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    diamondError ((measChannel P.effect).comp Φ) ((measChannel P.effect).comp Ψ) ≤
      diamondError Φ Ψ := by
  have hP : P.effect = fun z => (P.measurementOperator z)ᴴ * P.measurementOperator z := by
    funext z
    rw [P.measurementOperator_gram]
  rw [hP]
  refine NLQC.Core.diamondError_measChannel_comp_le ?_ Φ Ψ
  rw [← hP]
  exact P.normalized

end NLQC.ClassicalCommunication.FinitePOVM

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication
open scoped Kronecker ComplexOrder

/-! ### Relabeled effects and the transfer lemma -/

section Relabel

variable {ι κ τ ζ δ δ' : Type*}

/-- Regrouping a relabeled double sum under a post-processing `g` of the labels. -/
theorem sum_sum_ite_comp {α β M : Type*} [Fintype α] [Fintype β] [Fintype δ] [DecidableEq δ]
    [DecidableEq δ'] [AddCommMonoid M] (f : α → β → δ) (g : δ → δ') (F : α → β → M) (k' : δ') :
    ∑ x, ∑ y, (if g (f x y) = k' then F x y else 0) =
      ∑ k, if g k = k' then ∑ x, ∑ y, (if f x y = k then F x y else 0) else 0 := by
  have h : ∀ k, (if g k = k' then ∑ x, ∑ y, (if f x y = k then F x y else 0) else 0) =
      ∑ x, ∑ y, if f x y = k then (if g k = k' then F x y else 0) else 0 := by
    intro k
    by_cases hk : g k = k' <;> simp [hk]
  simp only [h]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- The effects obtained from Kraus branches `K_t`, a readout `P_z` of their output and a
referee `f` that relabels the pair of records: `E_k = Σ_{f(t,z)=k} K_t† P_z K_t`. -/
def relabeledEffect [Fintype ι] [Fintype κ] [Fintype τ] [Fintype ζ] [DecidableEq δ]
    (K : τ → Matrix κ ι ℂ) (P : ζ → Matrix κ κ ℂ) (f : τ → ζ → δ) (k : δ) : Matrix ι ι ℂ :=
  ∑ t, ∑ z, if f t z = k then (K t)ᴴ * P z * K t else 0

/-- The relabeled effects sum to `Σ_t K_t† (Σ_z P_z) K_t = I`. -/
theorem sum_relabeledEffect [Fintype ι] [Fintype κ] [Fintype τ] [Fintype ζ] [Fintype δ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq δ] {K : τ → Matrix κ ι ℂ}
    {P : ζ → Matrix κ κ ℂ} (hK : ∑ t, (K t)ᴴ * K t = 1) (hP : ∑ z, P z = 1)
    (f : τ → ζ → δ) : ∑ k, relabeledEffect K P f k = 1 := by
  simp only [relabeledEffect]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun t _ => ?_).trans hK
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hP, Matrix.mul_one]

theorem posSemidef_relabeledEffect [Fintype ι] [Fintype κ] [Fintype τ] [Fintype ζ]
    [DecidableEq δ] {K : τ → Matrix κ ι ℂ} {P : ζ → Matrix κ κ ℂ}
    (hP : ∀ z, (P z).PosSemidef) (f : τ → ζ → δ) (k : δ) :
    (relabeledEffect K P f k).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun t _ => Matrix.posSemidef_sum _ fun z _ => ?_
  split_ifs
  · exact (hP z).conjTranspose_mul_mul_same (K t)
  · exact Matrix.PosSemidef.zero

/-- The data POVM of a relabeled readout. -/
noncomputable def relabeledPOVM [Fintype ι] [Fintype κ] [Fintype τ] [Fintype ζ] [Fintype δ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq δ] (K : τ → Matrix κ ι ℂ) (P : FinitePOVM κ ζ)
    (hK : ∑ t, (K t)ᴴ * K t = 1) (f : τ → ζ → δ) : FinitePOVM ι δ where
  effect := relabeledEffect K P.effect f
  positive := posSemidef_relabeledEffect P.positive f
  normalized := sum_relabeledEffect hK P.normalized f

/-- **Coarse-graining.** Post-processing the referee's label by `g` adds the effects of the
merged labels. -/
theorem relabeledEffect_comp [Fintype ι] [Fintype κ] [Fintype τ] [Fintype ζ] [Fintype δ]
    [DecidableEq δ] [DecidableEq δ'] (K : τ → Matrix κ ι ℂ) (P : ζ → Matrix κ κ ℂ)
    (f : τ → ζ → δ) (g : δ → δ') (k' : δ') :
    relabeledEffect K P (fun t z => g (f t z)) k' =
      ∑ k, if g k = k' then relabeledEffect K P f k else 0 :=
  sum_sum_ite_comp f g (fun t z => (K t)ᴴ * P z * K t) k'

/-- Decoding by inverse permutations: `Σ_{π_t⁻¹ z = k} K_t† P_z K_t = Σ_t K_t† P_{π_t k} K_t`. -/
theorem relabeledEffect_symm [Fintype ι] [Fintype κ] [Fintype τ] [Fintype ζ] [DecidableEq ζ]
    (K : τ → Matrix κ ι ℂ) (P : ζ → Matrix κ κ ℂ) (π : τ → Equiv.Perm ζ) (k : ζ) :
    relabeledEffect K P (fun t z => (π t).symm z) k = ∑ t, (K t)ᴴ * P (π t k) * K t := by
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (π t k)]
  · simp
  · intro z _ hz
    rw [ite_eq_right_iff]
    intro h
    exact absurd (by rw [← h, Equiv.apply_symm_apply]) hz
  · simp

/-- **Transfer lemma.** Let the branches be `K_t = c_t B_t U` with `U†U = I`, and, whenever
`c_t ≠ 0`, let the byproduct permute the readout: `B_t† P_z B_t = P_{π_t z}` (zero branches
are unrestricted). If the branches form a complete Kraus family and `Σ_z P_z = I`, the
relabeling `(t, z) ↦ π_t z` gives exactly the effects `U† P_w U`. -/
theorem relabeledEffect_eq_of_byproduct [Fintype ι] [Fintype κ] [Fintype τ] [Fintype ζ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ζ] [Nonempty ι] {K : τ → Matrix κ ι ℂ}
    {P : ζ → Matrix κ κ ℂ} {U : Matrix κ ι ℂ} (hK : ∑ t, (K t)ᴴ * K t = 1)
    (hP : ∑ z, P z = 1) (hU : Uᴴ * U = 1) (c : τ → ℂ) (B : τ → Matrix κ κ ℂ)
    (π : τ → Equiv.Perm ζ) (hbranch : ∀ t, K t = c t • (B t * U))
    (hperm : ∀ t, c t ≠ 0 → ∀ z, (B t)ᴴ * P z * B t = P (π t z)) :
    relabeledEffect K P (fun t z => π t z) = fun w => Uᴴ * P w * U := by
  -- Each branch contributes `|c_t|² U† P U`.
  have hterm : ∀ t w, (K t)ᴴ * P w * K t =
      (star (c t) * c t) • (Uᴴ * ((B t)ᴴ * P w * B t) * U) := by
    intro t w
    rw [hbranch t, conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    simp only [Matrix.mul_assoc]
  have hterm' : ∀ t w, (K t)ᴴ * P ((π t).symm w) * K t =
      (star (c t) * c t) • (Uᴴ * P w * U) := by
    intro t w
    rw [hterm]
    by_cases hc : c t = 0
    · simp [hc]
    · rw [hperm t hc, Equiv.apply_symm_apply]
  -- The weights are normalized.
  have hBB : ∀ t, c t ≠ 0 → (B t)ᴴ * B t = 1 := by
    intro t hc
    have h : ∑ z, (B t)ᴴ * P z * B t = ∑ z, P (π t z) :=
      Finset.sum_congr rfl fun z _ => hperm t hc z
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hP, Matrix.mul_one,
      Equiv.sum_comp (π t) P, hP] at h
    exact h
  have hKK : ∀ t, (K t)ᴴ * K t = (star (c t) * c t) • (1 : Matrix ι ι ℂ) := by
    intro t
    by_cases hc : c t = 0
    · rw [hbranch t, hc]
      simp
    · rw [hbranch t, conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (B t)ᴴ, hBB t hc, Matrix.one_mul, hU]
  have hw : ∑ t, star (c t) * c t = 1 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h := congrFun (congrFun hK i) i
    simp only [hKK, Matrix.sum_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
      mul_one] at h
    exact h
  funext w
  have h := relabeledEffect_symm K P (fun t => (π t).symm) w
  simp only [Equiv.symm_symm] at h
  rw [h]
  simp only [hterm', ← Finset.sum_smul, hw, one_smul]

end Relabel

/-! ### Localization schemes -/

section Scheme

variable {ιA ιB ρA ρB σA σB δ δ' : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]

/-- The effective data POVM of a localization scheme with resource `γ`:
`E_k = Σ_{report(x,y)=k} J_γ† (E^A_x ⊗ E^B_y) J_γ`. -/
noncomputable def localizationEffect [DecidableEq δ]
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) (γ : ρA × ρB → ℂ) (k : δ) :
    Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  ∑ x, ∑ y, if L.report x y = k then
    (insertResource ιA ιB γ)ᴴ * (L.povmA.effect x ⊗ₖ L.povmB.effect y) *
      insertResource ιA ιB γ else 0

theorem outcomeProbability_eq_trace (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ)
    (γ : ρA × ρB → ℂ) (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) (x : σA) (y : σB) :
    L.outcomeProbability γ X x y =
      trace ((insertResource ιA ιB γ)ᴴ * (L.povmA.effect x ⊗ₖ L.povmB.effect y) *
        insertResource ιA ιB γ * X) := by
  rw [FiniteLocalizationScheme.outcomeProbability, ← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The reported Born probabilities are those of the effective POVM. -/
theorem reportedProbability_eq_trace [DecidableEq δ]
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) (γ : ρA × ρB → ℂ)
    (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) (k : δ) :
    L.reportedProbability γ X k = trace (localizationEffect L γ k * X) := by
  simp only [FiniteLocalizationScheme.reportedProbability, localizationEffect, Finset.sum_mul,
    trace_sum, outcomeProbability_eq_trace]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- **Destructive localization** of the POVM `E` on the data by the scheme `L` with
resource `γ`: every input's reported Born probabilities are `Tr(E_k X)`. -/
def LocalizesPOVM [DecidableEq δ] (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ)
    (γ : ρA × ρB → ℂ) (E : δ → Matrix (ιA × ιB) (ιA × ιB) ℂ) : Prop :=
  ∀ X k, L.reportedProbability γ X k = trace (E k * X)

theorem localizesPOVM_iff [DecidableEq δ] (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ)
    (γ : ρA × ρB → ℂ) (E : δ → Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    LocalizesPOVM L γ E ↔ localizationEffect L γ = E := by
  constructor
  · intro h
    exact effects_eq_of_trace fun X k => by rw [← reportedProbability_eq_trace, h]
  · intro h X k
    rw [reportedProbability_eq_trace, h]

/-- The destructive measurement channel of the scheme. -/
theorem LocalizesPOVM.measChannel_eq [DecidableEq δ]
    {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ} {γ : ρA × ρB → ℂ}
    {E : δ → Matrix (ιA × ιB) (ιA × ιB) ℂ} (h : LocalizesPOVM L γ E) :
    measChannel (localizationEffect L γ) = measChannel E := by
  rw [(localizesPOVM_iff L γ E).mp h]

/-- **The actual protocol.** The finite LOSCC protocol of a localizing scheme outputs the
common label `k` with probability `Tr(E_k X)` and never mismatched labels. -/
theorem LocalizesPOVM.protocol_operationalChannel_diag [Fintype δ] [DecidableEq δ]
    {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ} {γ : ρA × ρB → ℂ} (hγ : IsUnitVector γ)
    {E : δ → Matrix (ιA × ιB) (ιA × ιB) ℂ} (h : LocalizesPOVM L γ E)
    (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) (a b : δ) :
    ((L.protocol γ hγ).operationalChannel X) (a, b) (a, b) =
      if a = b then trace (E a * X) else 0 := by
  rw [L.protocol_operationalChannel_diag, h]

/-- For rank-one PVMs `|φ_i⟩⟨φ_i|` (columns of a basis unitary `M`), localization is
`NLQC`'s exactness on every input state. -/
theorem LocalizesPOVM.isExact {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB (ιA × ιB)}
    {γ : ρA × ρB → ℂ} {M : Matrix (ιA × ιB) (ιA × ιB) ℂ} (h : LocalizesPOVM L γ (pvmProj M)) :
    L.IsExact γ M :=
  fun X _ i => h X i

/-- The scheme with the referee's label post-processed by `g`. -/
def coarseScheme (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) (g : δ → δ') :
    FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ' where
  povmA := L.povmA
  povmB := L.povmB
  report x y := g (L.report x y)

theorem localizationEffect_coarseScheme [Fintype δ] [DecidableEq δ] [DecidableEq δ']
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) (γ : ρA × ρB → ℂ) (g : δ → δ')
    (k' : δ') :
    localizationEffect (coarseScheme L g) γ k' =
      ∑ k, if g k = k' then localizationEffect L γ k else 0 :=
  sum_sum_ite_comp L.report g _ k'

/-- **Coarse-graining.** Post-processing the label localizes the coarse-grained POVM. -/
theorem LocalizesPOVM.coarse [Fintype δ] [DecidableEq δ] [DecidableEq δ']
    {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ} {γ : ρA × ρB → ℂ}
    {E : δ → Matrix (ιA × ιB) (ιA × ιB) ℂ} (h : LocalizesPOVM L γ E) (g : δ → δ') :
    LocalizesPOVM (coarseScheme L g) γ fun k' => ∑ k, if g k = k' then E k else 0 := by
  rw [localizesPOVM_iff] at h ⊢
  funext k'
  rw [localizationEffect_coarseScheme, h]

end Scheme

/-! ### Instruments followed by a terminal readout -/

namespace SharedMeasurement

variable {ιA ιB ρA ρB σA σB τA τB δ : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
variable [Fintype τA] [Fintype τB] [Fintype δ]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq δ]
variable (M : SharedMeasurement ιA ιB ρA ρB σA σB)

/-- Fixed local unitaries applied after the local instruments, independently of every
record (they are absorbed into the local Kraus operators). -/
def postcompose (LA : Matrix ιA ιA ℂ) (LB : Matrix ιB ιB ℂ) (hLA : LA ∈ unitaryGroup ιA ℂ)
    (hLB : LB ∈ unitaryGroup ιB ℂ) : SharedMeasurement ιA ιB ρA ρB σA σB where
  resource := M.resource
  resource_unit := M.resource_unit
  krausA x := LA * M.krausA x
  krausB y := LB * M.krausB y
  normalizedA := by
    have h : LAᴴ * LA = 1 := mem_unitaryGroup_iff'.mp hLA
    refine (Finset.sum_congr rfl fun x _ => ?_).trans M.normalizedA
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc LAᴴ, h, Matrix.one_mul]
  normalizedB := by
    have h : LBᴴ * LB = 1 := mem_unitaryGroup_iff'.mp hLB
    refine (Finset.sum_congr rfl fun y _ => ?_).trans M.normalizedB
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc LBᴴ, h, Matrix.one_mul]

theorem branch_postcompose {LA : Matrix ιA ιA ℂ} {LB : Matrix ιB ιB ℂ}
    (hLA : LA ∈ unitaryGroup ιA ℂ) (hLB : LB ∈ unitaryGroup ιB ℂ) (x : σA) (y : σB) :
    (M.postcompose LA LB hLA hLB).branch x y = (LA ⊗ₖ LB) * M.branch x y := by
  simp only [branch, postcompose, mul_kronecker_mul, Matrix.mul_assoc]

/-- A party's local POVM: its instrument (Kraus operators `K_x` on data and resource)
followed by a terminal readout `R` of its data; the record is `(x, a)`. -/
noncomputable def localReadout {ι ρ σ τ : Type*} [Fintype ι] [Fintype ρ] [Fintype σ]
    [Fintype τ] [DecidableEq ι] [DecidableEq ρ] (K : σ → Matrix ι (ι × ρ) ℂ)
    (hK : ∑ x, (K x)ᴴ * K x = 1) (R : FinitePOVM ι τ) : FinitePOVM (ι × ρ) (σ × τ) where
  effect p := (K p.1)ᴴ * R.effect p.2 * K p.1
  positive p := (R.positive p.2).conjTranspose_mul_mul_same (K p.1)
  normalized := by
    rw [Fintype.sum_prod_type, ← hK]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, R.normalized, Matrix.mul_one]

/-- **Destructive localization by terminal readout.** Each party applies its instrument of
`M` and reads out its data with the fixed POVM `R^A` (resp. `R^B`); no quantum operation
depends on the remote record. The referee `f` combines the records `(x, a)` and `(y, b)`. -/
noncomputable def readoutScheme (RA : FinitePOVM ιA τA) (RB : FinitePOVM ιB τB)
    (f : σA × τA → σB × τB → δ) :
    FiniteLocalizationScheme ιA ιB ρA ρB (σA × τA) (σB × τB) δ where
  povmA := localReadout M.krausA M.normalizedA RA
  povmB := localReadout M.krausB M.normalizedB RB
  report := f

omit [Fintype δ] in
/-- The effects of the readout scheme are the relabeled effects of the branches and the
product readout. -/
theorem localizationEffect_readoutScheme (RA : FinitePOVM ιA τA) (RB : FinitePOVM ιB τB)
    (f : σA × τA → σB × τB → δ) (k : δ) :
    localizationEffect (M.readoutScheme RA RB f) M.resource k =
      relabeledEffect (fun t : σA × σB => M.branch t.1 t.2) (RA.prod RB).effect
        (fun t z => f (t.1, z.1) (t.2, z.2)) k := by
  have hterm : ∀ x a y b, (insertResource ιA ιB M.resource)ᴴ *
      (((M.krausA x)ᴴ * RA.effect a * M.krausA x) ⊗ₖ ((M.krausB y)ᴴ * RB.effect b * M.krausB y)) *
        insertResource ιA ιB M.resource =
      (M.branch x y)ᴴ * (RA.prod RB).effect (a, b) * M.branch x y := by
    intro x a y b
    rw [FinitePOVM.prod_effect, branch, conjTranspose_mul, conjTranspose_kronecker,
      mul_kronecker_mul, mul_kronecker_mul]
    simp only [Matrix.mul_assoc]
  simp only [localizationEffect, relabeledEffect, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h1 h2 h2
  · exact hterm x a y b
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

/-- **Transfer lemma for shared measurements.** If every branch is `c_{xy} B_{xy} U` with a
unitary `U`, and, for `c_{xy} ≠ 0`, the byproduct permutes the product readout,
`B† (R^A_a ⊗ R^B_b) B = R^A_{a'} ⊗ R^B_{b'}` with `(a', b') = π_{xy}(a, b)`, then the referee
`((x, a), (y, b)) ↦ π_{xy}(a, b)` localizes the POVM `U† (R^A_a ⊗ R^B_b) U` exactly. -/
theorem readoutScheme_localizes [Nonempty ιA] [Nonempty ιB] [DecidableEq τA] [DecidableEq τB]
    (RA : FinitePOVM ιA τA) (RB : FinitePOVM ιB τB) {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : Uᴴ * U = 1) (c : σA → σB → ℂ) (B : σA → σB → Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (π : σA → σB → Equiv.Perm (τA × τB)) (hbranch : ∀ x y, M.branch x y = c x y • (B x y * U))
    (hperm : ∀ x y, c x y ≠ 0 → ∀ z, (B x y)ᴴ * (RA.prod RB).effect z * B x y =
      (RA.prod RB).effect (π x y z)) :
    LocalizesPOVM (M.readoutScheme RA RB fun p q => π p.1 q.1 (p.2, q.2)) M.resource
      fun w => Uᴴ * (RA.prod RB).effect w * U := by
  rw [localizesPOVM_iff]
  funext w
  rw [localizationEffect_readoutScheme]
  have h := relabeledEffect_eq_of_byproduct (K := fun t : σA × σB => M.branch t.1 t.2)
    (P := (RA.prod RB).effect) (by rw [Fintype.sum_prod_type]; exact M.sum_conjTranspose_branch_mul_branch)
    (RA.prod RB).normalized hU (fun t => c t.1 t.2) (fun t => B t.1 t.2) (fun t => π t.1 t.2)
    (fun t => hbranch t.1 t.2) (fun t => hperm t.1 t.2)
  exact congrFun h w

/-- **Local byproducts.** The same with product byproducts `B^A_{xy} ⊗ B^B_{xy}` that
permute the local readouts: the referee applies the classical permutations
`(a, b) ↦ (π^A_{xy} a, π^B_{xy} b)`. -/
theorem readoutScheme_localizes_local [Nonempty ιA] [Nonempty ιB] [DecidableEq τA]
    [DecidableEq τB] (RA : FinitePOVM ιA τA) (RB : FinitePOVM ιB τB)
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : Uᴴ * U = 1) (c : σA → σB → ℂ)
    (BA : σA → σB → Matrix ιA ιA ℂ) (BB : σA → σB → Matrix ιB ιB ℂ)
    (πA : σA → σB → Equiv.Perm τA) (πB : σA → σB → Equiv.Perm τB)
    (hbranch : ∀ x y, M.branch x y = c x y • ((BA x y ⊗ₖ BB x y) * U))
    (hpermA : ∀ x y, c x y ≠ 0 → ∀ a, (BA x y)ᴴ * RA.effect a * BA x y = RA.effect (πA x y a))
    (hpermB : ∀ x y, c x y ≠ 0 → ∀ b, (BB x y)ᴴ * RB.effect b * BB x y = RB.effect (πB x y b)) :
    LocalizesPOVM (M.readoutScheme RA RB fun p q => (πA p.1 q.1 p.2, πB p.1 q.1 q.2))
      M.resource fun w => Uᴴ * (RA.prod RB).effect w * U :=
  M.readoutScheme_localizes RA RB hU c (fun x y => BA x y ⊗ₖ BB x y)
    (fun x y => (πA x y).prodCongr (πB x y)) hbranch fun x y hc z => by
      rw [FinitePOVM.prod_effect, FinitePOVM.prod_effect, conjTranspose_kronecker,
        ← mul_kronecker_mul, ← mul_kronecker_mul, hpermA x y hc, hpermB x y hc]
      rfl

omit [Fintype δ] [DecidableEq δ] in
/-- The readout of the corrected protocol's channel. If the corrections permute the product
readout, `C† (R^A_a ⊗ R^B_b) C = R^A_{π^A a} ⊗ R^B_{π^B b}`, it is the destructive
measurement channel of the readout scheme whose referee applies the inverse permutations. -/
theorem measChannel_comp_operationalChannel [DecidableEq τA] [DecidableEq τB]
    {corrA : σA → σB → Matrix ιA ιA ℂ} {corrB : σA → σB → Matrix ιB ιB ℂ}
    (hA : ∀ x y, corrA x y ∈ unitaryGroup ιA ℂ) (hB : ∀ x y, corrB x y ∈ unitaryGroup ιB ℂ)
    (RA : FinitePOVM ιA τA) (RB : FinitePOVM ιB τB)
    (πA : σA → σB → Equiv.Perm τA) (πB : σA → σB → Equiv.Perm τB)
    (hcA : ∀ x y a, (corrA x y)ᴴ * RA.effect a * corrA x y = RA.effect (πA x y a))
    (hcB : ∀ x y b, (corrB x y)ᴴ * RB.effect b * corrB x y = RB.effect (πB x y b)) :
    (measChannel (RA.prod RB).effect).comp (M.toProtocol corrA corrB hA hB).operationalChannel =
      measChannel (localizationEffect
        (M.readoutScheme RA RB fun p q => ((πA p.1 q.1).symm p.2, (πB p.1 q.1).symm q.2))
        M.resource) := by
  have hloc : localizationEffect
      (M.readoutScheme RA RB fun p q => ((πA p.1 q.1).symm p.2, (πB p.1 q.1).symm q.2))
        M.resource = fun w => ∑ t : σA × σB,
          ((corrA t.1 t.2 ⊗ₖ corrB t.1 t.2) * M.branch t.1 t.2)ᴴ * (RA.prod RB).effect w *
            ((corrA t.1 t.2 ⊗ₖ corrB t.1 t.2) * M.branch t.1 t.2) := by
    funext w
    rw [localizationEffect_readoutScheme]
    have h := relabeledEffect_symm (fun t : σA × σB => M.branch t.1 t.2) (RA.prod RB).effect
      (fun t => (πA t.1 t.2).prodCongr (πB t.1 t.2)) w
    simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map] at h
    rw [h]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hC : (corrA t.1 t.2 ⊗ₖ corrB t.1 t.2)ᴴ * (RA.prod RB).effect w *
        (corrA t.1 t.2 ⊗ₖ corrB t.1 t.2) =
          (RA.prod RB).effect ((πA t.1 t.2) w.1, (πB t.1 t.2) w.2) := by
      rw [FinitePOVM.prod_effect, FinitePOVM.prod_effect, conjTranspose_kronecker,
        ← mul_kronecker_mul, ← mul_kronecker_mul, hcA, hcB]
    rw [← hC, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hloc, measChannel_sum]
  ext X : 1
  simp only [LinearMap.comp_apply, operationalChannel_toProtocol, LinearMap.sum_apply, map_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← LinearMap.comp_apply, measChannel_comp_adConj]

/-- **Diamond-error monotonicity under terminal readout.** Let a corrected LOSCC protocol
`M.toProtocol corrA corrB` approximate `Ad_U`, and let its corrections permute a fixed
product readout. Moving the corrections into the referee gives a destructive localization
(no quantum operation depends on the remote record) whose measurement channel has normalized
diamond error to the target measurement `U† (R^A_a ⊗ R^B_b) U` at most the protocol's
normalized diamond error to `Ad_U`. -/
theorem diamondError_readoutScheme_le [DecidableEq τA] [DecidableEq τB]
    {corrA : σA → σB → Matrix ιA ιA ℂ} {corrB : σA → σB → Matrix ιB ιB ℂ}
    (hA : ∀ x y, corrA x y ∈ unitaryGroup ιA ℂ) (hB : ∀ x y, corrB x y ∈ unitaryGroup ιB ℂ)
    (RA : FinitePOVM ιA τA) (RB : FinitePOVM ιB τB)
    (πA : σA → σB → Equiv.Perm τA) (πB : σA → σB → Equiv.Perm τB)
    (hcA : ∀ x y a, (corrA x y)ᴴ * RA.effect a * corrA x y = RA.effect (πA x y a))
    (hcB : ∀ x y b, (corrB x y)ᴴ * RB.effect b * corrB x y = RB.effect (πB x y b))
    (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    diamondError
        (measChannel (localizationEffect
          (M.readoutScheme RA RB fun p q => ((πA p.1 q.1).symm p.2, (πB p.1 q.1).symm q.2))
          M.resource))
        (measChannel fun w => Uᴴ * (RA.prod RB).effect w * U) ≤
      diamondError (M.toProtocol corrA corrB hA hB).operationalChannel (adConj U) := by
  rw [← M.measChannel_comp_operationalChannel hA hB RA RB πA πB hcA hcB,
    ← measChannel_comp_adConj]
  exact (RA.prod RB).diamondError_measChannel_comp_le _ _

/-- **Exact case.** If the corrected protocol implements `Ad_U` exactly and its corrections
permute the product readout, the readout scheme localizes `U† (R^A_a ⊗ R^B_b) U` exactly. -/
theorem readoutScheme_localizes_of_operationalChannel [DecidableEq τA] [DecidableEq τB]
    {corrA : σA → σB → Matrix ιA ιA ℂ} {corrB : σA → σB → Matrix ιB ιB ℂ}
    (hA : ∀ x y, corrA x y ∈ unitaryGroup ιA ℂ) (hB : ∀ x y, corrB x y ∈ unitaryGroup ιB ℂ)
    (RA : FinitePOVM ιA τA) (RB : FinitePOVM ιB τB)
    (πA : σA → σB → Equiv.Perm τA) (πB : σA → σB → Equiv.Perm τB)
    (hcA : ∀ x y a, (corrA x y)ᴴ * RA.effect a * corrA x y = RA.effect (πA x y a))
    (hcB : ∀ x y b, (corrB x y)ᴴ * RB.effect b * corrB x y = RB.effect (πB x y b))
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hP : (M.toProtocol corrA corrB hA hB).operationalChannel = adConj U) :
    LocalizesPOVM
      (M.readoutScheme RA RB fun p q => ((πA p.1 q.1).symm p.2, (πB p.1 q.1).symm q.2))
      M.resource fun w => Uᴴ * (RA.prod RB).effect w * U := by
  rw [localizesPOVM_iff]
  apply measChannel_injective
  rw [← M.measChannel_comp_operationalChannel hA hB RA RB πA πB hcA hcB, hP,
    measChannel_comp_adConj]

end SharedMeasurement

end NLQC.Core
