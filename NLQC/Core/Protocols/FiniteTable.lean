module

public import NLQC.Core.Protocols.FiniteGroupRandom
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Convex.Birkhoff

@[expose] public section

/-!
# The finite-table protocol and its certificate
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker

section BlockNorm

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem opNorm_le_of_conjTranspose_mul_self_le {n m : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix m n ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : (c ^ 2 • (1 : Matrix n n ℂ) - Aᴴ * A).PosSemidef) : opNorm A ≤ c := by
  have h0 : (0 : Matrix n n ℂ) ≤ Aᴴ * A := by
    rw [Matrix.nonneg_iff_posSemidef]; exact posSemidef_conjTranspose_mul_self A
  have hle : Aᴴ * A ≤ c ^ 2 • (1 : Matrix n n ℂ) := h
  have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle h0
  rw [← opNorm_eq_l2_opNorm, ← opNorm_eq_l2_opNorm, opNorm_adjoint_mul_self] at hn
  have h1 : opNorm (c ^ 2 • (1 : Matrix n n ℂ)) ≤ c ^ 2 := by
    rw [opNorm_smul_real, abs_of_nonneg (sq_nonneg c)]
    exact (mul_le_mul_of_nonneg_left opNorm_one_le (sq_nonneg c)).trans (le_of_eq (mul_one _))
  have := hn.trans h1
  exact (pow_le_pow_iff_left₀ (opNorm_nonneg _) hc two_ne_zero).mp this

theorem sub_conjTranspose_mul_self_posSemidef {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {c : ℝ} (hA : opNorm A ≤ c) :
    (c ^ 2 • (1 : Matrix n n ℂ) - Aᴴ * A).PosSemidef := by
  have h1 : Aᴴ * A ≤ algebraMap ℝ (Matrix n n ℂ) (‖A‖ ^ 2) :=
    CStarAlgebra.star_mul_le_algebraMap_norm_sq A
  have h2 : algebraMap ℝ (Matrix n n ℂ) (‖A‖ ^ 2) ≤ algebraMap ℝ (Matrix n n ℂ) (c ^ 2) := by
    rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← sub_smul]
    refine PosSemidef.one.smul ?_
    rw [← opNorm_eq_l2_opNorm]
    have := pow_le_pow_left₀ (opNorm_nonneg A) hA 2
    exact_mod_cast sub_nonneg.mpr this
  have h3 := h1.trans h2
  rwa [Algebra.algebraMap_eq_smul_one, Matrix.le_iff] at h3

theorem ProjectiveResolution.opNorm_sum_kronecker_le {ι α β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (P : ProjectiveResolution ι α)
    (Y : ι → Matrix β β ℂ) {c : ℝ} (hc : 0 ≤ c) (hY : ∀ i, opNorm (Y i) ≤ c) :
    opNorm (∑ i, P.proj i ⊗ₖ Y i) ≤ c := by
  apply opNorm_le_of_conjTranspose_mul_self_le _ hc
  have hgram : (∑ i, P.proj i ⊗ₖ Y i)ᴴ * (∑ j, P.proj j ⊗ₖ Y j) =
      ∑ i, P.proj i ⊗ₖ ((Y i)ᴴ * Y i) := by
    rw [conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single i]
    · rw [conjTranspose_kronecker, (P.isHermitian_proj i).eq, ← mul_kronecker_mul,
        P.proj_mul_proj]
      simp
    · intro j _ hj
      rw [conjTranspose_kronecker, (P.isHermitian_proj i).eq, ← mul_kronecker_mul,
        P.proj_mul_proj]
      simp [Ne.symm hj]
    · simp
  have hone : c ^ 2 • (1 : Matrix (α × β) (α × β) ℂ) = ∑ i, P.proj i ⊗ₖ (c ^ 2 • (1 : Matrix β β ℂ)) := by
    rw [← sum_kronecker, P.sum_proj, kronecker_smul, one_kronecker_one]
  rw [hgram, hone, ← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun i _ => ?_
  rw [← kronecker_sub']
  have hP : (P.proj i).PosSemidef := by
    have : P.proj i = (P.proj i)ᴴ * P.proj i := by
      rw [(P.isHermitian_proj i).eq, P.proj_mul_proj]; simp
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  exact hP.kronecker (sub_conjTranspose_mul_self_posSemidef _ (hY i))

end BlockNorm

section Table

variable {ι α β T : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
variable [Fintype β] [DecidableEq β] [Fintype T] [DecidableEq T]

/-- `T_{σ⁻¹} = ∑ |σ⁻¹ h⟩⟨h|`: the entry in row `h'`, column `h` is one iff `h = σ h'`. -/
def permMatrix (σ : Equiv.Perm T) : Matrix T T ℂ := Matrix.of fun h' h => if h = σ h' then 1 else 0

theorem permMatrix_conjTranspose_mul_self (σ : Equiv.Perm T) :
    (permMatrix σ)ᴴ * permMatrix σ = 1 := by
  ext h h'
  simp only [Matrix.mul_apply, conjTranspose_apply, permMatrix, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm h)]
  · by_cases hh : h = h' <;> simp [hh, eq_comm]
  · intro x _ hx
    have : h ≠ σ x := fun e => hx (by rw [e, Equiv.symm_apply_apply])
    simp [this]
  · simp

/-- A controlled family of unitaries `∑ Pₓ ⊗ Vₓ` is unitary. -/
theorem ProjectiveResolution.sum_kronecker_conjTranspose_mul_self (P : ProjectiveResolution ι α)
    {γ : Type} [Fintype γ] [DecidableEq γ] (V : ι → Matrix γ γ ℂ) (hV : ∀ x, (V x)ᴴ * V x = 1) :
    (∑ x, P.proj x ⊗ₖ V x)ᴴ * ∑ x, P.proj x ⊗ₖ V x = 1 := by
  rw [conjTranspose_sum, Matrix.sum_mul]
  have h : ∀ i, (P.proj i ⊗ₖ V i)ᴴ * ∑ j, P.proj j ⊗ₖ V j = P.proj i ⊗ₖ (1 : Matrix γ γ ℂ) := by
    intro i
    rw [Matrix.mul_sum, Finset.sum_eq_single i]
    · rw [conjTranspose_kronecker, (P.isHermitian_proj i).eq, ← mul_kronecker_mul,
        P.proj_mul_proj, hV]
      simp
    · intro j _ hj
      rw [conjTranspose_kronecker, (P.isHermitian_proj i).eq, ← mul_kronecker_mul,
        P.proj_mul_proj]
      simp [Ne.symm hj]
    · simp
  simp only [h]
  rw [← sum_kronecker, P.sum_proj, one_kronecker_one]

theorem ProjectiveResolution.sum_kronecker_mem_unitaryGroup (P : ProjectiveResolution ι α)
    {γ : Type} [Fintype γ] [DecidableEq γ] (V : ι → Matrix γ γ ℂ)
    (hV : ∀ x, V x ∈ unitaryGroup γ ℂ) : ∑ x, P.proj x ⊗ₖ V x ∈ unitaryGroup (α × γ) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact P.sum_kronecker_conjTranspose_mul_self V fun x => by
    have := hV x
    rwa [mem_unitaryGroup_iff', star_eq_conjTranspose] at this

variable (P : ProjectiveResolution ι α) (π : ι → Equiv.Perm T) (Q : T → Matrix β β ℂ)
variable (hQ : ∀ j, Q j ∈ unitaryGroup β ℂ)

/-- Alice's controlled permutation `∑ Pₓ ⊗ T_{πₓ⁻¹}`. -/
def controlledPerm : Matrix (α × T) (α × T) ℂ := ∑ x, P.proj x ⊗ₖ permMatrix (π x)

/-- Bob's controlled table `∑ⱼ Qⱼ ⊗ |j⟩⟨j|`. -/
def controlledTable : Matrix (β × T) (β × T) ℂ := ∑ h, Q h ⊗ₖ single h h (1 : ℂ)

include hQ in
theorem controlledTable_conjTranspose_mul_self :
    (controlledTable Q)ᴴ * controlledTable Q = 1 := by
  rw [controlledTable, conjTranspose_sum, Matrix.sum_mul]
  have h : ∀ h, (Q h ⊗ₖ single h h (1 : ℂ))ᴴ * ∑ h', Q h' ⊗ₖ single h' h' (1 : ℂ) =
      (1 : Matrix β β ℂ) ⊗ₖ single h h (1 : ℂ) := by
    intro h
    rw [Matrix.mul_sum, Finset.sum_eq_single h]
    · rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_single, star_one,
        single_mul_single_same, one_mul]
      have := hQ h
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at this
      rw [this]
    · intro h' _ hh'
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_single]
      simp [Ne.symm hh']
    · simp
  simp only [h]
  rw [← kronecker_sum, sum_single_one, one_kronecker_one]

variable [AddCommGroup T] (X : CharacterTable T T)

/-- Bob's instrument before slicing: controlled table, then the Fourier
transform of the resource register. -/
noncomputable def tableBob : Matrix (β × T) (β × T) ℂ :=
  ((1 : Matrix β β ℂ) ⊗ₖ fourier X) * controlledTable Q

include hQ in
theorem tableBob_conjTranspose_mul_self : (tableBob Q X)ᴴ * tableBob Q X = 1 := by
  rw [tableBob, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (1 ⊗ₖ _),
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    fourier_conjTranspose_mul_self, one_kronecker_one, Matrix.one_mul,
    controlledTable_conjTranspose_mul_self Q hQ]

/-- The finite-table shared measurement for one permutation tuple. -/
noncomputable def tableMeasurement : SharedMeasurement α β T T T T where
  resource := maxEntangled T
  resource_unit := isUnitVector_maxEntangled
  krausA ℓ := (controlledPerm P π).submatrix (fun a => (a, ℓ)) id
  krausB m := (tableBob Q X).submatrix (fun b => (b, m)) id
  normalizedA := by
    rw [sum_conjTranspose_rowSlice', controlledPerm]
    exact P.sum_kronecker_conjTranspose_mul_self _ fun x => permMatrix_conjTranspose_mul_self _
  normalizedB := by
    rw [sum_conjTranspose_rowSlice']
    exact tableBob_conjTranspose_mul_self Q hQ X

omit [Fintype T] [AddCommGroup T] in
theorem slicePerm (ℓ h : T) :
    ((controlledPerm P π).submatrix (fun a => (a, ℓ)) id).submatrix id (fun a => (a, h)) =
      ∑ x, (if h = π x ℓ then (1 : ℂ) else 0) • P.proj x := by
  rw [submatrix_submatrix, controlledPerm, submatrix_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Function.comp_id, Function.id_comp, kronecker_submatrix_snd]
  rfl

theorem sliceTable (m h' : T) :
    ((tableBob Q X).submatrix (fun b => (b, m)) id).submatrix id (fun b => (b, h')) =
      fourier X m h' • Q h' := by
  rw [submatrix_submatrix, tableBob, controlledTable, Matrix.mul_sum, submatrix_sum]
  simp only [← mul_kronecker_mul, Matrix.one_mul, Function.comp_id, Function.id_comp,
    kronecker_submatrix_snd]
  rw [Finset.sum_eq_single h']
  · rw [mul_single_apply_same, mul_one]
  · intro h _ hh
    simp [Ne.symm hh]
  · simp

theorem branch_tableMeasurement (ℓ m : T) :
    (tableMeasurement P π Q hQ X).branch ℓ m =
      ∑ x, ((invSqrtCard T : ℂ) * fourier X m (π x ℓ)) • (P.proj x ⊗ₖ Q (π x ℓ)) := by
  rw [SharedMeasurement.branch, kronecker_mul_insertResource]
  simp only [tableMeasurement, slicePerm, sliceTable, maxEntangled, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [sum_kronecker, kronecker_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (π x ℓ)]
  · simp
  · intro h _ hh
    simp [hh]
  · simp

/-- The corrected unitary `C_{ℓ,π} = ∑ Pₓ ⊗ Q_ℓ† Q_{πₓ(ℓ)}`. -/
def tableTarget (ℓ : T) : Matrix (α × β) (α × β) ℂ := ∑ x, P.proj x ⊗ₖ ((Q ℓ)ᴴ * Q (π x ℓ))

omit [Fintype T] [DecidableEq T] [AddCommGroup T] in
include hQ in
theorem tableTarget_mem_unitaryGroup (ℓ : T) : tableTarget P π Q ℓ ∈ unitaryGroup (α × β) ℂ :=
  P.sum_kronecker_mem_unitaryGroup _ fun x =>
    mul_mem (by simpa [star_eq_conjTranspose] using Unitary.star_mem (hQ ℓ)) (hQ _)

/-- **Exact branch identity** (`prop:branch`, `eq:branch`): before correction,
outcome `(ℓ, m)` is `|T|⁻¹ (χ̄_m(πₓ(ℓ)) phases ⊗ Q_ℓ) C_{ℓ,π}`. -/
theorem branch_tableMeasurement_eq (ℓ m : T) :
    (tableMeasurement P π Q hQ X).branch ℓ m =
      ((invSqrtCard T : ℂ) ^ 2) •
        ((P.spectral (fun x => star (X.χ m (π x ℓ))) ⊗ₖ Q ℓ) * tableTarget P π Q ℓ) := by
  have hQQ : Q ℓ * (Q ℓ)ᴴ = 1 := by
    have := hQ ℓ
    rwa [mem_unitaryGroup_iff, star_eq_conjTranspose] at this
  rw [branch_tableMeasurement, tableTarget, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_kronecker_mul, ProjectiveResolution.spectral_mul_proj, ← Matrix.mul_assoc, hQQ,
    Matrix.one_mul, smul_kronecker, smul_smul]
  congr 1
  simp only [fourier, Matrix.of_apply]
  ring

include hQ X in
/-- **Finite-table certificate** (`eq:channel` and the mixing step of
`thm:centroid`). Alice privately samples the permutation tuple `π s` with
probability `p s`. If every sector's transport mean
`Mₓ = ∑ₛ pₛ |T|⁻¹ ∑_ℓ Q_ℓ† Q_{πₛₓ(ℓ)}` is within `ε` of `gₓ`, the protocol
implements `∑ Pₓ ⊗ gₓ` with normalized diamond error at most `2ε`, using a
maximally entangled resource of Schmidt rank at most `|T|`. -/
theorem hasApproxLOSCC_controlled_table (g : ι → Matrix β β ℂ) (hg : ∀ x, g x ∈ unitaryGroup β ℂ)
    {S : Type} [Fintype S] (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1)
    (π : S → ι → Equiv.Perm T) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x, opNorm (∑ s, ((p s / Fintype.card T : ℝ) : ℂ) • ∑ ℓ, (Q ℓ)ᴴ * Q (π s x ℓ) - g x)
      ≤ ε) :
    HasApproxLOSCC (∑ x, P.proj x ⊗ₖ g x) (Fintype.card T) (2 * ε) := by
  set M := (tableMeasurement P (fun _ => Equiv.refl T) Q hQ X).mixA
    (fun s => (tableMeasurement P (π s) Q hQ X).krausA)
    (fun s => (tableMeasurement P (π s) Q hQ X).normalizedA) p hp hsum
  set c : ℝ := invSqrtCard T
  have hbr : ∀ q m, M.branch q m = ((√(p q.1) : ℝ) * (c : ℂ) ^ 2) •
      ((P.spectral (fun x => star (X.χ m (π q.1 x q.2))) ⊗ₖ Q q.2) *
        tableTarget P (π q.1) Q q.2) := by
    intro q m
    rw [SharedMeasurement.branch_mixA, ← smul_smul]
    exact congrArg _ (branch_tableMeasurement_eq P (π q.1) Q hQ X q.2 m)
  have hR : schmidtRank M.resource ≤ Fintype.card T := schmidtRank_le_card_left _
  have hC := P.sum_kronecker_mem_unitaryGroup g hg
  refine (hasApproxLOSCC_of_branch_eq M _ _ _ ?_ ?_ (fun q _ => tableTarget P (π q.1) Q q.2)
    (fun q _ => tableTarget_mem_unitaryGroup P _ Q hQ _) hbr (one_mem _) (one_mem _) hC
    hR).mono ?_
  · exact fun q m => P.spectral_mem_unitaryGroup fun x => by rw [norm_star, X.norm_eq_one]
  · exact fun q _ => hQ q.2
  have hc2 := invSqrtCard_sq (G := T)
  have hns : ∀ s, Complex.normSq ((√(p s) : ℝ) * (c : ℂ) ^ 2) = p s * c ^ 4 := by
    intro s
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (hp s),
      ← Complex.ofReal_pow, Complex.normSq_ofReal]
    ring
  have hcoef : ∀ s, (Fintype.card T : ℂ) * ((p s * c ^ 4 : ℝ) : ℂ) =
      ((p s / Fintype.card T : ℝ) : ℂ) := by
    intro s
    have hT : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    field_simp
    linear_combination (p s * (c ^ 2 * Fintype.card T + 1)) * hc2
  have hmean : ∑ q : S × T, ∑ m : T, (Complex.normSq ((√(p q.1) : ℝ) * (c : ℂ) ^ 2) : ℂ) •
      ((1 : Matrix α α ℂ) ⊗ₖ (1 : Matrix β β ℂ) * tableTarget P (π q.1) Q q.2) =
      ∑ x, P.proj x ⊗ₖ ∑ s, ((p s / Fintype.card T : ℝ) : ℂ) • ∑ ℓ, (Q ℓ)ᴴ * Q (π s x ℓ) := by
    simp only [hns, one_kronecker_one, Matrix.one_mul, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hcoef, Fintype.sum_prod_type, tableTarget,
      kronecker_sum, Finset.smul_sum, kronecker_smul]
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm]
    exact Finset.sum_comm
  rw [hmean, ← Finset.sum_sub_distrib]
  simp only [← kronecker_sub']
  exact mul_le_mul_of_nonneg_left (P.opNorm_sum_kronecker_le _ hε0 hε) zero_le_two

/-- Marginals of a product distribution on `X → Y`, with values in a module. -/
theorem sum_prod_smul_marginal {X Y M : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [AddCommMonoid M] [Module ℂ M] (w : X → Y → ℝ) (hw : ∀ x, ∑ b, w x b = 1)
    (x₀ : X) (F : Y → M) :
    ∑ s : X → Y, ((∏ x, w x (s x) : ℝ) : ℂ) • F (s x₀) = ∑ b, (w x₀ b : ℂ) • F b := by
  have hF : ∀ s : X → Y, F (s x₀) = ∑ b, (if s x₀ = b then (1 : ℂ) else 0) • F b := by
    intro s; simp
  simp only [hF, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simpa using sum_prod_mul_marginal w hw x₀ (fun c => if c = b then (1 : ℂ) else 0)

include hQ X in
/-- **Finite-table certificate from transport data** (`lem:birkhoff`,
`eq:transportmean`). Let `Bₓ` be doubly stochastic, with `Bₓ ℓ j` the mass
moved from table cell `ℓ` to cell `j` in sector `x`. Alice samples, independently
for every sector, a permutation from a Birkhoff decomposition of `Bₓ`. If the
transport mean `Mₓ = |T|⁻¹ ∑_{ℓ,j} Bₓ ℓ j Q_ℓ† Q_j` is within `ε` of `gₓ` for every
`x`, the protocol implements `∑ Pₓ ⊗ gₓ` with normalized diamond error at
most `2ε` and Schmidt rank at most `|T|`. -/
theorem hasApproxLOSCC_controlled_transport (g : ι → Matrix β β ℂ)
    (hg : ∀ x, g x ∈ unitaryGroup β ℂ) (B : ι → Matrix T T ℝ)
    (hB : ∀ x, B x ∈ doublyStochastic ℝ T) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x, opNorm ((Fintype.card T : ℂ)⁻¹ • ∑ ℓ, ∑ j, (B x ℓ j : ℂ) • ((Q ℓ)ᴴ * Q j) - g x)
      ≤ ε) :
    HasApproxLOSCC (∑ x, P.proj x ⊗ₖ g x) (Fintype.card T) (2 * ε) := by
  choose w hw0 hw1 hwB using fun x => exists_eq_sum_perm_of_mem_doublyStochastic (hB x)
  set p : (ι → Equiv.Perm T) → ℝ := fun s => ∏ x, w x (s x)
  have hp : ∀ s, 0 ≤ p s := fun s => Finset.prod_nonneg fun x _ => hw0 x (s x)
  have hsum : ∑ s, p s = 1 := by
    rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset Finset.univ w]
    simp [hw1]
  refine hasApproxLOSCC_controlled_table P Q hQ X g hg p hp hsum (fun s => s) hε0 fun x => ?_
  convert hε x using 2
  congr 1
  set F : T → T → Matrix β β ℂ := fun ℓ j => (Q ℓ)ᴴ * Q j
  have hrow : ∀ ℓ, ∑ j, (B x ℓ j : ℂ) • F ℓ j = ∑ σ, (w x σ : ℂ) • F ℓ (σ ℓ) := by
    intro ℓ
    have hB' : ∀ j, (B x ℓ j : ℂ) = ∑ σ, (w x σ : ℂ) * (if j = σ ℓ then 1 else 0) := by
      intro j
      rw [← hwB x]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Equiv.Perm.permMatrix,
        PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
      push_cast
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs <;> simp
    simp only [hB', Finset.sum_smul, mul_smul, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_comm]
    simp
  have hcol : ∀ ℓ, ∑ s, (p s : ℂ) • F ℓ (s x ℓ) = ∑ σ, (w x σ : ℂ) • F ℓ (σ ℓ) :=
    fun ℓ => sum_prod_smul_marginal (M := Matrix β β ℂ) w hw1 x
      (fun σ : Equiv.Perm T => F ℓ (σ ℓ))
  calc ∑ s, ((p s / Fintype.card T : ℝ) : ℂ) • ∑ ℓ, (Q ℓ)ᴴ * Q (s x ℓ)
      = (Fintype.card T : ℂ)⁻¹ • ∑ ℓ, ∑ s, (p s : ℂ) • F ℓ (s x ℓ) := by
        simp only [F, Finset.smul_sum, smul_smul, div_eq_inv_mul, Complex.ofReal_mul,
          Complex.ofReal_inv, Complex.ofReal_natCast]
        exact Finset.sum_comm
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [hcol, ← hrow]

end Table

end NLQC.Core
