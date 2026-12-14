module

public import NLQC.Core.Localization.NiceBellLocalization

@[expose] public section

/-!
# Finite blind-teleportation localization
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication
open scoped Kronecker ComplexOrder

/-! ### Monomial matrices -/

section Monomial

variable {Z W : Type*} [Fintype Z] [DecidableEq Z]

/-- Every row has at most one nonzero entry (for a unitary: a permutation with phases). -/
def IsRowMonomial (P : Matrix Z Z ℂ) : Prop := ∀ z, ∃ z', ∀ w, w ≠ z' → P z w = 0

omit [DecidableEq Z] in
theorem IsRowMonomial.mul {P P' : Matrix Z Z ℂ} (h : IsRowMonomial P) (h' : IsRowMonomial P') :
    IsRowMonomial (P * P') := by
  intro z
  obtain ⟨z₁, hz₁⟩ := h z
  obtain ⟨z₂, hz₂⟩ := h' z₁
  refine ⟨z₂, fun w hw => ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single z₁]
  · rw [hz₂ w hw, mul_zero]
  · intro v _ hv
    rw [hz₁ v hv, zero_mul]
  · simp

omit [Fintype Z] in
theorem isRowMonomial_one : IsRowMonomial (1 : Matrix Z Z ℂ) :=
  fun z => ⟨z, fun w hw => by rw [Matrix.one_apply_ne (Ne.symm hw)]⟩

omit [Fintype Z] [DecidableEq Z] in
theorem IsRowMonomial.smul {P : Matrix Z Z ℂ} (h : IsRowMonomial P) (c : ℂ) :
    IsRowMonomial (c • P) := by
  intro z
  obtain ⟨z', hz'⟩ := h z
  exact ⟨z', fun w hw => by rw [Matrix.smul_apply, hz' w hw, smul_zero]⟩

/-- A unitary row-monomial matrix has a row-monomial adjoint. -/
theorem IsRowMonomial.star_of_unitary {P : Matrix Z Z ℂ} (hP : P ∈ unitaryGroup Z ℂ)
    (h : IsRowMonomial P) : IsRowMonomial (star P) := by
  choose f hf using h
  have hPP : P * star P = 1 := (mem_unitaryGroup_iff).mp hP
  -- A nonzero entry `P z w` forces `f z = w`.
  have hfz : ∀ z w, P z w ≠ 0 → f z = w := fun z w hzw => by
    by_contra hne
    exact hzw (hf z w (Ne.symm hne))
  intro w
  -- Column `w` of `P` has at most one nonzero entry.
  by_cases hex : ∃ z, P z w ≠ 0
  · obtain ⟨z₀, hz₀⟩ := hex
    refine ⟨z₀, fun z hz => ?_⟩
    rw [star_apply, star_eq_zero]
    by_contra hzw
    have h1 := congrFun (congrFun hPP z) z₀
    rw [Matrix.one_apply_ne hz, Matrix.mul_apply, Finset.sum_eq_single w] at h1
    · rw [star_apply] at h1
      exact mul_ne_zero hzw (star_ne_zero.mpr hz₀) h1
    · intro v _ hv
      rw [hf z v (by rw [hfz z w hzw]; exact hv), zero_mul]
    · simp
  · push Not at hex
    exact ⟨w, fun z _ => by rw [star_apply, hex z, star_zero]⟩

omit [Fintype Z] in
theorem IsRowMonomial.kronecker {Z' : Type*} [Fintype Z'] [DecidableEq Z']
    {P : Matrix Z Z ℂ} {P' : Matrix Z' Z' ℂ} (h : IsRowMonomial P) (h' : IsRowMonomial P') :
    IsRowMonomial (P ⊗ₖ P') := by
  intro z
  obtain ⟨z₁, hz₁⟩ := h z.1
  obtain ⟨z₂, hz₂⟩ := h' z.2
  refine ⟨(z₁, z₂), fun w hw => ?_⟩
  rw [kronecker_apply]
  by_cases h1 : w.1 = z₁
  · have h2 : w.2 ≠ z₂ := fun h2 => hw (Prod.ext h1 h2)
    rw [hz₂ _ h2, mul_zero]
  · rw [hz₁ _ h1, zero_mul]

omit [DecidableEq Z] in
/-- **Rows of `K` from a monomial `K M`.** If `M M† = 1` and `K M` is row-monomial, every
conjugated row of `K` is a multiple of a column of `M`. -/
theorem exists_star_row_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix Z ι ℂ}
    {M : Matrix ι Z ℂ}
    (hM : M * Mᴴ = 1) (h : IsRowMonomial (K * M)) (z : Z) :
    ∃ z', ∃ c : ℂ, (fun p => star (K z p)) = c • fun p => M p z' := by
  obtain ⟨z', hz'⟩ := h z
  refine ⟨z', star ((K * M) z z'), funext fun p => ?_⟩
  have hK : K = K * M * Mᴴ := by rw [Matrix.mul_assoc, hM, Matrix.mul_one]
  have hrow : K z p = (K * M) z z' * star (M p z') := by
    conv_lhs => rw [hK]
    rw [Matrix.mul_apply, Finset.sum_eq_single z']
    · rfl
    · intro w _ hw
      rw [hz' w hw, zero_mul]
    · simp
  rw [hrow, star_mul', star_star, Pi.smul_apply, smul_eq_mul]

end Monomial

/-! ### The finite Vaidman hierarchy -/

section Hierarchy

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]

/-- `V̄_k` (`eq:VaidmanHierarchy2`): `V̄₀` are the monomial unitaries and
`V̄_{k+1} = {N | N† (W_a ⊗ W_{a'}) N ∈ V̄_k for all a, a'}`. -/
def vbar (E : UnitaryErrorBasis Q S) : ℕ → Set (Matrix (Q × Q) (Q × Q) ℂ)
  | 0 => {N | N ∈ unitaryGroup (Q × Q) ℂ ∧ IsRowMonomial N}
  | k + 1 => {N | N ∈ unitaryGroup (Q × Q) ℂ ∧
      ∀ a a', star N * (E.W a ⊗ₖ E.W a') * N ∈ vbar E k}

/-- `V_k` (`eq:VaidmanHierarchy`): `V₀ = V̄₀` and
`V_{k+1} = {M | M† (I ⊗ W_b) M ∈ V̄_k for all b}`. Level `k` uses `2·3^{k-1}` … ebits in
the finite Vaidman scheme (one ebit at level 1, three at level 2). -/
def vaidman (E : UnitaryErrorBasis Q S) : ℕ → Set (Matrix (Q × Q) (Q × Q) ℂ)
  | 0 => vbar E 0
  | k + 1 => {M | M ∈ unitaryGroup (Q × Q) ℂ ∧
      ∀ b, star M * ((1 : Matrix Q Q ℂ) ⊗ₖ E.W b) * M ∈ vbar E k}

theorem mem_vbar_unitary {E : UnitaryErrorBasis Q S} {k : ℕ} {N : Matrix (Q × Q) (Q × Q) ℂ}
    (h : N ∈ vbar E k) : N ∈ unitaryGroup (Q × Q) ℂ := by
  cases k <;> exact h.1

/-- If every `W_s` is monomial (Pauli, Weyl–Heisenberg), `V₁ ⊆ V₂`. -/
theorem vaidman_one_subset_two {E : UnitaryErrorBasis Q S} (hW : ∀ s, IsRowMonomial (E.W s)) :
    vaidman E 1 ⊆ vaidman E 2 := by
  intro M ⟨hM, hb⟩
  refine ⟨hM, fun b => ⟨(hb b).1, fun a a' => ⟨?_, ?_⟩⟩⟩
  · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem (hb b).1)
      (kronecker_mem_unitaryGroup (E.mem a) (E.mem a'))) (hb b).1
  · exact (((hb b).2.star_of_unitary (hb b).1).mul ((hW a).kronecker (hW a'))).mul (hb b).2

end Hierarchy

/-! ### Shared facts on bases and Bell vectors -/

section Basis

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]

/-- The columns of a unitary are orthonormal. -/
theorem orthonormal_columns {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M ∈ unitaryGroup ι ℂ) (c c' : ι) :
    ∑ p, star (M p c) * M p c' = if c = c' then 1 else 0 := by
  have h := congrFun (congrFun ((mem_unitaryGroup_iff').mp hM) c) c'
  rw [Matrix.mul_apply] at h
  rw [← Matrix.one_apply, ← h]
  rfl

/-- The columns of a unitary form a rank-one POVM. -/
theorem sum_pureState_columns {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M ∈ unitaryGroup ι ℂ) : ∑ k, pureState (fun p => M p k) = 1 := by
  rw [← (mem_unitaryGroup_iff).mp hM]
  ext i j
  simp [pureState, vecMulVec_apply, Matrix.mul_apply, Matrix.sum_apply, star_eq_conjTranspose]

/-- The Bell vectors form a rank-one POVM. -/
theorem sum_pureState_bellVector [Nonempty Q] (E : UnitaryErrorBasis Q S) :
    ∑ b, pureState (bellVector E b) = 1 :=
  (bellResolution E).sum_proj

end Basis

/-! ### One ebit -/

section OneEbit

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype S] [DecidableEq S]

/-- Bob's teleportation byproduct for Alice: `K_b = M† (I ⊗ W_b)`. -/
def oneEbitKernel (E : UnitaryErrorBasis Q S) (M : Matrix (Q × Q) (Q × Q) ℂ) (b : S) :
    Matrix (Q × Q) (Q × Q) ℂ :=
  star M * ((1 : Matrix Q Q ℂ) ⊗ₖ E.W b)

omit [Nonempty Q] in
/-- **One-ebit amplitude.** Alice's outcome `z` (her data and resource half in the basis
`M`) and Bob's Bell outcome `b` have amplitude `w = d⁻¹ · conj(K_b)_{z ·}`. -/
theorem localAmplitude_oneEbit (E : UnitaryErrorBasis Q S) (M : Matrix (Q × Q) (Q × Q) ℂ)
    (z : Q × Q) (b : S) :
    localAmplitude (maxEntangled Q) (fun p => M p z) (bellVector E b) =
      ((invSqrtCard Q : ℂ) ^ 2) • fun p => star (oneEbitKernel E M b z p) := by
  funext p
  obtain ⟨i, j⟩ := p
  have hL : ∀ r, ∑ s, M (i, r) z * bellVector E b (j, s) * star (maxEntangled Q (r, s)) =
      ((invSqrtCard Q : ℂ) ^ 2) * (M (i, r) z * star (E.W b r j)) := fun r => by
    rw [Finset.sum_eq_single r (fun s _ hs => by simp [maxEntangled, Ne.symm hs]) (by simp)]
    simp only [bellVector, maxEntangled, ite_true, star_invSqrtCard]
    ring
  have hR : oneEbitKernel E M b z (i, j) = ∑ r, star (M (i, r) z) * E.W b r j := by
    simp only [oneEbitKernel, Matrix.mul_apply, kroneckerMap_apply, star_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [Matrix.one_apply_ne hi']) (by simp)]
    simp
  simp only [localAmplitude, hL, hR, Pi.smul_apply, smul_eq_mul, star_sum, star_mul',
    star_star, Finset.mul_sum]

/-- **One-ebit localization** (Fig. 1a, `eq:1ebit`): for `M ∈ V₁` there is a referee
`f(z, b)` such that Alice's basis measurement `M`, Bob's Bell measurement and one
maximally entangled pair of rank `|Q|` localize the basis `M`. -/
theorem vaidmanOne_localizes (E : UnitaryErrorBasis Q S) {M : Matrix (Q × Q) (Q × Q) ℂ}
    (hM : M ∈ vaidman E 1) :
    ∃ f : Q × Q → S → Q × Q, LocalizesPOVM (rankOneScheme (fun z p => M p z)
      (sum_pureState_columns hM.1) (bellVector E) (sum_pureState_bellVector E) f)
      (maxEntangled Q) (pvmProj M) := by
  have hMM : M * Mᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact (mem_unitaryGroup_iff).mp hM.1
  have hrows : ∀ z b, ∃ z', ∃ c : ℂ,
      (fun p => star (oneEbitKernel E M b z p)) = c • fun p => M p z' := fun z b =>
    exists_star_row_eq hMM (by simpa only [oneEbitKernel] using (hM.2 b).2) z
  choose f c hc using hrows
  refine ⟨f, ?_⟩
  have h := rankOneScheme_localizes (fun z p => M p z) (sum_pureState_columns hM.1)
    (bellVector E) (sum_pureState_bellVector E) f isUnitVector_maxEntangled'
    (orthonormal_columns hM.1) fun z b => ⟨(invSqrtCard Q : ℂ) ^ 2 * c z b, ?_⟩
  · exact h
  · rw [localAmplitude_oneEbit, hc, smul_smul]

/-- The basis `M ∈ V₁` is localizable with the maximally entangled state of rank `|Q|`
(one ebit for qubits). -/
theorem vaidmanOne_isLocalizableWithMaxEnt (E : UnitaryErrorBasis Q S)
    {M : Matrix (Q × Q) (Q × Q) ℂ} (hM : M ∈ vaidman E 1) :
    IsLocalizableWithMaxEnt (pvmProj M) (Fintype.card Q) := by
  obtain ⟨f, hf⟩ := vaidmanOne_localizes E hM
  exact ⟨Q, inferInstance, inferInstance, inferInstance, rfl, Q × Q, S, _, _, _, hf⟩

end OneEbit

/-! ### Three ebits -/

section ThreeEbits

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype S] [DecidableEq S]

omit [Nonempty Q] in
theorem pureState_mulVec_eq {X : Type} [Fintype X] (A : Matrix X X ℂ) (u : X → ℂ) :
    pureState (A *ᵥ u) = A * pureState u * Aᴴ := by
  rw [pureState, pureState, mul_vecMulVec, vecMulVec_mul, star_mulVec]

omit [Fintype Q] [DecidableEq Q] [Nonempty Q] in
theorem pureState_kron {X Y : Type} (u : X → ℂ) (v : Y → ℂ) :
    pureState (fun q : X × Y => u q.1 * v q.2) = pureState u ⊗ₖ pureState v := by
  ext p q
  simp only [kroneckerMap_apply, pureState, vecMulVec_apply, Pi.star_apply, star_mul']
  ring

omit [Fintype Q] [DecidableEq Q] [Nonempty Q] in
theorem pureState_comp {X Y : Type} (v : Y → ℂ) (e : X → Y) :
    pureState (v ∘ e) = (pureState v).submatrix e e := rfl

/-- Alice's and Bob's registers `(data, (R₁, (R₂, R₃)))` regrouped as
`((data, R₁), (R₂, R₃))`. -/
def regroup (Q : Type) : Q × (Q × (Q × Q)) ≃ (Q × Q) × (Q × Q) :=
  (Equiv.prodAssoc Q Q (Q × Q)).symm

omit [Fintype Q] [DecidableEq Q] [Nonempty Q] in
@[simp] theorem regroup_apply (p : Q × (Q × (Q × Q))) :
    regroup Q p = ((p.1, p.2.1), p.2.2) := rfl

/-- Alice's two teleportations: `(A, R₁, R₂, R₃) ↦ ((A, R₂), (R₁, R₃))`. -/
def teleGroup (Q : Type) : Q × (Q × (Q × Q)) ≃ (Q × Q) × (Q × Q) where
  toFun p := ((p.1, p.2.2.1), (p.2.1, p.2.2.2))
  invFun q := (q.1.1, (q.2.1, (q.1.2, q.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Alice's unitary `M` on `(A, R₁)`. -/
def aliceUnitary (M : Matrix (Q × Q) (Q × Q) ℂ) :
    Matrix (Q × (Q × (Q × Q))) (Q × (Q × (Q × Q))) ℂ :=
  (M ⊗ₖ (1 : Matrix (Q × Q) (Q × Q) ℂ)).submatrix (regroup Q) (regroup Q)

omit [Nonempty Q] in
theorem aliceUnitary_mem {M : Matrix (Q × Q) (Q × Q) ℂ} (hM : M ∈ unitaryGroup (Q × Q) ℂ) :
    aliceUnitary M ∈ unitaryGroup (Q × (Q × (Q × Q))) ℂ := by
  rw [mem_unitaryGroup_iff']
  have h := kronecker_mem_unitaryGroup hM (Submonoid.one_mem (unitaryGroup (Q × Q) ℂ))
  rw [mem_unitaryGroup_iff'] at h
  exact IsIsometry.submatrix_equiv (show IsIsometry _ from h) (regroup Q) (regroup Q)

/-- Alice's effect vectors for her Bell outcomes `(a, a')` after applying `M†` to `(A, R₁)`:
`α_{a a'} = (M ⊗ I)(|β_a⟩_{A R₂} |β_{a'}⟩_{R₁ R₃})`. -/
noncomputable def aliceVecTwo (E : UnitaryErrorBasis Q S) (M : Matrix (Q × Q) (Q × Q) ℂ)
    (a : S × S) : Q × (Q × (Q × Q)) → ℂ :=
  aliceUnitary M *ᵥ ((fun q : (Q × Q) × (Q × Q) => bellVector E a.1 q.1 * bellVector E a.2 q.2) ∘
    teleGroup Q)

theorem sum_pureState_aliceVecTwo (E : UnitaryErrorBasis Q S) {M : Matrix (Q × Q) (Q × Q) ℂ}
    (hM : M ∈ unitaryGroup (Q × Q) ℂ) : ∑ a, pureState (aliceVecTwo E M a) = 1 := by
  simp only [aliceVecTwo, pureState_mulVec_eq, pureState_comp, pureState_kron]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  have hsum : ∑ a : S × S, (pureState (bellVector E a.1) ⊗ₖ pureState (bellVector E a.2)).submatrix
      (teleGroup Q) (teleGroup Q) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← submatrix_sum, ← sum_kronecker, ← kronecker_sum, sum_pureState_bellVector,
      one_kronecker_one, submatrix_one_equiv]
  rw [hsum, Matrix.mul_one, ← star_eq_conjTranspose]
  exact (mem_unitaryGroup_iff).mp (aliceUnitary_mem hM)

/-- `N_b = M† (I ⊗ W_b) M`, Bob's correction is `C_b = N_b†`. -/
def bobCorrection (E : UnitaryErrorBasis Q S) (M : Matrix (Q × Q) (Q × Q) ℂ) (b : S) :
    Matrix (Q × Q) (Q × Q) ℂ :=
  star (star M * ((1 : Matrix Q Q ℂ) ⊗ₖ E.W b) * M)

omit [Nonempty Q] in
theorem bobCorrection_mem (E : UnitaryErrorBasis Q S) {M : Matrix (Q × Q) (Q × Q) ℂ}
    (hM : M ∈ unitaryGroup (Q × Q) ℂ) (b : S) : bobCorrection E M b ∈ unitaryGroup (Q × Q) ℂ :=
  Unitary.star_mem (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hM)
    (kronecker_mem_unitaryGroup (Submonoid.one_mem _) (E.mem b))) hM)

/-- Bob's effect vectors for his Bell outcome `b` on `(B, R₁)` followed by `C_b` and the
readout `z` of `(R₂, R₃)`: `β_{b z} = |β_b⟩_{B R₁} ⊗ C_b† |z⟩`. -/
noncomputable def bobVecTwo (E : UnitaryErrorBasis Q S) (M : Matrix (Q × Q) (Q × Q) ℂ)
    (bz : S × (Q × Q)) : Q × (Q × (Q × Q)) → ℂ :=
  (fun q : (Q × Q) × (Q × Q) => bellVector E bz.1 q.1 * star (bobCorrection E M bz.1 bz.2 q.2)) ∘
    regroup Q

theorem sum_pureState_bobVecTwo (E : UnitaryErrorBasis Q S) {M : Matrix (Q × Q) (Q × Q) ℂ}
    (hM : M ∈ unitaryGroup (Q × Q) ℂ) : ∑ bz, pureState (bobVecTwo E M bz) = 1 := by
  have hk : ∀ b z, pureState (fun q : (Q × Q) × (Q × Q) =>
      bellVector E b q.1 * star (bobCorrection E M b z q.2)) =
        pureState (bellVector E b) ⊗ₖ pureState (fun p => star (bobCorrection E M b z p)) :=
    fun b z => pureState_kron _ (fun p => star (bobCorrection E M b z p))
  simp only [bobVecTwo, pureState_comp]
  rw [← submatrix_sum, Fintype.sum_prod_type]
  simp only [hk]
  have hz : ∀ b, ∑ z, pureState (fun p => star (bobCorrection E M b z p)) = 1 := fun b => by
    have := sum_pureState_columns (Unitary.star_mem (bobCorrection_mem E hM b))
    simpa only [star_apply] using this
  simp only [← kronecker_sum, hz, ← sum_kronecker, sum_pureState_bellVector, one_kronecker_one,
    submatrix_one_equiv]

omit [Nonempty Q] in
theorem aliceVecTwo_apply (E : UnitaryErrorBasis Q S) (M : Matrix (Q × Q) (Q × Q) ℂ) (a : S × S)
    (i r₁ r₂ r₃ : Q) :
    aliceVecTwo E M a (i, (r₁, (r₂, r₃))) = ∑ u, ∑ v, M (i, r₁) (u, v) *
      (bellVector E a.1 (u, r₂) * bellVector E a.2 (v, r₃)) := by
  simp only [aliceVecTwo, aliceUnitary, Matrix.mulVec, dotProduct, submatrix_apply,
    kroneckerMap_apply, Function.comp_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single r₂, Finset.sum_eq_single r₃]
  · rw [regroup_apply, regroup_apply]
    simp only [Matrix.one_apply_eq, mul_one]
    rfl
  · intro w _ hw
    simp [Matrix.one_apply, Ne.symm hw, regroup_apply]
  · simp
  · intro w _ hw
    rw [Finset.sum_eq_zero]
    intro w' _
    simp [Matrix.one_apply, Ne.symm hw, regroup_apply]
  · simp

/-- The amplitude with a maximally entangled resource contracts the resource halves. -/
theorem localAmplitude_maxEntangled {ιA ιB ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (α : ιA × ρ → ℂ) (β : ιB × ρ → ℂ) (p : ιA × ιB) :
    localAmplitude (maxEntangled ρ) α β p = (invSqrtCard ρ : ℂ) * ∑ r, α (p.1, r) * β (p.2, r) := by
  rw [localAmplitude, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r (fun s _ hs => by simp [maxEntangled, Ne.symm hs]) (by simp)]
  simp only [maxEntangled, ite_true, Complex.star_def, Complex.conj_ofReal]
  ring

/-- The three-ebit kernel `C_b (W_a ⊗ W_{a'}) M† (I ⊗ W_b)`. -/
def kernelTwo (E : UnitaryErrorBasis Q S) (M : Matrix (Q × Q) (Q × Q) ℂ) (a : S × S) (b : S) :
    Matrix (Q × Q) (Q × Q) ℂ :=
  bobCorrection E M b * (E.W a.1 ⊗ₖ E.W a.2) * star M * ((1 : Matrix Q Q ℂ) ⊗ₖ E.W b)

omit [Nonempty Q] in
theorem kernelTwo_apply (E : UnitaryErrorBasis Q S) (M : Matrix (Q × Q) (Q × Q) ℂ) (a : S × S)
    (b : S) (z : Q × Q) (i j : Q) :
    kernelTwo E M a b z (i, j) = ∑ r₁, ∑ u, ∑ v, ∑ r₂, ∑ r₃, bobCorrection E M b z (r₂, r₃) *
      E.W a.1 r₂ u * E.W a.2 r₃ v * star (M (i, r₁) (u, v)) * E.W b r₁ j := by
  simp only [kernelTwo, Matrix.mul_apply, kroneckerMap_apply, star_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun i' _ hi' => by
    rw [Finset.sum_eq_zero]; intro r _; rw [Matrix.one_apply_ne hi']; ring) (by simp)]
  simp only [Matrix.one_apply_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun r₂ _ =>
      Finset.sum_congr rfl fun r₃ _ => ?_
  ring

omit [Fintype Q] [DecidableEq Q] [Nonempty Q] in
theorem sum_swap_pairs {α β γ δ R : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid R] (f : α → β → γ → δ → R) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
  calc _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Nonempty Q] in
/-- **Three-ebit amplitude.** Alice's Bell outcomes `a` and Bob's outcomes `(b, z)` have
amplitude `w = d⁻³ · conj(K_{a b})_{z ·}` with the kernel `C_b (W_a ⊗ W_{a'}) M† (I ⊗ W_b)`. -/
theorem localAmplitude_threeEbit (E : UnitaryErrorBasis Q S) (M : Matrix (Q × Q) (Q × Q) ℂ)
    (a : S × S) (b : S) (z : Q × Q) :
    localAmplitude (maxEntangled (Q × (Q × Q))) (aliceVecTwo E M a) (bobVecTwo E M (b, z)) =
      ((invSqrtCard Q : ℂ) ^ 6) • fun p => star (kernelTwo E M a b z p) := by
  funext p
  obtain ⟨i, j⟩ := p
  rw [localAmplitude_maxEntangled]
  simp only [Fintype.sum_prod_type, aliceVecTwo_apply, kernelTwo_apply, bobVecTwo, regroup_apply,
    Function.comp_apply, bellVector, invSqrtCard_prod, Pi.smul_apply, smul_eq_mul, star_sum,
    star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [sum_swap_pairs]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r₃ _ => ?_
  ring

/-- **Three-ebit localization** (Fig. 1b, `eq:3ebit`): for `M ∈ V₂` there is a referee
`f((a, a'), (b, z))` such that the three-ebit blind-teleportation protocol localizes the
basis `M` with the maximally entangled state of rank `|Q|³` (three ebits for qubits). -/
theorem vaidmanTwo_localizes (E : UnitaryErrorBasis Q S) {M : Matrix (Q × Q) (Q × Q) ℂ}
    (hM : M ∈ vaidman E 2) :
    ∃ f : S × S → S × (Q × Q) → Q × Q, LocalizesPOVM (rankOneScheme (aliceVecTwo E M)
      (sum_pureState_aliceVecTwo E hM.1) (bobVecTwo E M) (sum_pureState_bobVecTwo E hM.1) f)
      (maxEntangled (Q × (Q × Q))) (pvmProj M) := by
  have hMM : M * Mᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact (mem_unitaryGroup_iff).mp hM.1
  have hmono : ∀ a b, IsRowMonomial (kernelTwo E M a b * M) := by
    intro a b
    have h := ((hM.2 b).2 a.1 a.2).2
    have heq : kernelTwo E M a b * M = star (star M * ((1 : Matrix Q Q ℂ) ⊗ₖ E.W b) * M) *
        (E.W a.1 ⊗ₖ E.W a.2) * (star M * ((1 : Matrix Q Q ℂ) ⊗ₖ E.W b) * M) := by
      simp only [kernelTwo, bobCorrection, Matrix.mul_assoc]
    rw [heq]
    exact h
  have hrows : ∀ (a : S × S) (bz : S × (Q × Q)), ∃ z' : Q × Q, ∃ c : ℂ,
      (fun p => star (kernelTwo E M a bz.1 bz.2 p)) = c • fun p => M p z' := fun a bz =>
    exists_star_row_eq hMM (hmono a bz.1) bz.2
  choose f c hc using hrows
  refine ⟨f, rankOneScheme_localizes _ _ _ _ f isUnitVector_maxEntangled'
    (orthonormal_columns hM.1) fun a bz => ⟨(invSqrtCard Q : ℂ) ^ 6 * c a bz, ?_⟩⟩
  obtain ⟨b, z⟩ := bz
  rw [localAmplitude_threeEbit, show (fun p => star (kernelTwo E M a b z p)) = _ from hc a (b, z),
    smul_smul]
  rfl

/-- The basis `M ∈ V₂` is localizable with the maximally entangled state of rank `|Q|³`
(three ebits for qubits). -/
theorem vaidmanTwo_isLocalizableWithMaxEnt (E : UnitaryErrorBasis Q S)
    {M : Matrix (Q × Q) (Q × Q) ℂ} (hM : M ∈ vaidman E 2) :
    IsLocalizableWithMaxEnt (pvmProj M) (Fintype.card Q ^ 3) := by
  obtain ⟨f, hf⟩ := vaidmanTwo_localizes E hM
  refine ⟨Q × (Q × Q), inferInstance, inferInstance, inferInstance, ?_, S × S, S × (Q × Q),
    _, _, _, hf⟩
  simp only [Fintype.card_prod]
  ring

end ThreeEbits

end NLQC.Core
