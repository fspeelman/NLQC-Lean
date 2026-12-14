module

public import NLQC.Core.Protocols.PhysicalQubits
public import NLQC.Core.Protocols.ProtocolSwap
public import NLQC.Core.Protocols.DiagonalProtocol

@[expose] public section

/-!
# Idle registers
-/

namespace NLQC.Core

open Matrix NLQC ClassicalCommunication
open scoped Kronecker

section Amplify

variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

omit [Fintype κ] [DecidableEq κ] in
/-- Amplification is additive in the map, for finite sums. -/
theorem amplify_finset_sum {γ : Type*} (s : Finset γ)
    (Φ : γ → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : Matrix (ι × α) (ι × α) ℂ) :
    amplify (∑ i ∈ s, Φ i) α X = ∑ i ∈ s, amplify (Φ i) α X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, amplify_add, ih]

omit [Fintype κ] [DecidableEq κ] in
/-- `amplify` is additive in the map (rectangular form of `amplify_sub`). -/
theorem amplify_sub' (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : Matrix (ι × α) (ι × α) ℂ) :
    amplify (Φ - Ψ) α X = amplify Φ α X - amplify Ψ α X := by
  rw [sub_eq_add_neg, amplify_add, ← neg_one_smul ℂ Ψ, amplify_smul, neg_one_smul,
    ← sub_eq_add_neg]

omit [Fintype κ] [DecidableEq κ] in
/-- **Amplifying twice is amplifying once**: `(Φ ⊗ id_α) ⊗ id_β = Φ ⊗ id_{α × β}`,
up to the associativity relabelling. -/
theorem amplify_amplify (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (X : Matrix ((ι × α) × β) ((ι × α) × β) ℂ) :
    amplify (amplify Φ α) β X =
      (amplify Φ (α × β) (X.submatrix (Equiv.prodAssoc ι α β).symm
        (Equiv.prodAssoc ι α β).symm)).submatrix (Equiv.prodAssoc κ α β)
        (Equiv.prodAssoc κ α β) := by
  ext p q
  rw [amplify_apply_block, submatrix_apply, amplify_apply_block]
  exact amplify_apply_block Φ (Matrix.of fun i j => X (i, p.2) (j, q.2)) p.1 q.1

/-- **Idle registers do not increase the diamond norm**: `‖Φ ⊗ id_α‖_⋄ ≤ ‖Φ‖_⋄`
for every linear map (the diamond norm already ranges over all finite
ancillas). -/
theorem diamondNorm_amplify_le (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    diamondNorm (amplify Φ α) ≤ diamondNorm Φ := by
  apply diamondNorm_le
  intro a X hX
  rw [amplify_amplify, traceNorm_submatrix_equiv]
  apply traceNorm_amplify_le_diamondNorm
  rwa [traceNorm_submatrix_equiv]

/-- **Idle registers do not increase the diamond error**:
`diamondError (Φ ⊗ id_α) (Ψ ⊗ id_α) ≤ diamondError Φ Ψ`. -/
theorem diamondError_amplify_le (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    diamondError (amplify Φ α) (amplify Ψ α) ≤ diamondError Φ Ψ := by
  have h : amplify Φ α - amplify Ψ α = amplify (Φ - Ψ) α := by
    ext1 X
    rw [LinearMap.sub_apply, amplify_sub']
  unfold diamondError
  rw [h]
  exact div_le_div_of_nonneg_right (diamondNorm_amplify_le _) (by norm_num)

end Amplify

section IdleKron

/-- `((a, t), b) ↦ ((a, b), t)`: the idle register `t` moved out of the first
factor. -/
def idleEquiv (a b α : Type*) : (a × α) × b ≃ (a × b) × α where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl

@[simp] theorem idleEquiv_apply {a b α : Type*} (p : (a × α) × b) :
    idleEquiv a b α p = ((p.1.1, p.2), p.1.2) := rfl

/-- `(((a, t), b), e) ↦ (((a, b), e), t)`. -/
def idleEquiv₂ (a b e α : Type*) : ((a × α) × b) × e ≃ ((a × b) × e) × α where
  toFun p := (((p.1.1.1, p.1.2), p.2), p.1.1.2)
  invFun p := (((p.1.1.1, p.2), p.1.1.2), p.1.2)
  left_inv := by rintro ⟨⟨⟨_, _⟩, _⟩, _⟩; rfl
  right_inv := by rintro ⟨⟨⟨_, _⟩, _⟩, _⟩; rfl

@[simp] theorem idleEquiv₂_apply {a b e α : Type*} (p : ((a × α) × b) × e) :
    idleEquiv₂ a b e α p = (((p.1.1.1, p.1.2), p.2), p.1.1.2) := rfl

/-- `(a, (b, t)) ↦ ((a, b), t)`: Bob's idle register. -/
def idleEquivB (a b β : Type*) : a × (b × β) ≃ (a × b) × β := (Equiv.prodAssoc a b β).symm

variable {a b c d e f : Type*}

/-- `M ⊗ I_α`, with the idle register `α` grouped into the first tensor factor of
rows and columns. -/
def idleKron (M : Matrix (a × b) (c × d) ℂ) (α : Type*) [DecidableEq α] :
    Matrix ((a × α) × b) ((c × α) × d) ℂ :=
  (M ⊗ₖ (1 : Matrix α α ℂ)).submatrix (idleEquiv a b α) (idleEquiv c d α)

/-- `M ⊗ I_β`, with the idle register `β` grouped into the second tensor factor
of rows and columns. -/
def idleKronB (M : Matrix (a × b) (c × d) ℂ) (β : Type*) [DecidableEq β] :
    Matrix (a × (b × β)) (c × (d × β)) ℂ :=
  (M ⊗ₖ (1 : Matrix β β ℂ)).submatrix (idleEquivB a b β) (idleEquivB c d β)

variable {α : Type*} [DecidableEq α]

theorem idleKron_apply (M : Matrix (a × b) (c × d) ℂ) (p : (a × α) × b) (q : (c × α) × d) :
    idleKron M α p q = M (p.1.1, p.2) (q.1.1, q.2) * (1 : Matrix α α ℂ) p.1.2 q.1.2 := rfl

theorem idleKronB_apply {β : Type*} [DecidableEq β] (M : Matrix (a × b) (c × d) ℂ)
    (p : a × (b × β)) (q : c × (d × β)) :
    idleKronB M β p q = M (p.1, p.2.1) (q.1, q.2.1) * (1 : Matrix β β ℂ) p.2.2 q.2.2 := rfl

theorem conjTranspose_idleKron (M : Matrix (a × b) (c × d) ℂ) :
    (idleKron M α)ᴴ = idleKron Mᴴ α := by
  rw [idleKron, idleKron, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

theorem idleKron_mul [Fintype c] [Fintype d] [Fintype α] (M : Matrix (a × b) (c × d) ℂ)
    (N : Matrix (c × d) (e × f) ℂ) : idleKron M α * idleKron N α = idleKron (M * N) α := by
  rw [idleKron, idleKron, idleKron, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

theorem idleKron_one [DecidableEq a] [DecidableEq b] :
    idleKron (1 : Matrix (a × b) (a × b) ℂ) α = 1 := by
  rw [idleKron, one_kronecker_one, submatrix_one_equiv]

theorem idleKron_sum {γ : Type*} (s : Finset γ) (M : γ → Matrix (a × b) (c × d) ℂ) :
    idleKron (∑ i ∈ s, M i) α = ∑ i ∈ s, idleKron (M i) α := by
  ext p q
  simp only [idleKron_apply, Matrix.sum_apply, Finset.sum_mul]

theorem IsIsometry.idleKron [Fintype a] [Fintype b] [Fintype c] [Fintype d] [Fintype α]
    [DecidableEq c] [DecidableEq d] {M : Matrix (a × b) (c × d) ℂ} (hM : IsIsometry M) :
    IsIsometry (NLQC.Core.idleKron M α) :=
  (hM.kronecker isIsometry_one).submatrix_equiv _ _

/-- `M ⊗ I_α` for an Alice-local `M`, followed by a Bob-local `N`. -/
theorem idleKron_kronecker (M : Matrix (a × b) (c × d) ℂ) {e' f' : Type*}
    (N : Matrix e' f' ℂ) :
    idleKron M α ⊗ₖ N = ((M ⊗ₖ N) ⊗ₖ (1 : Matrix α α ℂ)).submatrix (idleEquiv₂ a b e' α)
      (idleEquiv₂ c d f' α) := by
  ext p q
  simp only [kroneckerMap_apply, submatrix_apply, idleEquiv₂_apply, idleKron_apply]
  ring

/-- Bob's idle register is Alice's, after the party exchange. -/
theorem idleKronB_eq {β : Type*} [DecidableEq β] (M : Matrix (a × b) (c × d) ℂ) :
    idleKronB M β = (idleKron (M.submatrix (Equiv.prodComm b a) (Equiv.prodComm d c)) β).submatrix
      (Equiv.prodComm a (b × β)) (Equiv.prodComm c (d × β)) := by
  ext p q
  rfl

end IdleKron

section Exchange

variable {ιA ιB ρA ρB κA κB μA μB : Type*} [DecidableEq ιA] [DecidableEq ιB]
  [DecidableEq κA] [DecidableEq κB] [DecidableEq μA] [DecidableEq μB]
variable (α : Type*) [DecidableEq α]

/-- The resource insertion with an idle register at Alice. -/
theorem insertResource_idle (η : ρA × ρB → ℂ) :
    insertResource (ιA × α) ιB η =
      (insertResource ιA ιB η ⊗ₖ (1 : Matrix α α ℂ)).submatrix
        (idleEquiv₂ ιA ρA (ιB × ρB) α) (idleEquiv ιA ιB α) := by
  ext ⟨⟨⟨i, t⟩, r⟩, ⟨j, s⟩⟩ ⟨⟨i', t'⟩, j'⟩
  simp only [insertResource_apply_ite, submatrix_apply, kroneckerMap_apply, idleEquiv₂_apply,
    idleEquiv_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hi : i = i' <;> by_cases ht : t = t' <;> by_cases hj : j = j' <;> simp [hi, ht, hj]

/-- The message exchange with an idle register at Alice. -/
theorem exchangeMatrix_idle :
    exchangeMatrix (κA × α) μA κB μB =
      (exchangeMatrix κA μA κB μB ⊗ₖ (1 : Matrix α α ℂ)).submatrix
        (idleEquiv₂ κA μB (κB × μA) α) (idleEquiv₂ κA μA (κB × μB) α) := by
  ext ⟨⟨⟨k, t⟩, m⟩, ⟨l, n⟩⟩ ⟨⟨⟨k', t'⟩, m'⟩, ⟨l', n'⟩⟩
  simp only [exchangeMatrix_apply, exchangeEquiv_apply, submatrix_apply, kroneckerMap_apply,
    idleEquiv₂_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hk : k = k' <;> by_cases ht : t = t' <;> by_cases hm : n = m' <;>
    by_cases hl : l = l' <;> by_cases hn : m = n' <;> simp [hk, ht, hm, hl, hn]

end Exchange


section IdleMap

variable {a b c d : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
variable (α : Type*) [Fintype α] [DecidableEq α]

/-- `Φ ⊗ id_α`, with `α` grouped into the first factor of input and output. -/
noncomputable def idleMap (Φ : Matrix (c × d) (c × d) ℂ →ₗ[ℂ] Matrix (a × b) (a × b) ℂ) :
    Matrix ((c × α) × d) ((c × α) × d) ℂ →ₗ[ℂ] Matrix ((a × α) × b) ((a × α) × b) ℂ :=
  relabelMap (idleEquiv a b α) (idleEquiv c d α) (amplify Φ α)

/-- **Idle registers do not increase the diamond error.** -/
theorem diamondError_idleMap_le (Φ Ψ : Matrix (c × d) (c × d) ℂ →ₗ[ℂ] Matrix (a × b) (a × b) ℂ) :
    diamondError (idleMap α Φ) (idleMap α Ψ) ≤ diamondError Φ Ψ :=
  (diamondError_relabelMap_le _ _ _ _).trans (diamondError_amplify_le Φ Ψ)

/-- The target channel of `U ⊗ I_α` is `Ad_U ⊗ id_α`. -/
theorem adConj_idleKron (U : Matrix (a × b) (c × d) ℂ) :
    adConj (idleKron U α) = idleMap α (adConj U) := by
  ext1 X
  rw [idleMap, relabelMap_apply, amplify_adConj, adConj_apply, idleKron]
  set c' := idleEquiv c d α
  conv_lhs => rw [show X = (X.submatrix c'.symm c'.symm).submatrix c' c' by simp]
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

end IdleMap

end NLQC.Core

namespace NLQC.ClassicalCommunication.FiniteClassicalProtocol

open Matrix NLQC.Core
open scoped Kronecker

variable {ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA' ιB' εA εB : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB]
variable [Fintype κA] [Fintype κB] [Fintype μA] [Fintype μB]
variable [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB]
variable [Fintype ιA'] [Fintype ιB'] [Fintype εA] [Fintype εB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]
variable [DecidableEq κA] [DecidableEq κB] [DecidableEq μA] [DecidableEq μB]
variable [DecidableEq ιA'] [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB]
variable (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA' ιB' εA εB)
variable (α : Type*) [Fintype α] [DecidableEq α]

/-- **Alice holds an idle register `α`.** Her instrument operators and final
isometries are extended by `⊗ I_α`; the resource, Bob's operations, the outcomes
and the messages are unchanged. -/
def idleA :
    FiniteClassicalProtocol (ιA × α) ιB ρA ρB (κA × α) κB μA μB σA σB ηA ηB (ιA' × α) ιB'
      εA εB where
  resource := P.resource
  resource_unit := P.resource_unit
  instrumentA :=
    { operator := fun x e => idleKron (P.instrumentA.operator x e) α
      normalized := by
        calc ∑ x, ∑ e, (idleKron (P.instrumentA.operator x e) α)ᴴ *
              idleKron (P.instrumentA.operator x e) α
            = ∑ x, ∑ e, idleKron ((P.instrumentA.operator x e)ᴴ *
                P.instrumentA.operator x e) α := by
              simp only [conjTranspose_idleKron, idleKron_mul]
          _ = idleKron (∑ x, ∑ e, (P.instrumentA.operator x e)ᴴ *
                P.instrumentA.operator x e) α := by
              simp only [idleKron_sum]
          _ = 1 := by rw [P.instrumentA.normalized, idleKron_one] }
  instrumentB := P.instrumentB
  decA x y := idleKron (P.decA x y) α
  decB := P.decB
  decA_isometry x y := IsIsometry.idleKron (P.decA_isometry x y)
  decB_isometry := P.decB_isometry

omit [DecidableEq ιA'] [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB] in
@[simp] theorem resource_idleA : (P.idleA α).resource = P.resource := rfl

omit [DecidableEq ιA'] [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB] in
theorem hasQuantumFootprint_idleA (K : ℕ) :
    (P.idleA α).HasQuantumFootprint K ↔ P.HasQuantumFootprint K := Iff.rfl

omit [DecidableEq ιA'] [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB] in
/-- **Branches with an idle register**: every branch of `P.idleA α` is the
corresponding branch of `P`, tensored with `I_α`. -/
theorem branchAmplitude_idleA (x : σA) (y : σB) (e : ηA) (f : ηB) :
    (P.idleA α).branchAmplitude x y e f =
      (P.branchAmplitude x y e f ⊗ₖ (1 : Matrix α α ℂ)).submatrix
        (idleEquiv₂ ιA' εA (ιB' × εB) α) (idleEquiv ιA ιB α) := by
  simp only [branchAmplitude, globalIsometry_eq, idleA]
  rw [idleKron_kronecker, idleKron_kronecker, exchangeMatrix_idle, insertResource_idle,
    submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul,
    submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul,
    submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq ιA'] [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB] in
/-- In the system-then-environment grouping, the branch of `P.idleA α` is the
explicit tensor dilation (`amplifyStinespring`) of the branch of `P`. -/
theorem regrouped_branchAmplitude_idleA (x : σA) (y : σB) (e : ηA) (f : ηB) :
    ((P.idleA α).branchAmplitude x y e f).submatrix (outputRegroup (ιA' × α) ιB' εA εB) id =
      (amplifyStinespring ((P.branchAmplitude x y e f).submatrix
        (outputRegroup ιA' ιB' εA εB) id) α).submatrix
        (Prod.map (idleEquiv ιA' ιB' α) (Equiv.refl (εA × εB))) (idleEquiv ιA ιB α) := by
  rw [branchAmplitude_idleA]
  ext p q
  rfl

omit [DecidableEq εA] [DecidableEq εB] in
/-- **The channel with an idle register** is the original channel `⊗ id_α`. -/
theorem operationalChannel_idleA :
    (P.idleA α).operationalChannel = idleMap α P.operationalChannel := by
  ext1 X
  rw [idleMap, relabelMap_apply]
  simp only [operationalChannel, LinearMap.sum_apply, amplify_finset_sum,
    regrouped_branchAmplitude_idleA, channelOf_submatrix, ← amplify_channelOf]
  ext i j
  simp only [submatrix_apply, Matrix.sum_apply]

omit [DecidableEq εA] [DecidableEq εB] in
/-- **Idle registers keep the error**: if `P` implements `U` up to normalized
diamond error `δ`, then `P.idleA α` implements `U ⊗ I_α` up to `δ`. -/
theorem diamondError_idleA_le (U : Matrix (ιA' × ιB') (ιA × ιB) ℂ) :
    diamondError (P.idleA α).operationalChannel (adConj (idleKron U α)) ≤
      diamondError P.operationalChannel (adConj U) := by
  rw [operationalChannel_idleA, adConj_idleKron]
  exact diamondError_idleMap_le α _ _

/-- **Bob holds an idle register `β`**: the construction `idleA` with the parties
exchanged. -/
def idleB (β : Type*) [Fintype β] [DecidableEq β] :
    FiniteClassicalProtocol ιA (ιB × β) ρA ρB κA (κB × β) μA μB σA σB ηA ηB ιA' (ιB' × β)
      εA εB :=
  (P.swap.idleA β).swap

omit [DecidableEq ιA'] [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB] in
@[simp] theorem resource_idleB (β : Type*) [Fintype β] [DecidableEq β] :
    (P.idleB β).resource = P.resource := rfl

omit [DecidableEq ιA'] [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB] in
theorem hasQuantumFootprint_idleB (β : Type*) [Fintype β] [DecidableEq β] (K : ℕ) :
    (P.idleB β).HasQuantumFootprint K ↔ P.HasQuantumFootprint K := Iff.rfl

omit [DecidableEq εA] [DecidableEq εB] in
/-- **Idle registers keep the error**, Bob's side: `P.idleB β` implements
`U ⊗ I_β` at least as well as `P` implements `U`. -/
theorem diamondError_idleB_le (β : Type*) [Fintype β] [DecidableEq β]
    (U : Matrix (ιA' × ιB') (ιA × ιB) ℂ) :
    diamondError (P.idleB β).operationalChannel (adConj (idleKronB U β)) ≤
      diamondError P.operationalChannel (adConj U) := by
  rw [idleKronB_eq]
  exact ((P.swap.idleA β).diamondError_swap_le _).trans
    ((P.swap.diamondError_idleA_le β _).trans (P.diamondError_swap_le U))

end NLQC.ClassicalCommunication.FiniteClassicalProtocol

namespace NLQC.Core

open Matrix NLQC ClassicalCommunication
open scoped Kronecker

section Predicates

section General

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
variable {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ}
variable (α : Type*) [Fintype α] [DecidableEq α]

/-- **Idle register at Alice, exact.** If `U` has an exact LOSCC protocol of
Schmidt rank `R`, so does `U ⊗ I_α` on `(A ⊗ α) ⊗ B`. -/
theorem HasExactLOSCC.idleA (h : HasExactLOSCC U R) : HasExactLOSCC (idleKron U α) R := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK⟩ := h
  refine ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P.idleA α, ?_, hK⟩
  rw [P.operationalChannel_idleA, hP, adConj_idleKron]

/-- **Idle register at Bob, exact.** If `U` has an exact LOSCC protocol of
Schmidt rank `R`, so does `U ⊗ I_α` on `A ⊗ (B ⊗ α)`. -/
theorem HasExactLOSCC.idleB (h : HasExactLOSCC U R) : HasExactLOSCC (idleKronB U α) R := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK⟩ := h
  refine ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P.idleB α, ?_, hK⟩
  have h0 := P.diamondError_idleB_le α U
  rw [hP, (diamondError_eq_zero_iff _ _).2 rfl] at h0
  exact (diamondError_eq_zero_iff _ _).1 (le_antisymm h0 (diamondError_nonneg _ _))

variable {ε : ℝ}

/-- **Idle register at Alice.** If `U` has an LOSCC protocol with normalized
error `ε` and Schmidt rank `R`, so does `U ⊗ I_α` on `(A ⊗ α) ⊗ B`. -/
theorem HasApproxLOSCC.idleA (h : HasApproxLOSCC U R ε) :
    HasApproxLOSCC (idleKron U α) R ε := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P.idleA α,
    (P.diamondError_idleA_le α U).trans hP, hK⟩

/-- **Idle register at Bob.** If `U` has an LOSCC protocol with normalized
error `ε` and Schmidt rank `R`, so does `U ⊗ I_α` on `A ⊗ (B ⊗ α)`. -/
theorem HasApproxLOSCC.idleB (h : HasApproxLOSCC U R ε) :
    HasApproxLOSCC (idleKronB U α) R ε := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P.idleB α,
    (P.diamondError_idleB_le α U).trans hP, hK⟩

end General

section Typed

variable {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
variable {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R q qA qB : ℕ} {ε E : ℝ}
variable (α : Type) [Fintype α] [DecidableEq α]

/-- **Idle register at Alice, local registers.** `HasApproxLOSCCEnv` (protocols
with discarded local registers) is preserved, with the same error and rank. -/
theorem HasApproxLOSCCEnv.idleA (h : HasApproxLOSCCEnv U R ε) :
    HasApproxLOSCCEnv (idleKron U α) R ε := by
  obtain ⟨ρA, ρB, κA, κB, σA, σB, εA, εB, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
    i13, i14, P, hP, hK⟩ := h
  exact ⟨ρA, ρB, κA × α, κB, σA, σB, εA, εB, i1, i2, inferInstance, i4, i5, i6, i7, i8, i9,
    i10, inferInstance, i12, i13, i14, P.idleA α, (P.diamondError_idleA_le α U).trans hP, hK⟩

/-- **Idle register at Bob, local registers.** -/
theorem HasApproxLOSCCEnv.idleB (h : HasApproxLOSCCEnv U R ε) :
    HasApproxLOSCCEnv (idleKronB U α) R ε := by
  obtain ⟨ρA, ρB, κA, κB, σA, σB, εA, εB, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
    i13, i14, P, hP, hK⟩ := h
  exact ⟨ρA, ρB, κA, κB × α, σA, σB, εA, εB, i1, i2, i3, inferInstance, i5, i6, i7, i8, i9,
    i10, i11, inferInstance, i13, i14, P.idleB α, (P.diamondError_idleB_le α U).trans hP, hK⟩

/-- **Idle register at Alice, with entropy.** Same error, rank and resource
entropy. -/
theorem HasApproxLOSCCS.idleA (h : HasApproxLOSCCS U R ε E) :
    HasApproxLOSCCS (idleKron U α) R ε E := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK, hE⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P.idleA α,
    (P.diamondError_idleA_le α U).trans hP, hK, hE⟩

/-- **Idle register at Bob, with entropy.** -/
theorem HasApproxLOSCCS.idleB (h : HasApproxLOSCCS U R ε E) :
    HasApproxLOSCCS (idleKronB U α) R ε E := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK, hE⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P.idleB α,
    (P.diamondError_idleB_le α U).trans hP, hK, hE⟩

/-- **Idle register at Alice, joint dimension budget.** -/
theorem HasApproxLOSCCQ.idleA (h : HasApproxLOSCCQ U q ε E) :
    HasApproxLOSCCQ (idleKron U α) q ε E := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hq, hE⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P.idleA α,
    (P.diamondError_idleA_le α U).trans hP, hq, hE⟩

/-- **Idle register at Bob, joint dimension budget.** -/
theorem HasApproxLOSCCQ.idleB (h : HasApproxLOSCCQ U q ε E) :
    HasApproxLOSCCQ (idleKronB U α) q ε E := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hq, hE⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P.idleB α,
    (P.diamondError_idleB_le α U).trans hP, hq, hE⟩

/-- **Idle register at Alice, physical qubits per laboratory.** -/
theorem HasApproxLOSCCPhys.idleA (h : HasApproxLOSCCPhys U qA qB ε E) :
    HasApproxLOSCCPhys (idleKron U α) qA qB ε E := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hA, hB, hE⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P.idleA α,
    (P.diamondError_idleA_le α U).trans hP, hA, hB, hE⟩

/-- **Idle register at Bob, physical qubits per laboratory.** -/
theorem HasApproxLOSCCPhys.idleB (h : HasApproxLOSCCPhys U qA qB ε E) :
    HasApproxLOSCCPhys (idleKronB U α) qA qB ε E := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hA, hB, hE⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P.idleB α,
    (P.diamondError_idleB_le α U).trans hP, hA, hB, hE⟩

/-- **Idle register at Alice, physical qubits.** -/
theorem HasApproxLOSCCPhysQ.idleA (h : HasApproxLOSCCPhysQ U q ε E) :
    HasApproxLOSCCPhysQ (idleKron U α) q ε E := by
  obtain ⟨qA, qB, hle, h⟩ := h
  exact ⟨qA, qB, hle, h.idleA α⟩

/-- **Idle register at Bob, physical qubits.** -/
theorem HasApproxLOSCCPhysQ.idleB (h : HasApproxLOSCCPhysQ U q ε E) :
    HasApproxLOSCCPhysQ (idleKronB U α) q ε E := by
  obtain ⟨qA, qB, hle, h⟩ := h
  exact ⟨qA, qB, hle, h.idleB α⟩

end Typed

end Predicates

section Corollaries

variable (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] [Fintype β] in
/-- `U ⊗ I_α ⊗ I_β` on `(A ⊗ α) ⊗ (B ⊗ β)`: entrywise
`U_{(a,b),(a',b')} δ_{t t'} δ_{s s'}`. -/
theorem idleKronB_idleKron_apply {a b c d : Type*} (U : Matrix (a × b) (c × d) ℂ)
    (p : (a × α) × (b × β)) (q : (c × α) × (d × β)) :
    idleKronB (idleKron U α) β p q =
      U (p.1.1, p.2.1) (q.1.1, q.2.1) * (1 : Matrix α α ℂ) p.1.2 q.1.2 *
        (1 : Matrix β β ℂ) p.2.2 q.2.2 := rfl

/-- **Controlled-`Z` inside larger registers**, exactly with Schmidt rank `2`. -/
theorem hasExactLOSCC_controlledZ_idle :
    HasExactLOSCC (idleKronB (idleKron controlledZ α) β) 2 :=
  (hasExactLOSCC_controlledZ.idleA α).idleB β

end Corollaries

end NLQC.Core
