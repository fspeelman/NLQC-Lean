module

public import NLQC.Core.Protocols.FiniteTable

@[expose] public section

/-!
# Controlled dilation and error transfer
-/

namespace NLQC.Core

open Matrix Complex NLQC ClassicalCommunication
open scoped Kronecker

section Rank

theorem exists_eq_mul_of_rank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) :
    ∃ (L : Matrix m (Fin M.rank) ℂ) (R : Matrix (Fin M.rank) n ℂ), M = L * R := by
  set V := LinearMap.range M.mulVecLin
  have hV : Module.finrank ℂ V = M.rank := rfl
  let b : Module.Basis (Fin M.rank) ℂ V := (Module.finBasis ℂ V).reindex (finCongr hV)
  have hcol : ∀ j, M.col j ∈ V := fun j => by
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  refine ⟨Matrix.of fun i k => (b k : m → ℂ) i, Matrix.of fun k j => b.repr ⟨M.col j, hcol j⟩ k, ?_⟩
  ext i j
  have h := b.sum_repr ⟨M.col j, hcol j⟩
  have h' := congrArg (fun v : V => (v : m → ℂ) i) h
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h'
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Matrix.col_apply] at h'
  rw [← h']
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem rank_kronecker_le {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] [DecidableEq q] (M : Matrix m n ℂ) (N : Matrix p q ℂ) :
    (M ⊗ₖ N).rank ≤ M.rank * N.rank := by
  obtain ⟨L, R, hM⟩ := exists_eq_mul_of_rank M
  obtain ⟨L', R', hN⟩ := exists_eq_mul_of_rank N
  calc (M ⊗ₖ N).rank = ((L ⊗ₖ L') * (R ⊗ₖ R')).rank := by
        conv_lhs => rw [hM, hN]
        rw [mul_kronecker_mul]
    _ ≤ (L ⊗ₖ L').rank := rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin M.rank × Fin N.rank) := rank_le_card_width _
    _ = M.rank * N.rank := by simp


/-- Schmidt ranks multiply at most under tensor products of resources. -/
theorem schmidtRank_prodResource_le {ρA₁ ρB₁ ρA₂ ρB₂ : Type} [Fintype ρA₁] [Fintype ρB₁]
    [Fintype ρA₂] [Fintype ρB₂] [DecidableEq ρB₁] [DecidableEq ρB₂]
    (η₁ : ρA₁ × ρB₁ → ℂ) (η₂ : ρA₂ × ρB₂ → ℂ) :
    schmidtRank (prodResource η₁ η₂) ≤ schmidtRank η₁ * schmidtRank η₂ := by
  have : resourceMatrix (prodResource η₁ η₂) = resourceMatrix η₁ ⊗ₖ resourceMatrix η₂ := by
    ext ⟨r₁, r₂⟩ ⟨s₁, s₂⟩
    simp [prodResource]
  rw [schmidtRank, this]
  exact rank_kronecker_le _ _

end Rank

section Ancilla

variable {A B a b ρA ρB σA σB : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype ρA] [DecidableEq ρA] [Fintype ρB] [DecidableEq ρB] [Fintype σA] [Fintype σB]

/-- `|ψ⟩ ↦ |ψ⟩ ⊗ |φ⟩_{ab}` with the tensor factors grouped `Aa : bB`. -/
def attachAncilla (φ : a × b → ℂ) : Matrix ((A × a) × (b × B)) (A × B) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1 ∧ p.2.2 = q.2 then φ (p.1.2, p.2.1) else 0

theorem isIsometry_submatrix_rows {m n m' : Type*} [Fintype m] [Fintype n] [Fintype m']
    [DecidableEq n] {V : Matrix m n ℂ} (hV : IsIsometry V) (r : m' ≃ m) :
    IsIsometry (V.submatrix r id) := by
  simpa using hV.submatrix_equiv r (Equiv.refl n)

theorem sum_conjTranspose_submatrix_cols {σ ε κ ι ι' : Type*} [Fintype σ] [Fintype ε]
    [Fintype κ] [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (K : σ → ε → Matrix κ ι ℂ) (h : ∑ x, ∑ e, (K x e)ᴴ * K x e = 1) (c : ι' ≃ ι) :
    ∑ x, ∑ e, ((K x e).submatrix id c)ᴴ * (K x e).submatrix id c = 1 := by
  have hterm : ∀ x e, ((K x e).submatrix id c)ᴴ * (K x e).submatrix id c =
      ((K x e)ᴴ * K x e).submatrix c c := fun x e => by
    ext i j
    simp [Matrix.mul_apply]
  simp only [hterm, ← submatrix_sum, h, submatrix_one_equiv]

/-- . -/
def bobAncillaEquiv (B b ρB : Type) : B × (b × ρB) ≃ (b × B) × ρB :=
  (Equiv.prodAssoc B b ρB).symm.trans ((Equiv.prodComm B b).prodCongr (Equiv.refl ρB))

@[simp] theorem bobAncillaEquiv_apply (B b ρB : Type) (q : B × (b × ρB)) :
    bobAncillaEquiv B b ρB q = ((q.2.1, q.1), q.2.2) := rfl

/-- Absorb a shared ancilla state into the resource, and keep the ancillas as
the environment of the final channel. -/
def absorbAncilla (φ : a × b → ℂ) (hφ : IsUnitVector φ)
    (P : FiniteClassicalProtocol (A × a) (b × B) ρA ρB (A × a) (b × B) Unit Unit σA σB Unit Unit
      (A × a) (b × B) Unit Unit) :
    FiniteClassicalProtocol A B (a × ρA) (b × ρB) (A × a) (b × B) Unit Unit σA σB Unit Unit
      A B a b where
  resource := prodResource φ P.resource
  resource_unit := isUnitVector_prodResource hφ P.resource_unit
  instrumentA :=
    { operator := fun x e => (P.instrumentA.operator x e).submatrix id
        (Equiv.prodAssoc A a ρA).symm
      normalized := sum_conjTranspose_submatrix_cols _ P.instrumentA.normalized _ }
  instrumentB :=
    { operator := fun y f => (P.instrumentB.operator y f).submatrix id (bobAncillaEquiv B b ρB)
      normalized := sum_conjTranspose_submatrix_cols _ P.instrumentB.normalized _ }
  decA x y := (P.decA x y).submatrix (Equiv.prodPUnit (A × a)).symm id
  decB x y := (P.decB x y).submatrix
    ((Equiv.prodComm B b).trans (Equiv.prodPUnit (b × B)).symm) id
  decA_isometry x y := isIsometry_submatrix_rows (P.decA_isometry x y) _
  decB_isometry x y := isIsometry_submatrix_rows (P.decB_isometry x y) _

omit [DecidableEq ρA] [DecidableEq ρB] in
theorem kronecker_mul_insertResource_attach {κA κB : Type} [Fintype κA] [Fintype κB]
    (φ : a × b → ℂ) (η : ρA × ρB → ℂ) (VA : Matrix κA ((A × a) × ρA) ℂ)
    (VB : Matrix κB ((b × B) × ρB) ℂ) :
    (VA.submatrix id (Equiv.prodAssoc A a ρA).symm ⊗ₖ
        VB.submatrix id (bobAncillaEquiv B b ρB)) *
      insertResource A B (prodResource φ η) =
    (VA ⊗ₖ VB) * insertResource (A × a) (b × B) η * attachAncilla φ := by
  ext ⟨k, l⟩ ⟨α, β⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, insertResource_apply,
    submatrix_apply, id, attachAncilla, Matrix.of_apply, prodResource, Equiv.prodAssoc_symm_apply,
    bobAncillaEquiv_apply]
  simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, ite_and, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Prod.mk.injEq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun r' _ => by ring

theorem submatrix_id_mul {l m n o : Type*} [Fintype m] (M : Matrix l m ℂ) (N : Matrix m n ℂ)
    (r : o → l) : M.submatrix r id * N = (M * N).submatrix r id := by
  ext i j
  simp [Matrix.mul_apply]

theorem branchAmplitude_absorbAncilla (φ : a × b → ℂ) (hφ : IsUnitVector φ)
    (P : FiniteClassicalProtocol (A × a) (b × B) ρA ρB (A × a) (b × B) Unit Unit σA σB Unit Unit
      (A × a) (b × B) Unit Unit) (x : σA) (y : σB) :
    ((absorbAncilla φ hφ P).branchAmplitude x y () ()).submatrix (outputRegroup A B a b) id =
      ((((P.branchAmplitude x y () ()).submatrix (outputRegroup (A × a) (b × B) Unit Unit)
        id).submatrix (fun k => (k, default)) id) * attachAncilla φ).submatrix
          (fun p : (A × B) × (a × b) => ((p.1.1, p.2.1), (p.2.2, p.1.2))) id := by
  have hD : (P.decA x y).submatrix (Equiv.prodPUnit (A × a)).symm id ⊗ₖ
      (P.decB x y).submatrix ((Equiv.prodComm B b).trans (Equiv.prodPUnit (b × B)).symm) id =
      (P.decA x y ⊗ₖ P.decB x y).submatrix
        (fun p : (A × a) × (B × b) => ((p.1, ()), ((p.2.2, p.2.1), ()))) id := by
    ext; rfl
  simp only [FiniteClassicalProtocol.branchAmplitude, globalIsometry_eq, absorbAncilla]
  rw [hD, kronecker_mul_insertResource_attach, submatrix_id_mul, submatrix_submatrix,
    submatrix_submatrix]
  simp only [Function.comp_id]
  rw [submatrix_id_mul, submatrix_submatrix]
  simp only [Matrix.mul_assoc]
  rfl


/-- Regroup `(Aa)(bB)` as system `AB` and environment `ab`. -/
def ancillaRegroup (A B a b : Type) : (A × B) × (a × b) ≃ (A × a) × (b × B) where
  toFun p := ((p.1.1, p.2.1), (p.2.2, p.1.2))
  invFun q := ((q.1.1, q.2.2), (q.1.2, q.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The regrouping as an isometry with environment `ab`. -/
def ancillaTrace : Matrix ((A × B) × (a × b)) ((A × a) × (b × B)) ℂ :=
  (1 : Matrix ((A × a) × (b × B)) ((A × a) × (b × B)) ℂ).submatrix (ancillaRegroup A B a b) id

theorem ancillaTrace_mul {n : Type} [Fintype n] (M : Matrix ((A × a) × (b × B)) n ℂ) :
    (ancillaTrace (A := A) (B := B) (a := a) (b := b)) * M = M.submatrix (ancillaRegroup A B a b) id := by
  rw [ancillaTrace, submatrix_id_mul, Matrix.one_mul]

theorem isIsometry_ancillaTrace : IsIsometry (ancillaTrace (A := A) (B := B) (a := a) (b := b)) := by
  simpa [ancillaTrace] using (isIsometry_one (n := (A × a) × (b × B))).submatrix_equiv
    (ancillaRegroup A B a b) (Equiv.refl _)

theorem channelOf_mul_mul {ν ε κ ι τ : Type} [Fintype ν] [Fintype ε] [Fintype κ] [Fintype ι]
    [Fintype τ] [DecidableEq ν] [DecidableEq ε] [DecidableEq κ] [DecidableEq ι] [DecidableEq τ]
    (D : Matrix (ν × ε) κ ℂ) (K : Matrix κ ι ℂ) (J : Matrix ι τ ℂ) :
    channelOf (D * K * J) = (channelOf D).comp ((adConj K).comp (adConj J)) := by
  ext X i j
  simp [channelOf_apply, adConj_apply, conjTranspose_mul, Matrix.mul_assoc]

theorem operationalChannel_absorbAncilla (φ : a × b → ℂ) (hφ : IsUnitVector φ)
    (P : FiniteClassicalProtocol (A × a) (b × B) ρA ρB (A × a) (b × B) Unit Unit σA σB Unit Unit
      (A × a) (b × B) Unit Unit) :
    (absorbAncilla φ hφ P).operationalChannel =
      (channelOf ancillaTrace).comp (P.operationalChannel.comp (adConj (attachAncilla φ))) := by
  have hterm : ∀ x y, channelOf (((absorbAncilla φ hφ P).branchAmplitude x y () ()).submatrix
      (outputRegroup A B a b) id) = (channelOf ancillaTrace).comp
        ((channelOf ((P.branchAmplitude x y () ()).submatrix
          (outputRegroup (A × a) (b × B) Unit Unit) id)).comp (adConj (attachAncilla φ))) := by
    intro x y
    let _ : Unique (Unit × Unit) := { default := ((), ()), uniq := fun _ => rfl }
    rw [SharedMeasurement.channelOf_unique_env ((P.branchAmplitude x y () ()).submatrix _ id),
      branchAmplitude_absorbAncilla, ← channelOf_mul_mul, ancillaTrace_mul]
    rfl
  ext X : 1
  simp only [FiniteClassicalProtocol.operationalChannel, Fintype.sum_unique,
    LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  exact congrArg (fun L => L X) (hterm x y)


theorem ancillaTrace_conj (M : Matrix ((A × a) × (b × B)) ((A × a) × (b × B)) ℂ) :
    ancillaTrace * M * (ancillaTrace (A := A) (B := B) (a := a) (b := b))ᴴ =
      M.submatrix (ancillaRegroup A B a b) (ancillaRegroup A B a b) := by
  rw [ancillaTrace_mul, ancillaTrace, conjTranspose_submatrix, conjTranspose_one]
  ext p q
  simp [Matrix.mul_apply, Matrix.one_apply]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
theorem attachAncilla_mul_apply (φ : a × b → ℂ) {n : Type} (Y : Matrix (A × B) n ℂ)
    (p : (A × a) × (b × B)) (j : n) :
    (attachAncilla (A := A) (B := B) φ * Y) p j = φ (p.1.2, p.2.1) * Y (p.1.1, p.2.2) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (p.1.1, p.2.2)]
  · simp [attachAncilla]
  · intro q _ hq
    have : ¬ (p.1.1 = q.1 ∧ p.2.2 = q.2) := fun h => hq (Prod.ext h.1.symm h.2.symm)
    simp [attachAncilla, this]
  · simp

theorem channelOf_ancillaTrace_attach (φ : a × b → ℂ) (hφ : IsUnitVector φ)
    (Y : Matrix (A × B) (A × B) ℂ) :
    channelOf ancillaTrace (attachAncilla φ * Y * (attachAncilla φ)ᴴ) = Y := by
  ext ⟨α, β⟩ ⟨α', β'⟩
  have hu : ∑ q : a × b, φ q * star (φ q) = 1 := by
    rw [sum_mul_star_eq_normSq, hφ, Complex.ofReal_one]
  have hent : ∀ q : a × b, ((attachAncilla φ * Y * (attachAncilla φ)ᴴ : Matrix ((A × a) × (b × B)) ((A × a) × (b × B)) ℂ))
      ((α, q.1), (q.2, β)) ((α', q.1), (q.2, β')) = φ q * star (φ q) * Y (α, β) (α', β') := by
    intro q
    rw [Matrix.mul_assoc, attachAncilla_mul_apply, ← conjTranspose_conjTranspose (Y * _),
      conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose, attachAncilla_mul_apply,
      conjTranspose_apply]
    simp only [star_mul', star_star]
    ring
  rw [channelOf_apply, ancillaTrace_conj, ptraceB_apply]
  simp only [submatrix_apply]
  calc ∑ q : a × b, ((attachAncilla φ * Y * (attachAncilla φ)ᴴ : Matrix ((A × a) × (b × B)) ((A × a) × (b × B)) ℂ)) (ancillaRegroup A B a b ((α, β), q))
        (ancillaRegroup A B a b ((α', β'), q))
      = ∑ q : a × b, φ q * star (φ q) * Y (α, β) (α', β') := Finset.sum_congr rfl fun q _ => hent q
    _ = Y (α, β) (α', β') := by rw [← Finset.sum_mul, hu, one_mul]


omit [Fintype A] [Fintype B] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
theorem attachAncilla_eq_kronecker (φ : a × b → ℂ) :
    attachAncilla (A := A) (B := B) φ =
      ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ Matrix.of fun q (_ : Unit) => φ q).submatrix
        (ancillaRegroup A B a b).symm (Equiv.prodPUnit (A × B)).symm := by
  ext ⟨⟨α, i⟩, ⟨j, β⟩⟩ ⟨α', β'⟩
  by_cases h1 : α = α' <;> by_cases h2 : β = β' <;>
    simp [attachAncilla, ancillaRegroup, h1, h2]

theorem isIsometry_attachAncilla (φ : a × b → ℂ) (hφ : IsUnitVector φ) :
    IsIsometry (attachAncilla (A := A) (B := B) φ) := by
  have hcol : IsIsometry (Matrix.of fun q (_ : Unit) => φ q) := by
    unfold IsIsometry
    ext u v
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq]
    simp only [mul_comm (star _)]
    rw [sum_mul_star_eq_normSq, hφ, Complex.ofReal_one]
  rw [attachAncilla_eq_kronecker]
  exact (isIsometry_one.kronecker hcol).submatrix_equiv _ _

/-- **Error transfer through an attached ancilla** (`lem:dilation`). If `C` and
`U` are intertwined by `J = · ⊗ φ`, `CJ = JU`, then absorbing `φ` into the
resource and tracing out the ancillas turns any protocol for `C` into one for
`U` that is at least as accurate, with arbitrary reference systems. -/
theorem diamondError_absorbAncilla_le (φ : a × b → ℂ) (hφ : IsUnitVector φ)
    (P : FiniteClassicalProtocol (A × a) (b × B) ρA ρB (A × a) (b × B) Unit Unit σA σB Unit Unit
      (A × a) (b × B) Unit Unit) {U : Matrix (A × B) (A × B) ℂ}
    {C : Matrix ((A × a) × (b × B)) ((A × a) × (b × B)) ℂ}
    (hCJ : C * attachAncilla φ = attachAncilla φ * U) :
    diamondError (absorbAncilla φ hφ P).operationalChannel (adConj U) ≤
      diamondError P.operationalChannel (adConj C) := by
  set J : Matrix ((A × a) × (b × B)) (A × B) ℂ := attachAncilla φ with hJ
  have hU : adConj U = (channelOf ancillaTrace).comp ((adConj C).comp (adConj J)) := by
    ext1 X
    simp only [LinearMap.comp_apply, adConj_apply]
    have : C * (J * X * Jᴴ) * Cᴴ = J * (U * X * Uᴴ) * Jᴴ := by
      calc C * (J * X * Jᴴ) * Cᴴ = (C * J) * X * (C * J)ᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = (J * U) * X * (J * U)ᴴ := by rw [hCJ]
        _ = J * (U * X * Uᴴ) * Jᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [this, hJ, channelOf_ancillaTrace_attach φ hφ]
  rw [operationalChannel_absorbAncilla, hU]
  exact diamondError_stinespring_isometry_sandwich_le _ _ (isIsometry_attachAncilla φ hφ)
    isIsometry_ancillaTrace


/-- `U` has an actual finite LOSCC protocol with normalized diamond error at
most `ε` and Schmidt rank at most `R`, where both parties may keep local
registers that are discarded at the end (`HasApproxLOSCC` has none). -/
def HasApproxLOSCCEnv {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (R : ℕ) (ε : ℝ) : Prop :=
  ∃ (ρA ρB κA κB σA σB εA εB : Type) (_ : Fintype ρA) (_ : Fintype ρB) (_ : Fintype κA)
    (_ : Fintype κB) (_ : Fintype σA) (_ : Fintype σB) (_ : Fintype εA) (_ : Fintype εB)
    (_ : DecidableEq ρA) (_ : DecidableEq ρB) (_ : DecidableEq κA) (_ : DecidableEq κB)
    (_ : DecidableEq εA) (_ : DecidableEq εB)
    (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB Unit Unit ιA ιB εA εB),
    diamondError P.operationalChannel (adConj U) ≤ ε ∧ P.HasQuantumFootprint R

/-- **Controlled dilation transfer** (`lem:dilation`). If `CJ = JU` with
`J = · ⊗ φ`, every LOSCC protocol for `C` on `Aa : bB` yields one for `U` on
`A : B` with the same error and resource Schmidt rank multiplied by at most
any bound `r ≥ rank φ`. -/
theorem HasApproxLOSCC.dilation {A B a b : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {C : Matrix ((A × a) × (b × B)) ((A × a) × (b × B)) ℂ} {R : ℕ} {ε : ℝ}
    (h : HasApproxLOSCC C R ε) (φ : a × b → ℂ) (hφ : IsUnitVector φ)
    {r : ℕ} (hr : schmidtRank φ ≤ r) {U : Matrix (A × B) (A × B) ℂ}
    (hCJ : C * attachAncilla φ = attachAncilla φ * U) :
    HasApproxLOSCCEnv U (r * R) ε := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK⟩ := h
  refine ⟨a × ρA, b × ρB, A × a, b × B, σA, σB, a, b, inferInstance, inferInstance,
    inferInstance, inferInstance, i3, i4, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    absorbAncilla φ hφ P, (diamondError_absorbAncilla_le φ hφ P hCJ).trans hP, ?_⟩
  rw [FiniteClassicalProtocol.HasQuantumFootprint, hasFootprint_iff] at hK ⊢
  simp only [Fintype.card_unit, mul_one] at hK ⊢
  exact (schmidtRank_prodResource_le φ P.resource).trans (Nat.mul_le_mul hr hK)

end Ancilla

section Bell

variable {A B S : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype S] [DecidableEq S]

/-- A unitary error basis on `A`: unitaries with `Tr(W_t† W_s) = |A| δ_st` and the
dual completeness relation `∑_s W_s(i,j) W̄_s(k,l) = |A| δ_ik δ_jl`. -/
structure UnitaryErrorBasis (A S : Type) [Fintype A] [DecidableEq A] [Fintype S]
    [DecidableEq S] where
  W : S → Matrix A A ℂ
  mem : ∀ s, W s ∈ unitaryGroup A ℂ
  trace_orth : ∀ s t, ∑ i, ∑ j, star (W t i j) * W s i j =
    if s = t then (Fintype.card A : ℂ) else 0
  complete : ∀ i j k l, ∑ s, W s i j * star (W s k l) =
    if i = k ∧ j = l then (Fintype.card A : ℂ) else 0

variable (E : UnitaryErrorBasis A S)

/-- Bell vectors `|β_s⟩ = (W_s† ⊗ I)|φ_A⟩`: `β_s(α, a) = W̄_s(a, α)/√|A|`. -/
noncomputable def bellVector (s : S) : A × A → ℂ :=
  fun q => star (E.W s q.2 q.1) * (invSqrtCard A : ℂ)

/-- The Bell projector `|β_s⟩⟨β_s|`. -/
noncomputable def bellProj (s : S) : Matrix (A × A) (A × A) ℂ :=
  Matrix.of fun p q => bellVector E s p * star (bellVector E s q)

omit [DecidableEq A] in
theorem invSqrtCard_sq' [Nonempty A] : invSqrtCard A ^ 2 * (Fintype.card A : ℝ) = 1 := by
  have h : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [invSqrtCard, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

omit [DecidableEq A] in
theorem invSqrtCard_sq_complex [Nonempty A] :
    ((invSqrtCard A : ℂ)) ^ 2 * (Fintype.card A : ℂ) = 1 := by
  exact_mod_cast invSqrtCard_sq' (A := A)

theorem isUnitVector_maxEntangled' [Nonempty A] : IsUnitVector (maxEntangled A) := by
  unfold IsUnitVector
  rw [Fintype.sum_prod_type]
  simp only [maxEntangled, apply_ite Complex.normSq, Complex.normSq_ofReal, map_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← sq, mul_comm, invSqrtCard_sq']

omit [DecidableEq A] in
theorem star_invSqrtCard : star ((invSqrtCard A : ℂ)) = invSqrtCard A := Complex.conj_ofReal _

theorem sum_star_bellVector_mul [Nonempty A] (s t : S) :
    ∑ q, star (bellVector E s q) * bellVector E t q = if s = t then 1 else 0 := by
  have h : ∀ q : A × A, star (bellVector E s q) * bellVector E t q =
      ((invSqrtCard A : ℂ)) ^ 2 * (star (E.W t q.2 q.1) * E.W s q.2 q.1) := by
    intro q
    simp only [bellVector, star_mul', star_star, star_invSqrtCard]
    ring
  simp only [h, ← Finset.mul_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm, E.trace_orth s t]
  split_ifs
  · exact invSqrtCard_sq_complex
  · simp

/-- The Bell basis as a projective resolution of `A × A`. -/
noncomputable def bellResolution [Nonempty A] : ProjectiveResolution S (A × A) where
  proj := bellProj E
  isHermitian_proj s := by
    ext p q
    simp [bellProj, mul_comm]
  proj_mul_proj s t := by
    ext p q
    simp only [bellProj, Matrix.mul_apply, Matrix.of_apply]
    have h : ∀ r, bellVector E s p * star (bellVector E s r) * (bellVector E t r *
        star (bellVector E t q)) = bellVector E s p * star (bellVector E t q) *
          (star (bellVector E s r) * bellVector E t r) := fun r => by ring
    simp only [h, ← Finset.mul_sum, sum_star_bellVector_mul]
    by_cases hst : s = t
    · subst hst; simp
    · simp [hst]
  sum_proj := by
    ext ⟨α, a⟩ ⟨α', a'⟩
    simp only [Matrix.sum_apply, bellProj, Matrix.of_apply, bellVector, star_mul', star_star,
      star_invSqrtCard, Matrix.one_apply]
    have h : ∀ s, star (E.W s a α) * (invSqrtCard A : ℂ) * (E.W s a' α' * (invSqrtCard A : ℂ)) =
        ((invSqrtCard A : ℂ)) ^ 2 * (E.W s a' α' * star (E.W s a α)) := fun s => by ring
    simp only [h, ← Finset.mul_sum, E.complete, Prod.mk.injEq]
    by_cases h1 : a' = a <;> by_cases h2 : α' = α
    · subst h1 h2; simp [invSqrtCard_sq_complex]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, h2, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1]

/-- `|v⟩ ⊗ M` as a map `A × B → (A × A) × (A × B)`. -/
def colKron (v : A × A → ℂ) (M : Matrix (A × B) (A × B) ℂ) :
    Matrix ((A × A) × (A × B)) (A × B) ℂ :=
  Matrix.of fun p q => v p.1 * M p.2 q

omit [DecidableEq A] [DecidableEq B] in
theorem colKron_mul (v : A × A → ℂ) (M N : Matrix (A × B) (A × B) ℂ) :
    colKron v M * N = colKron v (M * N) := by
  ext p q
  simp [colKron, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

omit [DecidableEq A] [DecidableEq B] in
theorem kronecker_mul_colKron (K : Matrix (A × A) (A × A) ℂ) (L : Matrix (A × B) (A × B) ℂ)
    (v : A × A → ℂ) (M : Matrix (A × B) (A × B) ℂ) :
    (K ⊗ₖ L) * colKron v M = colKron (K *ᵥ v) (L * M) := by
  ext ⟨p₁, p₂⟩ q
  simp only [colKron, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    rw [kronecker_apply]; ring

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem colKron_zero (M : Matrix (A × B) (A × B) ℂ) : colKron (0 : A × A → ℂ) M = 0 := by
  ext; simp [colKron]

theorem bellProj_mulVec [Nonempty A] (s t : S) :
    bellProj E s *ᵥ bellVector E t = if s = t then bellVector E t else 0 := by
  ext p
  simp only [bellProj, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, ← Finset.mul_sum,
    sum_star_bellVector_mul]
  split_ifs with h
  · subst h; simp
  · simp

omit [Fintype B] in
/-- **Teleportation identity** (`eq:teleportidentity`):
`J = |A|⁻¹ ∑_s |β_s⟩ ⊗ (W_s ⊗ I)` for `J = · ⊗ φ_A`. -/
theorem attachAncilla_eq_sum_bell [Nonempty A] :
    attachAncilla (A := A) (B := B) (maxEntangled A) =
      ((Fintype.card A : ℂ))⁻¹ • ∑ s, colKron (bellVector E s) (E.W s ⊗ₖ (1 : Matrix B B ℂ)) := by
  ext ⟨⟨α, a⟩, ⟨b, β⟩⟩ ⟨α₀, β₀⟩
  have hT : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [attachAncilla, colKron, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
    bellVector, kronecker_apply, Matrix.one_apply, maxEntangled, smul_eq_mul]
  have h : ∀ s, star (E.W s a α) * (invSqrtCard A : ℂ) * (E.W s b α₀ * if β = β₀ then 1 else 0) =
      (invSqrtCard A : ℂ) * (if β = β₀ then 1 else 0) * (E.W s b α₀ * star (E.W s a α)) :=
    fun s => by ring
  simp only [h, ← Finset.mul_sum, E.complete]
  by_cases h1 : α = α₀ <;> by_cases h2 : β = β₀ <;> by_cases h3 : a = b
  · subst h1 h2 h3; field_simp; simp
  all_goals simp [h1, h2, h3, eq_comm]

/-- The Bell-controlled target `C = ∑_s Π_s ⊗ (W_s ⊗ I) U (W_s† ⊗ I)` on
`Aa : bB` (`lem:dilation`); Bob's target dimension is `|A| |B|`. -/
noncomputable def bellControlled (U : Matrix (A × B) (A × B) ℂ) :
    Matrix ((A × A) × (A × B)) ((A × A) × (A × B)) ℂ :=
  ∑ s, bellProj E s ⊗ₖ ((E.W s ⊗ₖ (1 : Matrix B B ℂ)) * U * (star (E.W s) ⊗ₖ (1 : Matrix B B ℂ)))

theorem bellControlled_mem_unitaryGroup [Nonempty A] {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) : bellControlled E U ∈ unitaryGroup ((A × A) × (A × B)) ℂ :=
  (bellResolution E).sum_kronecker_mem_unitaryGroup _ fun s =>
    mul_mem (mul_mem (kronecker_mem_unitaryGroup (E.mem s) (one_mem _)) hU)
      (kronecker_mem_unitaryGroup (Unitary.star_mem (E.mem s)) (one_mem _))

/-- **Intertwining relation** (`eq:intertwiner`): `C J = J U`. -/
theorem bellControlled_mul_attach [Nonempty A] (U : Matrix (A × B) (A × B) ℂ) :
    bellControlled E U * attachAncilla (maxEntangled A) = attachAncilla (maxEntangled A) * U := by
  rw [attachAncilla_eq_sum_bell E, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [bellControlled, Matrix.mul_sum, Matrix.sum_mul, kronecker_mul_colKron,
    bellProj_mulVec, colKron_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single t]
  · have hWW : (star (E.W t) ⊗ₖ (1 : Matrix B B ℂ)) * (E.W t ⊗ₖ (1 : Matrix B B ℂ)) = 1 := by
      rw [← mul_kronecker_mul, mem_unitaryGroup_iff'.mp (E.mem t), Matrix.one_mul,
        one_kronecker_one]
    simp only [ite_true, Matrix.mul_assoc, hWW, Matrix.mul_one]
  · intro s _ hs
    simp [hs, colKron_zero]
  · simp

/-- **Controlled dilation** (`lem:dilation`). Any LOSCC protocol for the
Bell-controlled unitary `C` yields one for `U` with the same normalized
diamond error and resource Schmidt rank at most `|A|` times larger. -/
theorem HasApproxLOSCC.bellDilation [Nonempty A] {U : Matrix (A × B) (A × B) ℂ} {R : ℕ} {ε : ℝ}
    (h : HasApproxLOSCC (bellControlled E U) R ε) :
    HasApproxLOSCCEnv U (Fintype.card A * R) ε :=
  h.dilation (maxEntangled A) isUnitVector_maxEntangled' (schmidtRank_le_card_left _)
    (bellControlled_mul_attach E U)

end Bell

section ClockShift

variable (N : ℕ) [NeZero N]

/-- The clock-and-shift operators `X^p Z^q` on `ℤ/N`. -/
noncomputable def clockShift (s : ZMod N × ZMod N) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun i j => if i = j + s.1 then (ZMod.stdAddChar (s.2 * j) : ℂ) else 0

theorem stdAddChar_star_mul (x : ZMod N) :
    star (ZMod.stdAddChar x : ℂ) * ZMod.stdAddChar x = 1 := by
  rw [star_stdAddChar, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

theorem sum_stdAddChar_mul (y : ZMod N) :
    ∑ x : ZMod N, (ZMod.stdAddChar (x * y) : ℂ) = if y = 0 then (N : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split_ifs <;> simp

/-- Clock and shift form a unitary error basis of `ℤ/N`. -/
noncomputable def clockShiftBasis : UnitaryErrorBasis (ZMod N) (ZMod N × ZMod N) where
  W := clockShift N
  mem s := by
    rw [mem_unitaryGroup_iff']
    ext j k
    simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, clockShift,
      Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (j + s.1)]
    · by_cases h : j = k
      · subst h
        simpa using stdAddChar_star_mul N (s.2 * j)
      · have : j + s.1 ≠ k + s.1 := fun e => h (add_right_cancel e)
        simp [this, h]
    · intro i _ hi
      simp [hi]
    · simp
  trace_orth s t := by
    rw [Finset.sum_comm]
    have h : ∀ j, ∑ i, star (clockShift N t i j) * clockShift N s i j =
        if s.1 = t.1 then (ZMod.stdAddChar (j * (s.2 - t.2)) : ℂ) else 0 := by
      intro j
      rw [Finset.sum_eq_single (j + s.1)]
      · simp only [clockShift, Matrix.of_apply, ite_true]
        by_cases h1 : s.1 = t.1
        · simp only [h1, ite_true, star_stdAddChar, ← AddChar.map_add_eq_mul]
          congr 1; ring
        · have : j + s.1 ≠ j + t.1 := fun e => h1 (add_left_cancel e)
          simp [this, h1]
      · intro i _ hi
        simp [clockShift, hi]
      · simp
    simp only [h]
    by_cases h1 : s.1 = t.1
    · simp only [h1, ite_true, sum_stdAddChar_mul, ZMod.card, sub_eq_zero]
      by_cases h2 : s.2 = t.2
      · have : s = t := Prod.ext h1 h2
        simp [this]
      · have : s ≠ t := fun e => h2 (congrArg Prod.snd e)
        simp [h2, this]
    · have : s ≠ t := fun e => h1 (congrArg Prod.fst e)
      simp [h1, this]
  complete i j k l := by
    rw [Fintype.sum_prod_type]
    have h : ∀ p, ∑ q : ZMod N, clockShift N (p, q) i j * star (clockShift N (p, q) k l) =
        if i = j + p ∧ k = l + p then (if j = l then (N : ℂ) else 0) else 0 := by
      intro p
      simp only [clockShift, Matrix.of_apply]
      by_cases h1 : i = j + p <;> by_cases h2 : k = l + p
      · simp only [h1, h2, ite_true, and_self, star_stdAddChar, ← AddChar.map_add_eq_mul]
        have : ∀ q : ZMod N, q * j + -(q * l) = q * (j - l) := fun q => by ring
        simp only [this, sum_stdAddChar_mul, sub_eq_zero]
      all_goals simp [h1, h2]
    simp only [h, ZMod.card]
    by_cases hjl : j = l
    · subst hjl
      simp only [ite_true]
      rw [Finset.sum_eq_single (i - j)]
      · by_cases hik : i = k
        · subst hik; simp
        · have : ¬ (k = j + (i - j)) := by intro e; apply hik; rw [e]; ring
          simp only [this, and_false, ite_false]
          simp [hik]
      · intro p _ hp
        have : ¬ (i = j + p) := by intro e; apply hp; rw [e]; ring
        simp [this]
      · simp
    · simp [hjl]

end ClockShift

section Standard

variable {A A' B S : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
variable [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]

/-- Transport a unitary error basis along a bijection. -/
def UnitaryErrorBasis.reindex (E : UnitaryErrorBasis A S) (e : A ≃ A') : UnitaryErrorBasis A' S where
  W s := (E.W s).submatrix e.symm e.symm
  mem s := by
    have h := E.mem s
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at h ⊢
    rw [conjTranspose_submatrix, submatrix_mul_equiv, h, submatrix_one_equiv]
  trace_orth s t := by
    simp only [submatrix_apply]
    calc ∑ i, ∑ j, star (E.W t (e.symm i) (e.symm j)) * E.W s (e.symm i) (e.symm j)
        = ∑ i, ∑ j, star (E.W t i j) * E.W s i j := by
          rw [← e.symm.sum_comp (fun i => ∑ j, star (E.W t i j) * E.W s i j)]
          exact Finset.sum_congr rfl fun i _ =>
            e.symm.sum_comp (fun j => star (E.W t (e.symm i) j) * E.W s (e.symm i) j)
      _ = _ := by rw [E.trace_orth, Fintype.card_congr e]
  complete i j k l := by
    simp only [submatrix_apply, E.complete, Fintype.card_congr e.symm, e.symm.injective.eq_iff]

/-- The standard unitary error basis of a nonempty finite type: clock and
shift on `ℤ/|A|`, transported to `A`. -/
noncomputable def stdErrorBasis (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] :
    UnitaryErrorBasis A (ZMod (Fintype.card A) × ZMod (Fintype.card A)) :=
  haveI : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  (clockShiftBasis (Fintype.card A)).reindex
    (Fintype.equivOfCardEq (by rw [ZMod.card])).symm

/-- **Controlled dilation, unconditional form** (`lem:dilation`). For every
`U` on `A × B` there is a Bell-controlled unitary `C` on `Aa : bB`, block
diagonal for Alice's Bell projectors with unitary blocks on Bob's `|A| |B|`
dimensional system, such that every LOSCC protocol for `C` yields one for `U`
with the same normalized error and `|A|` times the resource Schmidt rank. -/
theorem HasApproxLOSCC.stdDilation [Nonempty A] {U : Matrix (A × B) (A × B) ℂ} {R : ℕ} {ε : ℝ}
    (h : HasApproxLOSCC (bellControlled (stdErrorBasis A) U) R ε) :
    HasApproxLOSCCEnv U (Fintype.card A * R) ε :=
  h.bellDilation (stdErrorBasis A)

/-- Bob's blocks `V_s = (W_s ⊗ I) U (W_s† ⊗ I)` of the standard dilation. -/
noncomputable def stdDilationBlock [Nonempty A] (U : Matrix (A × B) (A × B) ℂ)
    (s : ZMod (Fintype.card A) × ZMod (Fintype.card A)) : Matrix (A × B) (A × B) ℂ :=
  ((stdErrorBasis A).W s ⊗ₖ (1 : Matrix B B ℂ)) * U * (star ((stdErrorBasis A).W s) ⊗ₖ 1)

/-- **Finite-table certificate for an arbitrary bipartite
unitary.** Let `Q : T → U(A × B)` be a unitary table indexed by a finite Abelian
group `T` and, for every Bell sector `s`, let `B_s` be a doubly stochastic
transport matrix whose transport mean `|T|⁻¹ ∑_{ℓ,j} B_s ℓ j Q_ℓ† Q_j` is within
`ε` of the dilation block `V_s`. Then `U` has an LOSCC protocol (with local
registers discarded at the end) with normalized diamond error at most `2ε`
and resource Schmidt rank at most `|A| |T|`. -/
theorem hasApproxLOSCCEnv_of_transport [Nonempty A] {T : Type} [Fintype T] [DecidableEq T]
    [AddCommGroup T] (X : CharacterTable T T) {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) (Q : T → Matrix (A × B) (A × B) ℂ)
    (hQ : ∀ j, Q j ∈ unitaryGroup (A × B) ℂ)
    (Bt : ZMod (Fintype.card A) × ZMod (Fintype.card A) → Matrix T T ℝ)
    (hB : ∀ s, Bt s ∈ doublyStochastic ℝ T) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ s, opNorm ((Fintype.card T : ℂ)⁻¹ • ∑ ℓ, ∑ j, (Bt s ℓ j : ℂ) • ((Q ℓ)ᴴ * Q j) -
      stdDilationBlock U s) ≤ ε) :
    HasApproxLOSCCEnv U (Fintype.card A * Fintype.card T) (2 * ε) := by
  have hg : ∀ s, stdDilationBlock U s ∈ unitaryGroup (A × B) ℂ := fun s =>
    mul_mem (mul_mem (kronecker_mem_unitaryGroup ((stdErrorBasis A).mem s) (one_mem _)) hU)
      (kronecker_mem_unitaryGroup (Unitary.star_mem ((stdErrorBasis A).mem s)) (one_mem _))
  exact HasApproxLOSCC.stdDilation
    (hasApproxLOSCC_controlled_transport (bellResolution (stdErrorBasis A)) Q hQ X
      (stdDilationBlock U) hg Bt hB hε0 hε)

end Standard

end NLQC.Core
