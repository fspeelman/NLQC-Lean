module

public import NLQC.Core.Protocols.Composition
public import NLQC.Core.Protocols.ControlledDilation

@[expose] public section

/-!
# Local stages with changing registers before one classical exchange
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

section Kraus

variable {iA ρ₁ ρ₂ mA oA : Type} [Fintype iA] [Fintype ρ₁] [Fintype ρ₂] [Fintype mA]
  [Fintype oA] [DecidableEq iA] [DecidableEq ρ₁] [DecidableEq ρ₂] [DecidableEq mA]

/-- Apply `K₁` (using the first resource register), then `K₂` (using the
second); the registers may change in between. -/
def labSeq (K₁ : Matrix mA (iA × ρ₁) ℂ) (K₂ : Matrix oA (mA × ρ₂) ℂ) :
    Matrix oA (iA × (ρ₁ × ρ₂)) ℂ :=
  K₂ * (K₁ ⊗ₖ (1 : Matrix ρ₂ ρ₂ ℂ)).submatrix id (Equiv.prodAssoc iA ρ₁ ρ₂).symm

omit [Fintype iA] [Fintype ρ₁] [DecidableEq iA] [DecidableEq ρ₁] [Fintype oA] [DecidableEq mA] in
theorem labSeq_slice (K₁ : Matrix mA (iA × ρ₁) ℂ) (K₂ : Matrix oA (mA × ρ₂) ℂ)
    (r : ρ₁ × ρ₂) :
    (labSeq K₁ K₂).submatrix id (fun a => (a, r)) =
      K₂.submatrix id (fun m => (m, r.2)) * K₁.submatrix id (fun a => (a, r.1)) := by
  ext a' a
  simp only [labSeq, submatrix_apply, id, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, Matrix.one_apply, Equiv.prodAssoc_symm_apply, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single r.2 (fun t _ ht => by simp [ht]) (by simp)]
  simp

omit [Fintype iA] [Fintype ρ₁] in
theorem labSeq_normalized {σ₁ σ₂ : Type} [Fintype σ₁] [Fintype σ₂]
    {K₁ : σ₁ → Matrix mA (iA × ρ₁) ℂ} {K₂ : σ₁ → σ₂ → Matrix oA (mA × ρ₂) ℂ}
    (h₁ : ∑ x, (K₁ x)ᴴ * K₁ x = 1) (h₂ : ∀ x₁, ∑ x, (K₂ x₁ x)ᴴ * K₂ x₁ x = 1) :
    ∑ x : σ₁ × σ₂, (labSeq (K₁ x.1) (K₂ x.1 x.2))ᴴ * labSeq (K₁ x.1) (K₂ x.1 x.2) = 1 := by
  let e := (Equiv.prodAssoc iA ρ₁ ρ₂).symm
  let L : σ₁ → Matrix (mA × ρ₂) (iA × (ρ₁ × ρ₂)) ℂ :=
    fun x₁ => (K₁ x₁ ⊗ₖ (1 : Matrix ρ₂ ρ₂ ℂ)).submatrix id e
  have h1 : ∀ x₁ x₂, (labSeq (K₁ x₁) (K₂ x₁ x₂))ᴴ * labSeq (K₁ x₁) (K₂ x₁ x₂) =
      (L x₁)ᴴ * ((K₂ x₁ x₂)ᴴ * K₂ x₁ x₂) * L x₁ := by
    intro x₁ x₂
    simp only [labSeq, conjTranspose_mul, Matrix.mul_assoc]
    rfl
  have h2 : ∀ x₁, ∑ x₂, (L x₁)ᴴ * ((K₂ x₁ x₂)ᴴ * K₂ x₁ x₂) * L x₁ = (L x₁)ᴴ * L x₁ := by
    intro x₁
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, h₂, Matrix.mul_one]
  have h3 : ∀ x₁, (L x₁)ᴴ * L x₁ =
      (((K₁ x₁)ᴴ * K₁ x₁) ⊗ₖ (1 : Matrix ρ₂ ρ₂ ℂ)).submatrix e e := by
    intro x₁
    simp only [L]
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.mul_one]
  rw [Fintype.sum_prod_type]
  simp only [h1, h2, h3]
  rw [← submatrix_sum, ← sum_kronecker, h₁, one_kronecker_one, submatrix_one_equiv]

end Kraus

section Slices

variable {iA iB oA oB ρA ρB : Type} [Fintype iA] [Fintype iB] [Fintype ρA] [Fintype ρB]
  [DecidableEq iA] [DecidableEq iB]

/-- Local Kraus operators applied to an inserted resource: the resource-weighted
sum of the Kraus slices (registers may change). -/
theorem kronecker_mul_insertResource_lab (K : Matrix oA (iA × ρA) ℂ)
    (L : Matrix oB (iB × ρB) ℂ) (η : ρA × ρB → ℂ) :
    (K ⊗ₖ L) * insertResource iA iB η =
      ∑ r, ∑ s, η (r, s) •
        (K.submatrix id (fun a => (a, r)) ⊗ₖ L.submatrix id (fun b => (b, s))) := by
  ext ⟨a', b'⟩ ⟨a, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, insertResource_apply,
    Matrix.sum_apply, Matrix.smul_apply, submatrix_apply, id, smul_eq_mul]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
  simp only [ite_true]
  exact Finset.sum_congr rfl fun s _ => by ring

end Slices

/-- One stage of local operations before the exchange: a fresh shared pure
resource and, in each laboratory, a finite Kraus instrument for every context
(the party's earlier local record). The registers held in each laboratory may
change from `iA`, `iB` to `oA`, `oB`. -/
structure LabStage (cA cB iA iB oA oB ρA ρB σA σB : Type)
    [Fintype iA] [Fintype iB] [Fintype oA] [Fintype oB] [Fintype ρA] [Fintype ρB]
    [Fintype σA] [Fintype σB] [DecidableEq iA] [DecidableEq iB] [DecidableEq ρA]
    [DecidableEq ρB] where
  resource : ρA × ρB → ℂ
  resource_unit : IsUnitVector resource
  krausA : cA → σA → Matrix oA (iA × ρA) ℂ
  krausB : cB → σB → Matrix oB (iB × ρB) ℂ
  normalizedA : ∀ c, ∑ x, (krausA c x)ᴴ * krausA c x = 1
  normalizedB : ∀ d, ∑ y, (krausB d y)ᴴ * krausB d y = 1

namespace LabStage

variable {cA cB iA iB oA oB ρA ρB σA σB : Type}
  [Fintype iA] [Fintype iB] [Fintype oA] [Fintype oB] [Fintype ρA] [Fintype ρB]
  [Fintype σA] [Fintype σB] [DecidableEq iA] [DecidableEq iB] [DecidableEq ρA]
  [DecidableEq ρB]

/-- The joint branch `(K^A_{c,x} ⊗ K^B_{d,y}) J_η` for contexts `c`, `d` and
outcomes `x`, `y`. -/
def branch (P : LabStage cA cB iA iB oA oB ρA ρB σA σB) (c : cA) (d : cB) (x : σA) (y : σB) :
    Matrix (oA × oB) (iA × iB) ℂ :=
  (P.krausA c x ⊗ₖ P.krausB d y) * insertResource iA iB P.resource

theorem branch_apply (P : LabStage cA cB iA iB oA oB ρA ρB σA σB) (c : cA) (d : cB) (x : σA)
    (y : σB) (p : oA × oB) (q : iA × iB) :
    P.branch c d x y p q = ∑ r, ∑ s,
      P.krausA c x p.1 (q.1, r) * P.krausB d y p.2 (q.2, s) * P.resource (r, s) := by
  obtain ⟨a', b'⟩ := p
  obtain ⟨a, b⟩ := q
  simp only [branch, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    insertResource_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
  simp

/-- Precompose the contexts. -/
def comap {cA' cB' : Type} (P : LabStage cA cB iA iB oA oB ρA ρB σA σB) (fA : cA' → cA)
    (fB : cB' → cB) : LabStage cA' cB' iA iB oA oB ρA ρB σA σB where
  resource := P.resource
  resource_unit := P.resource_unit
  krausA c := P.krausA (fA c)
  krausB d := P.krausB (fB d)
  normalizedA c := P.normalizedA (fA c)
  normalizedB d := P.normalizedB (fB d)

@[simp] theorem branch_comap {cA' cB' : Type} (P : LabStage cA cB iA iB oA oB ρA ρB σA σB)
    (fA : cA' → cA) (fB : cB' → cB) (c : cA') (d : cB') (x : σA) (y : σB) :
    (P.comap fA fB).branch c d x y = P.branch (fA c) (fB d) x y := rfl

section AndThen

variable {mA mB ρA₂ ρB₂ σA₂ σB₂ : Type} [Fintype mA] [Fintype mB] [Fintype ρA₂]
  [Fintype ρB₂] [Fintype σA₂] [Fintype σB₂] [DecidableEq mA] [DecidableEq mB]
  [DecidableEq ρA₂] [DecidableEq ρB₂]

/-- **Adaptive composition**: perform `P`, then `Q`, whose Kraus operators may
depend on each party's own outcome of `P`; both resources are shared in advance. -/
def andThen (P : LabStage cA cB iA iB mA mB ρA ρB σA σB)
    (Q : LabStage (cA × σA) (cB × σB) mA mB oA oB ρA₂ ρB₂ σA₂ σB₂) :
    LabStage cA cB iA iB oA oB (ρA × ρA₂) (ρB × ρB₂) (σA × σA₂) (σB × σB₂) where
  resource := prodResource P.resource Q.resource
  resource_unit := isUnitVector_prodResource P.resource_unit Q.resource_unit
  krausA c x := labSeq (P.krausA c x.1) (Q.krausA (c, x.1) x.2)
  krausB d y := labSeq (P.krausB d y.1) (Q.krausB (d, y.1) y.2)
  normalizedA c := labSeq_normalized (K₁ := P.krausA c) (K₂ := fun x₁ => Q.krausA (c, x₁))
    (P.normalizedA c) fun x₁ => Q.normalizedA (c, x₁)
  normalizedB d := labSeq_normalized (K₁ := P.krausB d) (K₂ := fun y₁ => Q.krausB (d, y₁))
    (P.normalizedB d) fun y₁ => Q.normalizedB (d, y₁)

/-- **Branches multiply**: operations in different laboratories commute, so
the composite branch is the second branch times the first. -/
theorem branch_andThen (P : LabStage cA cB iA iB mA mB ρA ρB σA σB)
    (Q : LabStage (cA × σA) (cB × σB) mA mB oA oB ρA₂ ρB₂ σA₂ σB₂) (c : cA) (d : cB)
    (x : σA × σA₂) (y : σB × σB₂) :
    (P.andThen Q).branch c d x y = Q.branch (c, x.1) (d, y.1) x.2 y.2 * P.branch c d x.1 y.1 := by
  rw [branch, branch, branch, kronecker_mul_insertResource_lab, kronecker_mul_insertResource_lab,
    kronecker_mul_insertResource_lab]
  simp only [andThen, Fintype.sum_prod_type, labSeq_slice, prodResource]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← mul_kronecker_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  conv_lhs => rw [Finset.sum_comm]

end AndThen

/-- Exchange the two laboratories. -/
def swap (P : LabStage cA cB iA iB oA oB ρA ρB σA σB) :
    LabStage cB cA iB iA oB oA ρB ρA σB σA where
  resource q := P.resource (q.2, q.1)
  resource_unit := by
    unfold IsUnitVector
    have h := P.resource_unit
    unfold IsUnitVector at h
    rw [← h]
    exact Fintype.sum_equiv (Equiv.prodComm ρB ρA) _ _ fun _ => rfl
  krausA := P.krausB
  krausB := P.krausA
  normalizedA := P.normalizedB
  normalizedB := P.normalizedA

theorem branch_swap (P : LabStage cA cB iA iB oA oB ρA ρB σA σB) (d : cB) (c : cA) (y : σB)
    (x : σA) : P.swap.branch d c y x = (P.branch c d x y).submatrix Prod.swap Prod.swap := by
  ext ⟨b', a'⟩ ⟨b, a⟩
  simp only [branch, swap, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    insertResource_apply, submatrix_apply, Prod.swap_prod_mk]
  conv_lhs => rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
  conv_rhs => rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  conv_lhs => arg 2; ext r; rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  conv_rhs => arg 2; ext r; rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    simp only [ite_true, one_mul, mul_one]; ring

/-- Relabel the registers of both laboratories by equivalences. -/
def mapLab {iA' iB' oA' oB' : Type} [Fintype iA'] [Fintype iB'] [Fintype oA'] [Fintype oB']
    [DecidableEq iA'] [DecidableEq iB'] (P : LabStage cA cB iA iB oA oB ρA ρB σA σB)
    (eiA : iA' ≃ iA) (eiB : iB' ≃ iB) (eoA : oA' ≃ oA) (eoB : oB' ≃ oB) :
    LabStage cA cB iA' iB' oA' oB' ρA ρB σA σB where
  resource := P.resource
  resource_unit := P.resource_unit
  krausA c x := (P.krausA c x).submatrix eoA (Equiv.prodCongr eiA (Equiv.refl ρA))
  krausB d y := (P.krausB d y).submatrix eoB (Equiv.prodCongr eiB (Equiv.refl ρB))
  normalizedA c := by
    simp only [conjTranspose_submatrix, submatrix_mul_equiv]
    rw [← submatrix_sum Finset.univ (fun x => (P.krausA c x)ᴴ * P.krausA c x),
      P.normalizedA c, submatrix_one_equiv]
  normalizedB d := by
    simp only [conjTranspose_submatrix, submatrix_mul_equiv]
    rw [← submatrix_sum Finset.univ (fun y => (P.krausB d y)ᴴ * P.krausB d y),
      P.normalizedB d, submatrix_one_equiv]

theorem branch_mapLab {iA' iB' oA' oB' : Type} [Fintype iA'] [Fintype iB'] [Fintype oA']
    [Fintype oB'] [DecidableEq iA'] [DecidableEq iB'] (P : LabStage cA cB iA iB oA oB ρA ρB σA σB)
    (eiA : iA' ≃ iA) (eiB : iB' ≃ iB) (eoA : oA' ≃ oA) (eoB : oB' ≃ oB) (c : cA) (d : cB)
    (x : σA) (y : σB) :
    (P.mapLab eiA eiB eoA eoB).branch c d x y =
      (P.branch c d x y).submatrix (Prod.map eoA eoB) (Prod.map eiA eiB) := by
  ext ⟨a', b'⟩ ⟨a, b⟩
  simp only [branch, mapLab, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    insertResource_apply, submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  rw [← eiA.sum_comp]
  refine Finset.sum_congr rfl fun _ _ => ?_
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← eiB.sum_comp]
  simp only [EmbeddingLike.apply_eq_iff_eq]

/-- An untouched register `D` in Alice's laboratory. -/
def idleA (D : Type) [Fintype D] [DecidableEq D] (P : LabStage cA cB iA iB oA oB ρA ρB σA σB) :
    LabStage cA cB (D × iA) iB (D × oA) oB ρA ρB σA σB where
  resource := P.resource
  resource_unit := P.resource_unit
  krausA c x := ((1 : Matrix D D ℂ) ⊗ₖ P.krausA c x).submatrix id (Equiv.prodAssoc D iA ρA)
  krausB := P.krausB
  normalizedA c := by
    have h : ∀ x, (((1 : Matrix D D ℂ) ⊗ₖ P.krausA c x).submatrix id
        (Equiv.prodAssoc D iA ρA))ᴴ * ((1 : Matrix D D ℂ) ⊗ₖ P.krausA c x).submatrix id
          (Equiv.prodAssoc D iA ρA) = ((1 : Matrix D D ℂ) ⊗ₖ ((P.krausA c x)ᴴ *
            P.krausA c x)).submatrix (Equiv.prodAssoc D iA ρA) (Equiv.prodAssoc D iA ρA) := by
      intro x
      rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
        conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    simp only [h]
    rw [← submatrix_sum Finset.univ
      (fun x => (1 : Matrix D D ℂ) ⊗ₖ ((P.krausA c x)ᴴ * P.krausA c x)), ← kronecker_sum,
      P.normalizedA c, one_kronecker_one, submatrix_one_equiv]
  normalizedB := P.normalizedB

theorem branch_idleA (D : Type) [Fintype D] [DecidableEq D]
    (P : LabStage cA cB iA iB oA oB ρA ρB σA σB) (c : cA) (d : cB) (x : σA) (y : σB) :
    (P.idleA D).branch c d x y = Matrix.of fun (p : (D × oA) × oB) (q : (D × iA) × iB) =>
      (if p.1.1 = q.1.1 then 1 else 0) * P.branch c d x y (p.1.2, p.2) (q.1.2, q.2) := by
  ext ⟨⟨e', a'⟩, b'⟩ ⟨⟨e, a⟩, b⟩
  simp only [branch, idleA, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    insertResource_apply, submatrix_apply, id, Equiv.prodAssoc_apply, Matrix.of_apply,
    Matrix.one_apply, Finset.mul_sum]
  rw [Finset.sum_eq_single e (fun e₀ _ h => by simp [Prod.mk.injEq, h]) (by simp)]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [Prod.mk.injEq, true_and]
  ring

/-- A stage without resource: each party applies a Kraus instrument. -/
def noResource (KA : cA → σA → Matrix oA iA ℂ) (KB : cB → σB → Matrix oB iB ℂ)
    (hA : ∀ c, ∑ x, (KA c x)ᴴ * KA c x = 1) (hB : ∀ d, ∑ y, (KB d y)ᴴ * KB d y = 1) :
    LabStage cA cB iA iB oA oB Unit Unit σA σB where
  resource _ := 1
  resource_unit := by simp [IsUnitVector]
  krausA c x := (KA c x).submatrix id Prod.fst
  krausB d y := (KB d y).submatrix id Prod.fst
  normalizedA c := by
    have h := hA c
    ext p q
    have := congrFun (congrFun h p.1) q.1
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, Prod.ext_iff] using this
  normalizedB d := by
    have h := hB d
    ext p q
    have := congrFun (congrFun h p.1) q.1
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, Prod.ext_iff] using this

theorem branch_noResource (KA : cA → σA → Matrix oA iA ℂ) (KB : cB → σB → Matrix oB iB ℂ)
    (hA : ∀ c, ∑ x, (KA c x)ᴴ * KA c x = 1) (hB : ∀ d, ∑ y, (KB d y)ᴴ * KB d y = 1)
    (c : cA) (d : cB) (x : σA) (y : σB) :
    (noResource KA KB hA hB).branch c d x y = KA c x ⊗ₖ KB d y := by
  ext ⟨a', b'⟩ ⟨a, b⟩
  simp [branch, noResource, Matrix.mul_apply, Fintype.sum_prod_type, insertResource_apply]

end LabStage

/-! ### Iterated rounds -/

/-- `B × X × ⋯ × X` (`r` factors `X`), nested to the left. -/
def labIterType (B X : Type) : ℕ → Type
  | 0 => B
  | r + 1 => labIterType B X r × X

instance instFintypeLabIterType (B X : Type) [Fintype B] [Fintype X] :
    (r : ℕ) → Fintype (labIterType B X r)
  | 0 => inferInstanceAs (Fintype B)
  | r + 1 => @instFintypeProd _ _ (instFintypeLabIterType B X r) inferInstance

instance instDecidableEqLabIterType (B X : Type) [DecidableEq B] [DecidableEq X] :
    (r : ℕ) → DecidableEq (labIterType B X r)
  | 0 => inferInstanceAs (DecidableEq B)
  | r + 1 => @instDecidableEqProd _ _ (instDecidableEqLabIterType B X r) inferInstance

theorem card_labIterType (B X : Type) [Fintype B] [Fintype X] (r : ℕ) :
    Fintype.card (labIterType B X r) = Fintype.card B * Fintype.card X ^ r := by
  induction r with
  | zero => simp [labIterType]; rfl
  | succ r ih =>
    change Fintype.card (labIterType B X r × X) = _
    rw [Fintype.card_prod, ih, pow_succ, mul_assoc]

namespace LabStage

variable {cA cB iA iB mA mB ρA₀ ρB₀ σA₀ σB₀ ρA ρB σA σB SA SB : Type}
  [Fintype iA] [Fintype iB] [Fintype mA] [Fintype mB] [Fintype ρA₀] [Fintype ρB₀]
  [Fintype σA₀] [Fintype σB₀] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
  [DecidableEq iA] [DecidableEq iB] [DecidableEq mA] [DecidableEq mB] [DecidableEq ρA₀]
  [DecidableEq ρB₀] [DecidableEq ρA] [DecidableEq ρB]

/-- The local state after `r` rounds: start from `s₀ c x₀` and update with each
round's own outcome. -/
def iterState {c σ₀ σ S : Type} (s₀ : c → σ₀ → S) (step : ℕ → S → σ → S) :
    (r : ℕ) → c → labIterType σ₀ σ r → S
  | 0 => s₀
  | r + 1 => fun c h => step (r + 1) (iterState s₀ step r c h.1) h.2

/-- A first stage followed by `r` rounds; round `k` sees only each party's local
state (`iterState`), which is updated with the party's own outcomes. -/
def iterate (P₀ : LabStage cA cB iA iB mA mB ρA₀ ρB₀ σA₀ σB₀)
    (R : ℕ → LabStage SA SB mA mB mA mB ρA ρB σA σB) (sA : cA → σA₀ → SA)
    (sB : cB → σB₀ → SB) (stA : ℕ → SA → σA → SA) (stB : ℕ → SB → σB → SB) :
    (r : ℕ) → LabStage cA cB iA iB mA mB (labIterType ρA₀ ρA r) (labIterType ρB₀ ρB r)
      (labIterType σA₀ σA r) (labIterType σB₀ σB r)
  | 0 => P₀
  | r + 1 => (iterate P₀ R sA sB stA stB r).andThen
      ((R (r + 1)).comap (fun p => iterState sA stA r p.1 p.2)
        (fun q => iterState sB stB r q.1 q.2))

theorem branch_iterate_zero (P₀ : LabStage cA cB iA iB mA mB ρA₀ ρB₀ σA₀ σB₀)
    (R : ℕ → LabStage SA SB mA mB mA mB ρA ρB σA σB) (sA : cA → σA₀ → SA)
    (sB : cB → σB₀ → SB) (stA : ℕ → SA → σA → SA) (stB : ℕ → SB → σB → SB) (c : cA) (d : cB)
    (x : σA₀) (y : σB₀) : (iterate P₀ R sA sB stA stB 0).branch c d x y = P₀.branch c d x y :=
  rfl

theorem branch_iterate_succ (P₀ : LabStage cA cB iA iB mA mB ρA₀ ρB₀ σA₀ σB₀)
    (R : ℕ → LabStage SA SB mA mB mA mB ρA ρB σA σB) (sA : cA → σA₀ → SA)
    (sB : cB → σB₀ → SB) (stA : ℕ → SA → σA → SA) (stB : ℕ → SB → σB → SB) (r : ℕ) (c : cA)
    (d : cB) (x : labIterType σA₀ σA r × σA) (y : labIterType σB₀ σB r × σB) :
    (iterate P₀ R sA sB stA stB (r + 1)).branch c d x y =
      (R (r + 1)).branch (iterState sA stA r c x.1) (iterState sB stB r d y.1) x.2 y.2 *
        (iterate P₀ R sA sB stA stB r).branch c d x.1 y.1 := by
  exact branch_andThen _ _ c d x y

end LabStage

section ToShared

variable {ιA ιB ρA ρB σA σB : Type} [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB]
  [Fintype σA] [Fintype σB] [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]

/-- A context-free stage with unchanged registers is a shared measurement. -/
def LabStage.toShared (P : LabStage Unit Unit ιA ιB ιA ιB ρA ρB σA σB) :
    SharedMeasurement ιA ιB ρA ρB σA σB where
  resource := P.resource
  resource_unit := P.resource_unit
  krausA := P.krausA ()
  krausB := P.krausB ()
  normalizedA := P.normalizedA ()
  normalizedB := P.normalizedB ()

theorem LabStage.branch_toShared (P : LabStage Unit Unit ιA ιB ιA ιB ρA ρB σA σB) (x : σA)
    (y : σB) : P.toShared.branch x y = P.branch () () x y := rfl

/-- **Exact LOSCC from a stage.** If every branch of a context-free stage is a
scalar multiple of a local unitary byproduct times `U`, then `U` has an exact
LOSCC implementation (inverting the byproducts after the exchange) whose
resource has Schmidt rank at most `|ρA|`. -/
theorem LabStage.hasExactLOSCC_of_branch (P : LabStage Unit Unit ιA ιB ιA ιB ρA ρB σA σB)
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ)
    (h : ∀ x y, ∃ (c : ℂ) (PA : Matrix ιA ιA ℂ) (PB : Matrix ιB ιB ℂ),
      PA ∈ unitaryGroup ιA ℂ ∧ PB ∈ unitaryGroup ιB ℂ ∧
        P.branch () () x y = c • ((PA ⊗ₖ PB) * U)) :
    HasExactLOSCC U (Fintype.card ρA) := by
  choose c PA PB hPA hPB hc using h
  let F : ByproductForm P.toShared U :=
    { coeff := c, byproductA := PA, byproductB := PB, byproductA_mem := hPA,
      byproductB_mem := hPB, branch_eq := hc }
  exact ⟨ρA, ρB, σA, σB, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, F.protocol, F.operationalChannel_protocol hU,
    (F.hasQuantumFootprint_protocol _).mpr (schmidtRank_le_card_left _)⟩

/-- **Local unitaries before and after.** If every branch of a context-free stage is a
scalar multiple of a local unitary times `U`, then `(V_A ⊗ V_B) U (W_A ⊗ W_B)` has an exact
LOSCC implementation with the same resource: apply `W_A ⊗ W_B` first and absorb `V_A ⊗ V_B`
into the corrections. -/
theorem LabStage.hasExactLOSCC_local_of_branch (P : LabStage Unit Unit ιA ιB ιA ιB ρA ρB σA σB)
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ)
    (h : ∀ x y, ∃ (c : ℂ) (PA : Matrix ιA ιA ℂ) (PB : Matrix ιB ιB ℂ),
      PA ∈ unitaryGroup ιA ℂ ∧ PB ∈ unitaryGroup ιB ℂ ∧
        P.branch () () x y = c • ((PA ⊗ₖ PB) * U))
    {VA WA : Matrix ιA ιA ℂ} {VB WB : Matrix ιB ιB ℂ} (hVA : VA ∈ unitaryGroup ιA ℂ)
    (hVB : VB ∈ unitaryGroup ιB ℂ) (hWA : WA ∈ unitaryGroup ιA ℂ) (hWB : WB ∈ unitaryGroup ιB ℂ) :
    HasExactLOSCC ((VA ⊗ₖ VB) * U * (WA ⊗ₖ WB)) (Fintype.card ρA) := by
  let Q₀ : LabStage Unit Unit ιA ιB ιA ιB Unit Unit Unit Unit :=
    LabStage.noResource (fun _ _ => WA) (fun _ _ => WB)
      (fun _ => by rw [Fintype.sum_unique, ← star_eq_conjTranspose]
                   exact mem_unitaryGroup_iff'.mp hWA)
      (fun _ => by rw [Fintype.sum_unique, ← star_eq_conjTranspose]
                   exact mem_unitaryGroup_iff'.mp hWB)
  have hV : (VA ⊗ₖ VB) ∈ unitaryGroup (ιA × ιB) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.mp hVA, mem_unitaryGroup_iff'.mp hVB, one_kronecker_one]
  have hW : (WA ⊗ₖ WB) ∈ unitaryGroup (ιA × ιB) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.mp hWA, mem_unitaryGroup_iff'.mp hWB, one_kronecker_one]
  have hcard : Fintype.card (Unit × ρA) = Fintype.card ρA := by simp
  rw [← hcard]
  refine (Q₀.andThen (P.comap Prod.fst Prod.fst)).hasExactLOSCC_of_branch
    (mul_mem (mul_mem hV hU) hW) fun x y => ?_
  obtain ⟨c, PA, PB, hPA, hPB, hc⟩ := h x.2 y.2
  refine ⟨c, PA * star VA, PB * star VB, mul_mem hPA (Unitary.star_mem hVA),
    mul_mem hPB (Unitary.star_mem hVB), ?_⟩
  rw [LabStage.branch_andThen, LabStage.branch_comap, LabStage.branch_noResource, hc,
    Matrix.smul_mul]
  congr 1
  have e : (star VA ⊗ₖ star VB) * (VA ⊗ₖ VB) = 1 := by
    rw [← mul_kronecker_mul, mem_unitaryGroup_iff'.mp hVA, mem_unitaryGroup_iff'.mp hVB,
      one_kronecker_one]
  rw [mul_kronecker_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star VA ⊗ₖ star VB) (VA ⊗ₖ VB), e, Matrix.one_mul]

end ToShared

end NLQC.Core
