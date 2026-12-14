module

public import NLQC.Core.Protocols.CoherentPhase

@[expose] public section

/-!
# Coherently controlled gates: eigenstates, diagonal targets, local unitaries

Reductions among the coherently controlled tasks of arXiv:2505.23893v3, Sections 3.2 and 4.2,
for controlled families `ctrlU U` (`NLQC.Core.CoherentNLQC`).

* `eigenLocal`: if a product state `ψ_A ⊗ ψ_B` is an eigenvector of every `U x y` (eigenvalue
  `c x y`), preparing it locally and discarding it afterwards turns `Cf-U` into the scalar
  family `c`; same resource and error (`ImplementsUnitary.eigenLocal`).
* `eigenShared`: the same for an entangled eigenvector `ψ`, which is added to the resource
  (`ImplementsUnitary.eigenShared`).
* `absorb` / `unabsorb`: a target diagonal in the computational basis of `A' × B'` is the same
  as a scalar family controlled on `(x, a)`, `(y, b)` (`ImplementsUnitary.absorb`,
  `ImplementsUnitary.unabsorb`).
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

namespace ControlledNLQC

/-! ### Preparing and discarding the target registers -/

section Eigen

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X]
  [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- `|x⟩ ↦ |x⟩ ⊗ |ψ⟩`: prepare the target register in `ψ` (no passenger). -/
def prepMat (ψ : A → ℂ) : Matrix (Unit × (X × A)) (X × Unit) ℂ :=
  Matrix.of fun p q => if p.2.1 = q.1 then ψ p.2.2 else 0

/-- `|x, a⟩ ↦ |x⟩ ⊗ |a⟩_E`: move the target register to the environment. -/
def discardMat (X A : Type) [DecidableEq X] [DecidableEq A] :
    Matrix ((X × Unit) × A) (Unit × (X × A)) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.2.1 ∧ p.2 = q.2.2 then 1 else 0

/-- `|x⟩ ↦ |x⟩`, regrouped (no passenger). -/
def unitMat (X : Type) [DecidableEq X] : Matrix (Unit × X) (X × Unit) ℂ :=
  Matrix.of fun p q => if p.2 = q.1 then 1 else 0

omit [DecidableEq A] in
theorem isIsometry_prepMat {ψ : A → ℂ} (hψ : ∑ a, star (ψ a) * ψ a = 1) :
    IsIsometry (prepMat (X := X) ψ) := by
  ext ⟨x, u⟩ ⟨x', u'⟩
  cases u; cases u'
  simp only [prepMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_zero, Finset.univ_unique,
    Finset.sum_singleton, Prod.mk.injEq, and_true]
  by_cases h : x = x'
  · subst h; simpa using hψ
  · simp [h, Ne.symm h]

theorem isIsometry_discardMat : IsIsometry (discardMat X A) := by
  ext ⟨u, x, a⟩ ⟨u', x', a'⟩
  cases u; cases u'
  simp only [discardMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_zero, star_one,
    Finset.univ_unique, Finset.sum_singleton, Prod.mk.injEq, true_and]
  by_cases h1 : x = x' <;> by_cases h2 : a = a' <;> simp [h1, h2, ite_and] <;> grind

theorem isIsometry_unitMat : IsIsometry (unitMat X) := by
  ext ⟨x, u⟩ ⟨x', u'⟩
  cases u; cases u'
  simp only [unitMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_zero, star_one,
    Finset.univ_unique, Finset.sum_singleton, Prod.mk.injEq, and_true]
  by_cases h : x = x'
  · simp [h]
  · simp [h, Ne.symm h]

/-- **Fixing the target in a product eigenstate**: Alice prepares `ψ_A`, Bob `ψ_B`, they run
`P`, and discard the targets. Same resource. -/
def eigenLocal {X0 Y0 : Type} (P : ControlledNLQC X0 Y0 (X × A) (Y × B) (X × A) (Y × B))
    {ψA : A → ℂ} {ψB : B → ℂ} (hA : ∑ a, star (ψA a) * ψA a = 1)
    (hB : ∑ b, star (ψB b) * ψB b = 1) :
    ControlledNLQC X0 Y0 (X × Unit) (Y × Unit) (X × Unit) (Y × Unit) :=
  sandwich P (prepMat ψA) (prepMat ψB) (discardMat X A) (discardMat Y B)
    (isIsometry_prepMat hA) (isIsometry_prepMat hB) isIsometry_discardMat isIsometry_discardMat

theorem sandwichMap_eigenLocal {U : X → Y → Matrix (A × B) (A × B) ℂ} {ψA : A → ℂ}
    {ψB : B → ℂ} (hA : ∑ a, star (ψA a) * ψA a = 1) (hB : ∑ b, star (ψB b) * ψB b = 1)
    {c : X → Y → ℂ}
    (hc : ∀ x y a b, ∑ a', ∑ b', U x y (a, b) (a', b') * (ψA a' * ψB b') = c x y * (ψA a * ψB b)) :
    sandwichMap (prepMat ψA) (prepMat ψB) (discardMat X A) (discardMat Y B) (adConj (ctrlU U)) =
      adConj (ctrlU (scalarFam c)) := by
  rw [sandwichMap_adConj]
  refine channelOf_eq_adConj_of (v := fun e : A × B => ψA e.1 * ψB e.2) ?_ ?_
  · simp only [Fintype.sum_prod_type, star_mul']
    rw [← hA]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show ∑ b, star (ψA a) * star (ψB b) * (ψA a * ψB b) =
      star (ψA a) * ψA a * ∑ b, star (ψB b) * ψB b by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hB, mul_one]
  rintro ⟨⟨x, u⟩, ⟨y, w⟩⟩ ⟨a, b⟩ ⟨⟨x', u'⟩, ⟨y', w'⟩⟩
  cases u; cases w; cases u'; cases w'
  rw [sandwichMat_apply]
  simp only [prepMat, discardMat, ctrlU, scalarFam, Matrix.of_apply, Fintype.sum_prod_type,
    ite_and, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  by_cases hx : x = x' <;> by_cases hy : y = y'
  · subst hx hy
    simp only [↓reduceIte]
    rw [← hc x y a b]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    ring
  all_goals simp [hx, hy]

/-- **`Cf-U` with a product eigenstate gives the scalar family of eigenvalues**, same resource
and error. -/
theorem _root_.NLQC.Core.ImplementsUnitary.eigenLocal
    {P : ControlledNLQC Unit Unit (X × A) (Y × B) (X × A) (Y × B)}
    {U : X → Y → Matrix (A × B) (A × B) ℂ} {ε : ℝ} (h : ImplementsUnitary P (ctrlU U) ε)
    {ψA : A → ℂ} {ψB : B → ℂ} (hA : ∑ a, star (ψA a) * ψA a = 1)
    (hB : ∑ b, star (ψB b) * ψB b = 1) {c : X → Y → ℂ}
    (hc : ∀ x y a b, ∑ a', ∑ b', U x y (a, b) (a', b') * (ψA a' * ψB b') = c x y * (ψA a * ψB b)) :
    ImplementsUnitary (P.eigenLocal hA hB) (ctrlU (scalarFam c)) ε :=
  h.sandwich _ _ _ _ (sandwichMap_eigenLocal hA hB hc)

theorem resourcePlus_eigenLocal {X0 Y0 RA RB SA SB : Type} {η : RA × RB → ℂ} {φ : SA × SB → ℂ}
    {n m : ℕ} {P : ControlledNLQC X0 Y0 (X × A) (Y × B) (X × A) (Y × B)}
    (h : ResourcePlus P.resource η n φ m) {ψA : A → ℂ} {ψB : B → ℂ}
    (hA : ∑ a, star (ψA a) * ψA a = 1) (hB : ∑ b, star (ψB b) * ψB b = 1) :
    ResourcePlus (P.eigenLocal hA hB).resource η n φ m :=
  resourcePlus_sandwich h _ _ _ _ _ _ _ _

/-- **Fixing the target in a shared eigenstate** `ψ`: `ψ` is added to the resource. -/
def eigenShared {X0 Y0 : Type} (P : ControlledNLQC X0 Y0 (X × A) (Y × B) (X × A) (Y × B))
    (ψ : A × B → ℂ) (hψ : IsUnitVector ψ) :
    ControlledNLQC X0 Y0 (X × Unit) (Y × Unit) (X × Unit) (Y × Unit) :=
  sandwich (P.withState ψ hψ) (unitMat X) (unitMat Y) (discardMat X A) (discardMat Y B)
    isIsometry_unitMat isIsometry_unitMat isIsometry_discardMat isIsometry_discardMat

theorem sandwichMap_eigenShared {U : X → Y → Matrix (A × B) (A × B) ℂ} {ψ : A × B → ℂ}
    (hψ : IsUnitVector ψ) {c : X → Y → ℂ}
    (hc : ∀ x y a b, ∑ a', ∑ b', U x y (a, b) (a', b') * ψ (a', b') = c x y * ψ (a, b)) :
    sandwichMap (unitMat X) (unitMat Y) (discardMat X A) (discardMat Y B)
      (adConj (ctrlU U * insertResource X Y ψ)) = adConj (ctrlU (scalarFam c)) := by
  rw [sandwichMap_adConj]
  refine channelOf_eq_adConj_of (v := ψ) ?_ ?_
  · rw [← Complex.ofReal_one, ← hψ, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [Complex.normSq_eq_conj_mul_self]; rfl
  rintro ⟨⟨x, u⟩, ⟨y, w⟩⟩ ⟨a, b⟩ ⟨⟨x', u'⟩, ⟨y', w'⟩⟩
  cases u; cases w; cases u'; cases w'
  rw [sandwichMat_apply]
  simp only [unitMat, discardMat, ctrlU, scalarFam, Matrix.mul_apply, insertResource_apply,
    Matrix.of_apply, Fintype.sum_prod_type, ite_and, mul_ite, ite_mul, one_mul, mul_one,
    zero_mul, mul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  by_cases hx : x = x' <;> by_cases hy : y = y'
  · subst hx hy
    simp only [↓reduceIte]
    rw [← hc x y a b]
  all_goals simp [hx, hy]

/-- **`Cf-U` with a shared eigenstate gives the scalar family of eigenvalues**, the eigenstate
added to the resource, same error. -/
theorem _root_.NLQC.Core.ImplementsUnitary.eigenShared
    {P : ControlledNLQC Unit Unit (X × A) (Y × B) (X × A) (Y × B)}
    {U : X → Y → Matrix (A × B) (A × B) ℂ} {ε : ℝ} (h : ImplementsUnitary P (ctrlU U) ε)
    {ψ : A × B → ℂ} (hψ : IsUnitVector ψ) {c : X → Y → ℂ}
    (hc : ∀ x y a b, ∑ a', ∑ b', U x y (a, b) (a', b') * ψ (a', b') = c x y * ψ (a, b)) :
    ImplementsUnitary (P.eigenShared ψ hψ) (ctrlU (scalarFam c)) ε :=
  (h.withState ψ hψ).sandwich _ _ _ _ (sandwichMap_eigenShared hψ hc)

theorem resourcePlus_eigenShared {X0 Y0 RA RB SA SB : Type} {η : RA × RB → ℂ}
    {φ : SA × SB → ℂ} {n m m' : ℕ} {P : ControlledNLQC X0 Y0 (X × A) (Y × B) (X × A) (Y × B)}
    (h : ResourcePlus P.resource η n φ m) {ψ : A × B → ℂ} (hψ : IsUnitVector ψ)
    (h' : ResourcePlus ψ η 0 φ m') : ResourcePlus (P.eigenShared ψ hψ).resource η n φ (m + m') :=
  resourcePlus_sandwich (resourcePlus_withState h hψ h') _ _ _ _ _ _ _ _

end Eigen

/-! ### Diagonal targets are controls -/

section Absorb

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X]
  [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- `X × A ≃ (X × A) × Unit`. -/
abbrev absorbEquiv (X A : Type) : X × A ≃ (X × A) × Unit := (Equiv.prodPUnit (X × A)).symm

/-- **Absorb the targets into the controls**: relabel `(X × A, Y × B)` as
`((X × A) × Unit, (Y × B) × Unit)`. -/
def absorb {X0 Y0 : Type} (P : ControlledNLQC X0 Y0 (X × A) (Y × B) (X × A) (Y × B)) :
    ControlledNLQC X0 Y0 ((X × A) × Unit) ((Y × B) × Unit) ((X × A) × Unit) ((Y × B) × Unit) :=
  P.localIso (permMat (absorbEquiv X A).symm) (permMat (absorbEquiv Y B).symm)
    (permMat (absorbEquiv X A)) (permMat (absorbEquiv Y B))
    (isIsometry_permMat _) (isIsometry_permMat _) (isIsometry_permMat _) (isIsometry_permMat _)

/-- **Release the targets from the controls** (inverse of `absorb`). -/
def unabsorb {X0 Y0 : Type}
    (P : ControlledNLQC X0 Y0 ((X × A) × Unit) ((Y × B) × Unit) ((X × A) × Unit)
      ((Y × B) × Unit)) : ControlledNLQC X0 Y0 (X × A) (Y × B) (X × A) (Y × B) :=
  P.localIso (permMat (absorbEquiv X A)) (permMat (absorbEquiv Y B))
    (permMat (absorbEquiv X A).symm) (permMat (absorbEquiv Y B).symm)
    (isIsometry_permMat _) (isIsometry_permMat _) (isIsometry_permMat _) (isIsometry_permMat _)

/-- The diagonal controlled family `diag_{(a,b)} d(x, a, y, b)`. -/
def diagFam (d : X × A → Y × B → ℂ) : X → Y → Matrix (A × B) (A × B) ℂ :=
  fun x y => Matrix.diagonal fun ab => d (x, ab.1) (y, ab.2)

theorem ctrlU_diagFam_eq (d : X × A → Y × B → ℂ) :
    ctrlU (diagFam d) = (permMat (absorbEquiv X A).symm ⊗ₖ permMat (absorbEquiv Y B).symm) *
      ctrlU (scalarFam d) * (permMat (absorbEquiv X A) ⊗ₖ permMat (absorbEquiv Y B)) := by
  ext ⟨⟨x, a⟩, ⟨y, b⟩⟩ ⟨⟨x', a'⟩, ⟨y', b'⟩⟩
  simp [permMat, ctrlU_apply, diagFam, scalarFam, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.diagonal_apply, ite_and]
  by_cases h1 : x = x' <;> by_cases h2 : a = a' <;> by_cases h3 : y = y' <;>
    by_cases h4 : b = b' <;> simp [h1, h2, h3, h4]

theorem ctrlU_scalarFam_eq (d : X × A → Y × B → ℂ) :
    ctrlU (scalarFam d) = (permMat (absorbEquiv X A) ⊗ₖ permMat (absorbEquiv Y B)) *
      ctrlU (diagFam d) * (permMat (absorbEquiv X A).symm ⊗ₖ permMat (absorbEquiv Y B).symm) := by
  ext ⟨⟨⟨x, a⟩, u⟩, ⟨⟨y, b⟩, w⟩⟩ ⟨⟨⟨x', a'⟩, u'⟩, ⟨⟨y', b'⟩, w'⟩⟩
  simp [permMat, ctrlU_apply, diagFam, scalarFam, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.diagonal_apply, ite_and]
  by_cases h1 : x = x' <;> by_cases h2 : a = a' <;> by_cases h3 : y = y' <;>
    by_cases h4 : b = b' <;> simp [h1, h2, h3, h4]

theorem _root_.NLQC.Core.ImplementsUnitary.absorb
    {P : ControlledNLQC Unit Unit (X × A) (Y × B) (X × A) (Y × B)} {d : X × A → Y × B → ℂ}
    {ε : ℝ} (h : ImplementsUnitary P (ctrlU (diagFam d)) ε) :
    ImplementsUnitary P.absorb (ctrlU (scalarFam d)) ε :=
  h.localIso _ _ _ _ (ctrlU_scalarFam_eq d)

theorem _root_.NLQC.Core.ImplementsUnitary.unabsorb
    {P : ControlledNLQC Unit Unit ((X × A) × Unit) ((Y × B) × Unit) ((X × A) × Unit)
      ((Y × B) × Unit)} {d : X × A → Y × B → ℂ} {ε : ℝ}
    (h : ImplementsUnitary P (ctrlU (scalarFam d)) ε) :
    ImplementsUnitary P.unabsorb (ctrlU (diagFam d)) ε :=
  h.localIso _ _ _ _ (ctrlU_diagFam_eq d)

end Absorb

/-! ### Local unitaries on the targets -/

section LocalTarget

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X]
  [DecidableEq Y] [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
theorem ctrlU_conj_eq (U : X → Y → Matrix (A × B) (A × B) ℂ) (VA : Matrix A A ℂ)
    (VB : Matrix B B ℂ) :
    ctrlU (fun x y => (VA ⊗ₖ VB) * U x y * (VAᴴ ⊗ₖ VBᴴ)) =
      (((1 : Matrix X X ℂ) ⊗ₖ VA) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ VB)) * ctrlU U *
        (((1 : Matrix X X ℂ) ⊗ₖ VAᴴ) ⊗ₖ ((1 : Matrix Y Y ℂ) ⊗ₖ VBᴴ)) := by
  ext ⟨⟨x, a⟩, ⟨y, b⟩⟩ ⟨⟨x', a'⟩, ⟨y', b'⟩⟩
  simp only [ctrlU_apply, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Matrix.conjTranspose_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and]

/-- **Local unitaries on the targets** (local-unitary invariance of the coherent classes):
`Cf-U` gives `Cf-((V_A ⊗ V_B) U (V_A ⊗ V_B)†)` with the same resource and error. -/
theorem _root_.NLQC.Core.ImplementsUnitary.conjTarget
    {P : ControlledNLQC Unit Unit (X × A) (Y × B) (X × A) (Y × B)}
    {U : X → Y → Matrix (A × B) (A × B) ℂ} {ε : ℝ} (h : ImplementsUnitary P (ctrlU U) ε)
    {VA : Matrix A A ℂ} {VB : Matrix B B ℂ} (hA : VAᴴ * VA = 1) (hA' : VA * VAᴴ = 1)
    (hB : VBᴴ * VB = 1) (hB' : VB * VBᴴ = 1) :
    ImplementsUnitary (P.localIso ((1 : Matrix X X ℂ) ⊗ₖ VAᴴ) ((1 : Matrix Y Y ℂ) ⊗ₖ VBᴴ)
      ((1 : Matrix X X ℂ) ⊗ₖ VA) ((1 : Matrix Y Y ℂ) ⊗ₖ VB)
      (isIsometry_one.kronecker (by rw [IsIsometry, conjTranspose_conjTranspose]; exact hA'))
      (isIsometry_one.kronecker (by rw [IsIsometry, conjTranspose_conjTranspose]; exact hB'))
      (isIsometry_one.kronecker hA) (isIsometry_one.kronecker hB))
      (ctrlU fun x y => (VA ⊗ₖ VB) * U x y * (VAᴴ ⊗ₖ VBᴴ)) ε :=
  h.localIso _ _ _ _ (ctrlU_conj_eq U VA VB)

omit [Fintype X] [Fintype Y] in
/-- The conjugated `Cf-U` is `Cf` of the conjugated unitary. -/
theorem cfU_conj_eq (f : X → Y → Bool) (U : Matrix (A × B) (A × B) ℂ) {VA : Matrix A A ℂ}
    {VB : Matrix B B ℂ} (hA' : VA * VAᴴ = 1) (hB' : VB * VBᴴ = 1) :
    (ctrlU fun x y => (VA ⊗ₖ VB) * (if f x y then U else 1) * (VAᴴ ⊗ₖ VBᴴ)) =
      cfU f ((VA ⊗ₖ VB) * U * (VAᴴ ⊗ₖ VBᴴ)) := by
  unfold cfU
  congr 1
  funext x y
  cases f x y
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_one, ← Matrix.mul_kronecker_mul, hA',
      hB', Matrix.one_kronecker_one]
  · simp

end LocalTarget

/-! ### `thm:tensorproduct` and `thm:powers` -/

section Tensor

variable {X Y A₁ B₁ A₂ B₂ : Type} [Fintype X] [Fintype Y] [Fintype A₁] [Fintype B₁]
  [Fintype A₂] [Fintype B₂] [DecidableEq X] [DecidableEq Y] [DecidableEq A₁] [DecidableEq B₁]
  [DecidableEq A₂] [DecidableEq B₂] [Inhabited X] [Inhabited Y]

/-- **`thm:tensorproduct`**: `Cf-U₁` and `Cf-U₂` (same `f`) run on copies of the controls. -/
def tensorCtrl (P : ControlledNLQC Unit Unit (X × A₁) (Y × B₁) (X × A₁) (Y × B₁))
    (Q : ControlledNLQC Unit Unit (X × A₂) (Y × B₂) (X × A₂) (Y × B₂)) :
    ControlledNLQC Unit Unit (X × (A₁ × A₂)) (Y × (B₁ × B₂)) (X × (A₁ × A₂)) (Y × (B₁ × B₂)) :=
  (parCtrl P Q).precomp (fun x => (x, x)) (fun y => (y, y)) default default

omit [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂] in
theorem pairKron_one : pairKron (1 : Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (1 : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) = 1 := by
  ext p q
  simp only [pairKron, Matrix.submatrix_apply, Matrix.one_kronecker_one, Matrix.one_apply,
    EmbeddingLike.apply_eq_iff_eq]

/-- **`thm:tensorproduct`**: `Cf-(U₁ ⊗ U₂)` with resource `η₁ ⊗ η₂`, errors add. -/
theorem _root_.NLQC.Core.ImplementsUnitary.tensorCtrl
    {P : ControlledNLQC Unit Unit (X × A₁) (Y × B₁) (X × A₁) (Y × B₁)}
    {Q : ControlledNLQC Unit Unit (X × A₂) (Y × B₂) (X × A₂) (Y × B₂)}
    {f : X → Y → Bool} {U₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} {U₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    {ε₁ ε₂ : ℝ} (h₁ : ImplementsUnitary P (cfU f U₁) ε₁) (h₂ : ImplementsUnitary Q (cfU f U₂) ε₂)
    (hU₁ : IsIsometry U₁) :
    ImplementsUnitary (tensorCtrl P Q) (cfU f (pairKron U₁ U₂)) (ε₁ + ε₂) := by
  have hU : ∀ x y, IsIsometry (if f x y then U₁ else 1) := fun x y => by
    split_ifs
    · exact hU₁
    · exact isIsometry_one
  refine ((h₁.parCtrl h₂ hU).precomp _ _ _ _).of_eq ?_
  unfold cfU
  congr 1
  funext x y
  cases f x y
  · simp [pairKron_one]
  · rfl

theorem resourcePlus_tensorCtrl {RA RB SA SB : Type} {η : RA × RB → ℂ} {φ : SA × SB → ℂ}
    {n m n' m' : ℕ} {P : ControlledNLQC Unit Unit (X × A₁) (Y × B₁) (X × A₁) (Y × B₁)}
    {Q : ControlledNLQC Unit Unit (X × A₂) (Y × B₂) (X × A₂) (Y × B₂)}
    (hP : ResourcePlus P.resource η n φ m) (hQ : ResourcePlus Q.resource η n' φ m') :
    ResourcePlus (tensorCtrl P Q).resource η (n + n') φ (m + m') :=
  resourcePlus_precomp (P := parCtrl P Q)
    (show ResourcePlus (parCtrl P Q).resource η (n + n') φ (m + m') from resourcePlus_par hP hQ)
    (fun x => (x, x)) (fun y => (y, y)) default default

end Tensor

section Powers

variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A] [DecidableEq X] [DecidableEq Y]
  [DecidableEq A] [Inhabited X] [Inhabited Y] [Inhabited A]

/-- An operator on Alice's target, `M ⊗ 1` on `A × Unit`. -/
abbrev aliceOp (M : Matrix A A ℂ) : Matrix (A × Unit) (A × Unit) ℂ := M ⊗ₖ 1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Inhabited X] [Inhabited Y]
  [Inhabited A] in
theorem conj_aliceOp_eq_diagFam (f : X → Y → Bool) {V : Matrix A A ℂ} (hV : Vᴴ * V = 1)
    (μ : A → ℂ) (x : X) (y : Y) :
    (Vᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        (if f x y then aliceOp (V * Matrix.diagonal μ * Vᴴ) else 1) *
        ((Vᴴ)ᴴ ⊗ₖ ((1 : Matrix Unit Unit ℂ))ᴴ) =
      diagFam (fun xa yb => if f xa.1 yb.1 then μ xa.2 else 1) x y := by
  rw [conjTranspose_conjTranspose, conjTranspose_one]
  rcases Bool.eq_false_or_eq_true (f x y) with hf | hf
  · simp only [hf, ↓reduceIte, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [show Vᴴ * (V * Matrix.diagonal μ * Vᴴ) * V = Matrix.diagonal μ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.mul_assoc, hV,
        Matrix.mul_one]]
    ext ⟨a, u⟩ ⟨a', u'⟩
    simp [diagFam, Matrix.diagonal_apply, kroneckerMap_apply, hf]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, Matrix.mul_one, ← Matrix.mul_kronecker_mul, hV,
      Matrix.one_kronecker_one]
    ext p q
    simp [diagFam, Matrix.one_apply, Matrix.diagonal_apply, hf]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Inhabited X] [Inhabited Y]
  [Inhabited A] in
theorem conj_diagFam_eq_aliceOp (f : X → Y → Bool) {V : Matrix A A ℂ} (hV' : V * Vᴴ = 1)
    (μ : A → ℂ) (x : X) (y : Y) :
    (V ⊗ₖ (1 : Matrix Unit Unit ℂ)) * diagFam (fun xa yb => if f xa.1 yb.1 then μ xa.2 else 1) x y *
        (Vᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      if f x y then aliceOp (V * Matrix.diagonal μ * Vᴴ) else 1 := by
  have hd : ∀ d : A → ℂ, diagFam (X := X) (Y := Y) (B := Unit)
      (fun xa yb => if f xa.1 yb.1 then d xa.2 else 1) x y =
        if f x y then Matrix.diagonal d ⊗ₖ (1 : Matrix Unit Unit ℂ) else 1 := fun d => by
    rcases Bool.eq_false_or_eq_true (f x y) with hf | hf <;> ext ⟨a, u⟩ ⟨a', u'⟩ <;>
      simp [diagFam, Matrix.diagonal_apply, kroneckerMap_apply, Matrix.one_apply, hf]
  rw [hd]
  cases f x y
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_one, ← Matrix.mul_kronecker_mul, hV',
      Matrix.one_kronecker_one]
  · simp only [↓reduceIte, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **`thm:powers`**: `Cf-U₁` and `Cf-U₂` for unitaries on Alice's target that are diagonal in a
common orthonormal basis (`U₁ = V D_μ V†`, `U₂ = V D_ν V†`) give `Cf-(U₁ U₂)`. Alice rotates to
the common eigenbasis, the eigenbasis label becomes a control (`absorb`), the two scalar families
are multiplied on copies of the controls (`scalarMul`) and the rotation is undone. -/
noncomputable def powersCtrl (P Q : ControlledNLQC Unit Unit (X × A) (Y × Unit) (X × A) (Y × Unit))
    {V : Matrix A A ℂ} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) :
    ControlledNLQC Unit Unit (X × A) (Y × Unit) (X × A) (Y × Unit) :=
  let rot := fun (R : ControlledNLQC Unit Unit (X × A) (Y × Unit) (X × A) (Y × Unit)) =>
    R.localIso ((1 : Matrix X X ℂ) ⊗ₖ (Vᴴ)ᴴ) ((1 : Matrix Y Y ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)ᴴ)
      ((1 : Matrix X X ℂ) ⊗ₖ Vᴴ) ((1 : Matrix Y Y ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))
      (isIsometry_one.kronecker (by rw [conjTranspose_conjTranspose]; exact hV))
      (isIsometry_one.kronecker (by rw [conjTranspose_one]; exact isIsometry_one))
      (isIsometry_one.kronecker (by rw [IsIsometry, conjTranspose_conjTranspose]; exact hV'))
      (isIsometry_one.kronecker isIsometry_one)
  (scalarMul (rot P).absorb (rot Q).absorb).unabsorb.localIso
    ((1 : Matrix X X ℂ) ⊗ₖ Vᴴ) ((1 : Matrix Y Y ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)ᴴ)
    ((1 : Matrix X X ℂ) ⊗ₖ V) ((1 : Matrix Y Y ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))
    (isIsometry_one.kronecker (by rw [IsIsometry, conjTranspose_conjTranspose]; exact hV'))
    (isIsometry_one.kronecker (by rw [conjTranspose_one]; exact isIsometry_one))
    (isIsometry_one.kronecker hV) (isIsometry_one.kronecker isIsometry_one)

theorem _root_.NLQC.Core.ImplementsUnitary.powersCtrl
    {P Q : ControlledNLQC Unit Unit (X × A) (Y × Unit) (X × A) (Y × Unit)} {f : X → Y → Bool}
    {V : Matrix A A ℂ} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) {μ ν : A → ℂ}
    (hμ : ∀ a, ‖μ a‖ = 1) {ε₁ ε₂ : ℝ}
    (h₁ : ImplementsUnitary P (cfU f (aliceOp (V * Matrix.diagonal μ * Vᴴ))) ε₁)
    (h₂ : ImplementsUnitary Q (cfU f (aliceOp (V * Matrix.diagonal ν * Vᴴ))) ε₂) :
    ImplementsUnitary (powersCtrl P Q hV hV')
      (cfU f (aliceOp ((V * Matrix.diagonal μ * Vᴴ) * (V * Matrix.diagonal ν * Vᴴ))))
      (ε₁ + ε₂) := by
  have hrot : ∀ {R : ControlledNLQC Unit Unit (X × A) (Y × Unit) (X × A) (Y × Unit)} {d : A → ℂ}
      {ε : ℝ}, ImplementsUnitary R (cfU f (aliceOp (V * Matrix.diagonal d * Vᴴ))) ε →
      ImplementsUnitary (R.localIso ((1 : Matrix X X ℂ) ⊗ₖ (Vᴴ)ᴴ)
        ((1 : Matrix Y Y ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)ᴴ) ((1 : Matrix X X ℂ) ⊗ₖ Vᴴ)
        ((1 : Matrix Y Y ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))
        (isIsometry_one.kronecker (by rw [conjTranspose_conjTranspose]; exact hV))
        (isIsometry_one.kronecker (by rw [conjTranspose_one]; exact isIsometry_one))
        (isIsometry_one.kronecker (by rw [IsIsometry, conjTranspose_conjTranspose]; exact hV'))
        (isIsometry_one.kronecker isIsometry_one))
        (ctrlU (diagFam fun xa yb => if f xa.1 yb.1 then d xa.2 else 1)) ε := fun {R d ε} h => by
    refine (h.conjTarget (VA := Vᴴ) (VB := 1) (by rw [conjTranspose_conjTranspose]; exact hV')
      (by rw [conjTranspose_conjTranspose]; exact hV) (by simp) (by simp)).of_eq ?_
    congr 1
    funext x y
    exact conj_aliceOp_eq_diagFam f hV d x y
  have hc : ∀ (xa : X × A) (yb : Y × Unit), ‖(if f xa.1 yb.1 then μ xa.2 else 1)‖ = 1 :=
    fun xa yb => by split_ifs <;> simp [hμ]
  have hm := ((hrot h₁).absorb.scalarMul (hrot h₂).absorb hc).unabsorb
  refine (hm.conjTarget (VA := V) (VB := 1) hV hV' (by simp) (by simp)).of_eq ?_
  unfold cfU
  congr 1
  funext x y
  have e : (fun (xa : X × A) (yb : Y × Unit) => (if f xa.1 yb.1 then μ xa.2 else 1) *
      (if f xa.1 yb.1 then ν xa.2 else 1)) =
      fun xa yb => if f xa.1 yb.1 then (fun a => μ a * ν a) xa.2 else 1 := by
    funext xa yb; split_ifs <;> simp
  rw [e, conjTranspose_one, conj_diagFam_eq_aliceOp f hV' (fun a => μ a * ν a) x y]
  congr 2
  rw [show V * Matrix.diagonal μ * Vᴴ * (V * Matrix.diagonal ν * Vᴴ) =
    V * (Matrix.diagonal μ * Matrix.diagonal ν) * Vᴴ by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul],
    Matrix.diagonal_mul_diagonal]

theorem resourcePlus_powersCtrl {RA RB SA SB : Type} {η : RA × RB → ℂ} {φ : SA × SB → ℂ}
    {n m n' m' : ℕ} {P Q : ControlledNLQC Unit Unit (X × A) (Y × Unit) (X × A) (Y × Unit)}
    {V : Matrix A A ℂ} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    (hP : ResourcePlus P.resource η n φ m) (hQ : ResourcePlus Q.resource η n' φ m') :
    ResourcePlus (powersCtrl P Q hV hV').resource η (n + n') φ (m + m') :=
  (hP.prod hQ).congr (Equiv.uniqueProd _ Unit) (Equiv.uniqueProd _ Unit) fun _ => one_mul _

end Powers

/-! ### Coherent control gives classical control (`remark:coherenttoincoherent`) -/

section ToControlled

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X]
  [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- A coherent protocol used with classical inputs: the encoders ignore them. -/
def liftInputs {X0 Y0 QA QB OA OB : Type} [Fintype QA] [Fintype QB] [Fintype OA] [Fintype OB]
    [DecidableEq QA] [DecidableEq QB] [DecidableEq OA] [DecidableEq OB]
    (P : ControlledNLQC Unit Unit QA QB OA OB) : ControlledNLQC X0 Y0 QA QB OA OB where
  RA := P.RA
  RB := P.RB
  KA := P.KA
  KB := P.KB
  MA := P.MA
  MB := P.MB
  EA := P.EA
  EB := P.EB
  resource := P.resource
  resource_unit := P.resource_unit
  encA _ := P.encA ()
  encB _ := P.encB ()
  decA _ _ := P.decA () ()
  decB _ _ := P.decB () ()
  encA_isometry _ := P.encA_isometry ()
  encB_isometry _ := P.encB_isometry ()
  decA_isometry _ _ := P.decA_isometry () ()
  decB_isometry _ _ := P.decB_isometry () ()

/-- `|a⟩ ↦ |x, a⟩`: record the classical input as a quantum control. -/
def recordMat (x : X) : Matrix (X × A) A ℂ :=
  Matrix.of fun p a => if p.1 = x ∧ p.2 = a then 1 else 0

/-- `|x', a⟩ ↦ |a⟩ ⊗ |x'⟩_E`: discard the control. -/
def dropCtrlMat (X A : Type) [DecidableEq X] [DecidableEq A] : Matrix (A × X) (X × A) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

theorem isIsometry_recordMat (x : X) : IsIsometry (recordMat (A := A) x) := by
  ext a a'
  simp only [recordMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_one, star_zero]
  by_cases h : a = a' <;> simp [h, ite_and, eq_comm]

theorem isIsometry_dropCtrlMat : IsIsometry (dropCtrlMat X A) := by
  ext ⟨x, a⟩ ⟨x', a'⟩
  simp only [dropCtrlMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_one, star_zero]
  by_cases h1 : x = x' <;> by_cases h2 : a = a' <;> simp [h1, h2, ite_and] <;> grind

/-- **The classically controlled protocol of a coherent one**: the classical inputs are
recorded as basis states of the control registers and discarded at the end. Same resource. -/
def toControlled (P : ControlledNLQC Unit Unit (X × A) (Y × B) (X × A) (Y × B)) :
    ControlledNLQC X Y A B A B :=
  ((liftInputs P).pre (fun x => recordMat x) (fun y => recordMat y) isIsometry_recordMat
    isIsometry_recordMat).post (fun _ _ => dropCtrlMat X A) (fun _ _ => dropCtrlMat Y B)
    (fun _ _ => isIsometry_dropCtrlMat) (fun _ _ => isIsometry_dropCtrlMat)

theorem toControlled_resource (P : ControlledNLQC Unit Unit (X × A) (Y × B) (X × A) (Y × B)) :
    (toControlled P).resource = P.resource := rfl

theorem channel_toControlled (P : ControlledNLQC Unit Unit (X × A) (Y × B) (X × A) (Y × B))
    (x : X) (y : Y) :
    (toControlled P).channel x y = (kronMap (channelOf (dropCtrlMat X A))
      (channelOf (dropCtrlMat Y B))).comp ((P.channel () ()).comp
        (adConj (recordMat x ⊗ₖ recordMat y))) := by
  rw [toControlled, channel_post, channel_pre]
  rfl

theorem toControlled_target (U : X → Y → Matrix (A × B) (A × B) ℂ) (x : X) (y : Y) :
    (kronMap (channelOf (dropCtrlMat X A)) (channelOf (dropCtrlMat Y B))).comp
      ((adConj (ctrlU U)).comp (adConj (recordMat x ⊗ₖ recordMat y))) = adConj (U x y) := by
  rw [adConj_comp_adConj, kronMap_channelOf, channelOf_comp_adConj]
  refine channelOf_eq_adConj_of (v := fun e : X × Y => if e = (x, y) then 1 else 0)
    (by simp) ?_
  rintro ⟨a, b⟩ ⟨x', y'⟩ ⟨a', b'⟩
  simp only [stineKron, dropCtrlMat, recordMat, ctrlU, Matrix.mul_apply, Matrix.submatrix_apply,
    kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_and, mul_ite, ite_mul,
    one_mul, mul_one, zero_mul, mul_zero, id, Equiv.prodProdProdComm_symm,
    Equiv.prodProdProdComm_apply, Prod.mk.injEq]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **`remark:coherenttoincoherent`**: an `ε`-implementation of `Cf-U` gives a classically
controlled protocol implementing `U^{f(x,y)}` on `(A', B')` with error `ε`, same resource. -/
theorem _root_.NLQC.Core.ImplementsUnitary.toControlled
    {P : ControlledNLQC Unit Unit (X × A) (Y × B) (X × A) (Y × B)} {f : X → Y → Bool}
    {U : Matrix (A × B) (A × B) ℂ} {ε : ℝ} (h : ImplementsUnitary P (cfU f U) ε) :
    ImplementsControlled (toControlled P) f (fun b => adConj (if b then U else 1)) ε := by
  intro x y
  rw [channel_toControlled]
  have e := toControlled_target (fun x y => if f x y then U else 1) x y
  show diamondError _ (adConj (if f x y then U else 1)) ≤ ε
  rw [← e]
  refine (diamondError_channel_comp_le ((isChannel_channelOf isIsometry_dropCtrlMat).kronMap
    (isChannel_channelOf isIsometry_dropCtrlMat)) _ _).trans ?_
  exact (diamondError_comp_channel_le (isChannel_adConj
    ((isIsometry_recordMat x).kronecker (isIsometry_recordMat y))) _ _).trans h

end ToControlled

end ControlledNLQC

end NLQC.Core
