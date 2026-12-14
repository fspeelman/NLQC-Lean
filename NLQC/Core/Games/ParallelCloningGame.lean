module

public import NLQC.Core.Games.QuantumCloningGame
public import NLQC.Core.Protocols.ParallelBB84Game
public import NLQC.Math.PauliString

@[expose] public section

/-!
# Parallel repetition of the two-party quantum cloning game
-/

namespace NLQC.Core.CloningGame

open Matrix NLQC NLQC.Math NLQC.Core.DecoderScore
open scoped ComplexOrder Kronecker

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m : ℕ}

/-! ### Rounds and core operators -/

section Core

set_option linter.dupNamespace false in
variable (Q m) in
/-- The output-and-referee registers `((A_out × B_out) × R)` of `m` rounds. -/
abbrev Core : Type := ((Fin m → Q) × (Fin m → Q)) × (Fin m → Q)

variable (Q m) in
/-- Regrouping the registers round by round: `((A, B), R) ≃ Fin m → ((A_i, B_i), R_i)`. -/
def siteEquiv : Core Q m ≃ (Fin m → (Q × Q) × Q) where
  toFun c i := ((c.1.1 i, c.1.2 i), c.2 i)
  invFun ω := ((fun i => (ω i).1.1, fun i => (ω i).1.2), fun i => (ω i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The tensor product `⊗_i M_i` of one operator per round, on the core registers. -/
def coreOp (M : Fin m → Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ) : Matrix (Core Q m) (Core Q m) ℂ :=
  (NLQC.Math.piKron M).submatrix (siteEquiv Q m) (siteEquiv Q m)

omit [Fintype Q] [DecidableEq Q] in
theorem coreOp_apply (M : Fin m → Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ) (c c' : Core Q m) :
    coreOp M c c' = ∏ i, M i ((c.1.1 i, c.1.2 i), c.2 i) ((c'.1.1 i, c'.1.2 i), c'.2 i) := rfl

omit [DecidableEq Q] in
theorem coreOp_mul (M N : Fin m → Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ) :
    coreOp M * coreOp N = coreOp fun i => M i * N i := by
  rw [coreOp, coreOp, submatrix_mul_equiv, NLQC.Math.piKron_mul]
  rfl

omit [Fintype Q] [DecidableEq Q] in
theorem coreOp_conjTranspose (M : Fin m → Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ) :
    (coreOp M)ᴴ = coreOp fun i => (M i)ᴴ := by
  rw [coreOp, conjTranspose_submatrix, NLQC.Math.conjTranspose_piKron]
  rfl

omit [Fintype Q] in
theorem coreOp_one : coreOp (fun _ : Fin m => (1 : Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ)) = 1 := by
  rw [coreOp, NLQC.Math.piKron_one, submatrix_one_equiv]

omit [Fintype Q] [DecidableEq Q] in
theorem coreOp_smul (c : Fin m → ℂ) (M : Fin m → Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ) :
    coreOp (fun i => c i • M i) = (∏ i, c i) • coreOp M := by
  rw [coreOp, NLQC.Math.piKron_smul]
  rfl

omit [Fintype Q] [DecidableEq Q] in
/-- A tensor product of projectors is a projector. -/
theorem coreOp_isHermitian {M : Fin m → Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ}
    (hM : ∀ i, (M i)ᴴ = M i) : (coreOp M)ᴴ = coreOp M := by
  rw [coreOp_conjTranspose]
  simp only [hM]

omit [DecidableEq Q] in
theorem coreOp_mul_self {M : Fin m → Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ}
    (hM : ∀ i, M i * M i = M i) : coreOp M * coreOp M = coreOp M := by
  rw [coreOp_mul]
  simp only [hM]

theorem isEffect_coreOp {M : Fin m → Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ}
    (hMh : ∀ i, (M i)ᴴ = M i) (hM : ∀ i, M i * M i = M i) : IsEffect (coreOp M) :=
  isEffect_of_projection (coreOp_isHermitian hMh) (coreOp_mul_self hM)

variable [Nonempty Q]

/-- The test of round `i`: `Π_{z_i}` if it passes (`a_i = false`), `1 - Π_{z_i}` if it fails. -/
noncomputable def siteTest (z a : Bool) : Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ :=
  if a then 1 - targetProj Q z else targetProj Q z

omit [Nonempty Q] in
theorem targetProj_isHermitian (z : Bool) : (targetProj Q z)ᴴ = targetProj Q z := by
  cases z
  · exact projA_isHermitian
  · exact projB_isHermitian

theorem targetProj_mul_self (z : Bool) : targetProj Q z * targetProj Q z = targetProj Q z := by
  cases z
  · exact projA_mul_self
  · exact projB_mul_self

omit [Nonempty Q] in
theorem siteTest_isHermitian (z a : Bool) : (siteTest (Q := Q) z a)ᴴ = siteTest z a := by
  cases a
  · exact targetProj_isHermitian z
  · simp [siteTest, conjTranspose_sub, targetProj_isHermitian]

theorem siteTest_mul_self (z a : Bool) : siteTest (Q := Q) z a * siteTest z a = siteTest z a := by
  cases a
  · exact targetProj_mul_self z
  · simp only [siteTest, ite_true, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, targetProj_mul_self]
    abel

/-- **The acceptance projector** of the `m` rounds for the target string `z` and failure pattern
`a`: `⊗_i siteTest z_i a_i`. -/
noncomputable def testCore (z a : Fin m → Bool) : Matrix (Core Q m) (Core Q m) ℂ :=
  coreOp fun i => siteTest (z i) (a i)

/-- `⊗_{i ∈ S} Φ⁺_{A_i R_i} ⊗ 1`: Alice holds the maximally entangled state on the rounds `S`. -/
noncomputable def aliceCore (S : Finset (Fin m)) : Matrix (Core Q m) (Core Q m) ℂ :=
  coreOp fun i => if i ∈ S then projA Q else 1

/-- `⊗_{i ∈ S} Φ⁺_{B_i R_i} ⊗ 1`: Bob holds the maximally entangled state on the rounds `S`. -/
noncomputable def bobCore (S : Finset (Fin m)) : Matrix (Core Q m) (Core Q m) ℂ :=
  coreOp fun i => if i ∈ S then projB Q else 1

theorem isEffect_testCore (z a : Fin m → Bool) : IsEffect (testCore (Q := Q) z a) :=
  isEffect_coreOp (fun _ => siteTest_isHermitian _ _) fun _ => siteTest_mul_self _ _

omit [Nonempty Q] in
theorem aliceCore_isHermitian (S : Finset (Fin m)) : (aliceCore (Q := Q) S)ᴴ = aliceCore S :=
  coreOp_isHermitian fun _ => by split_ifs <;> simp [projA_isHermitian.eq]

omit [Nonempty Q] in
theorem bobCore_isHermitian (S : Finset (Fin m)) : (bobCore (Q := Q) S)ᴴ = bobCore S :=
  coreOp_isHermitian fun _ => by split_ifs <;> simp [projB_isHermitian.eq]

theorem aliceCore_mul_self (S : Finset (Fin m)) :
    aliceCore (Q := Q) S * aliceCore S = aliceCore S :=
  coreOp_mul_self fun _ => by split_ifs <;> simp [projA_mul_self]

theorem bobCore_mul_self (S : Finset (Fin m)) : bobCore (Q := Q) S * bobCore S = bobCore S :=
  coreOp_mul_self fun _ => by split_ifs <;> simp [projB_mul_self]

/-- **Domination by Alice's rounds**: if Alice is the target and the test passes on every round of
`S`, then `testCore z a · aliceCore S = testCore z a`. -/
theorem testCore_mul_aliceCore {z a : Fin m → Bool} {S : Finset (Fin m)}
    (hS : ∀ i ∈ S, z i = false ∧ a i = false) :
    testCore (Q := Q) z a * aliceCore S = testCore z a := by
  rw [testCore, aliceCore, coreOp_mul]
  congr 1
  funext i
  by_cases hi : i ∈ S
  · obtain ⟨hz, ha⟩ := hS i hi
    simp [hi, hz, ha, siteTest, projA_mul_self]
  · simp [hi]

/-- **Domination by Bob's rounds**. -/
theorem testCore_mul_bobCore {z a : Fin m → Bool} {S : Finset (Fin m)}
    (hS : ∀ i ∈ S, z i = true ∧ a i = false) :
    testCore (Q := Q) z a * bobCore S = testCore z a := by
  rw [testCore, bobCore, coreOp_mul]
  congr 1
  funext i
  by_cases hi : i ∈ S
  · obtain ⟨hz, ha⟩ := hS i hi
    simp [hi, hz, ha, siteTest, projB_mul_self]
  · simp [hi]

/-- `(Π_A^S Π_B^S)† (Π_A^S Π_B^S) = d^{-2|S|} Π_B^S`. -/
theorem gram_aliceCore_mul_bobCore (S : Finset (Fin m)) :
    (aliceCore (Q := Q) S * bobCore S)ᴴ * (aliceCore S * bobCore S) =
      (((Fintype.card Q : ℝ)⁻¹ ^ 2) ^ S.card : ℝ) • bobCore S := by
  rw [aliceCore, bobCore, coreOp_mul, coreOp_conjTranspose, coreOp_mul]
  have h : ∀ i, ((if i ∈ S then projA Q else 1) * (if i ∈ S then projB Q else 1))ᴴ *
      ((if i ∈ S then projA Q else 1) * (if i ∈ S then projB Q else 1)) =
      (if i ∈ S then (((Fintype.card Q : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) else 1) •
        (if i ∈ S then projB Q else 1) := fun i => by
    split_ifs
    · rw [gram_projA_mul_projB, Complex.coe_smul]
    · simp
  simp only [h]
  rw [coreOp_smul, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ← Complex.ofReal_pow,
    Complex.coe_smul]

/-- `(Π_B^S Π_A^S)† (Π_B^S Π_A^S) = d^{-2|S|} Π_A^S`. -/
theorem gram_bobCore_mul_aliceCore (S : Finset (Fin m)) :
    (bobCore (Q := Q) S * aliceCore S)ᴴ * (bobCore S * aliceCore S) =
      (((Fintype.card Q : ℝ)⁻¹ ^ 2) ^ S.card : ℝ) • aliceCore S := by
  rw [aliceCore, bobCore, coreOp_mul, coreOp_conjTranspose, coreOp_mul]
  have h : ∀ i, ((if i ∈ S then projB Q else 1) * (if i ∈ S then projA Q else 1))ᴴ *
      ((if i ∈ S then projB Q else 1) * (if i ∈ S then projA Q else 1)) =
      (if i ∈ S then (((Fintype.card Q : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) else 1) •
        (if i ∈ S then projA Q else 1) := fun i => by
    split_ifs
    · rw [gram_projB_mul_projA, Complex.coe_smul]
    · simp
  simp only [h]
  rw [coreOp_smul, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ← Complex.ofReal_pow,
    Complex.coe_smul]

/-! ### Locality of the round projectors -/

/-- `K` acts trivially on Bob's output registers:
`K((a,b),r)((a',b'),r') = δ_{bb'} F((a,r),(a',r'))`. -/
def IsBobDiag (K : Matrix (Core Q m) (Core Q m) ℂ) : Prop :=
  ∃ F : Matrix ((Fin m → Q) × (Fin m → Q)) ((Fin m → Q) × (Fin m → Q)) ℂ,
    ∀ a b r a' b' r', K ((a, b), r) ((a', b'), r') = if b = b' then F (a, r) (a', r') else 0

/-- `K` acts trivially on Alice's output registers. -/
def IsAliceDiag (K : Matrix (Core Q m) (Core Q m) ℂ) : Prop :=
  ∃ F : Matrix ((Fin m → Q) × (Fin m → Q)) ((Fin m → Q) × (Fin m → Q)) ℂ,
    ∀ a b r a' b' r', K ((a, b), r) ((a', b'), r') = if a = a' then F (b, r) (b', r') else 0

omit [Fintype Q] [DecidableEq Q] in
theorem prod_ite_eq_one_zero {α : Type} [DecidableEq α] (b b' : Fin m → α) :
    ∏ i, (if b i = b' i then (1 : ℂ) else 0) = if b = b' then 1 else 0 := by
  by_cases h : b = b'
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])

omit [Nonempty Q] in
theorem isBobDiag_aliceCore (S : Finset (Fin m)) : IsBobDiag (aliceCore (Q := Q) S) := by
  refine ⟨of fun p p' => ∏ i, if i ∈ S then
      (if p.1 i = p.2 i ∧ p'.1 i = p'.2 i then (Fintype.card Q : ℂ)⁻¹ else 0)
    else (if p.1 i = p'.1 i ∧ p.2 i = p'.2 i then 1 else 0), fun a b r a' b' r' => ?_⟩
  have hsite : ∀ i, (if i ∈ S then projA Q else 1) ((a i, b i), r i) ((a' i, b' i), r' i) =
      (if b i = b' i then (1 : ℂ) else 0) * (if i ∈ S then
        (if a i = r i ∧ a' i = r' i then (Fintype.card Q : ℂ)⁻¹ else 0)
        else (if a i = a' i ∧ r i = r' i then 1 else 0)) := fun i => by
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, projA, of_apply]
      split_ifs <;> simp_all
    · simp only [hi, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
  rw [aliceCore, coreOp_apply]
  simp only [hsite, Finset.prod_mul_distrib, prod_ite_eq_one_zero, of_apply]
  split_ifs <;> simp

omit [Nonempty Q] in
theorem isAliceDiag_bobCore (S : Finset (Fin m)) : IsAliceDiag (bobCore (Q := Q) S) := by
  refine ⟨of fun p p' => ∏ i, if i ∈ S then
      (if p.1 i = p.2 i ∧ p'.1 i = p'.2 i then (Fintype.card Q : ℂ)⁻¹ else 0)
    else (if p.1 i = p'.1 i ∧ p.2 i = p'.2 i then 1 else 0), fun a b r a' b' r' => ?_⟩
  have hsite : ∀ i, (if i ∈ S then projB Q else 1) ((a i, b i), r i) ((a' i, b' i), r' i) =
      (if a i = a' i then (1 : ℂ) else 0) * (if i ∈ S then
        (if b i = r i ∧ b' i = r' i then (Fintype.card Q : ℂ)⁻¹ else 0)
        else (if b i = b' i ∧ r i = r' i then 1 else 0)) := fun i => by
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, projB, of_apply]
      split_ifs <;> simp_all
    · simp only [hi, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
  rw [bobCore, coreOp_apply]
  simp only [hsite, Finset.prod_mul_distrib, prod_ite_eq_one_zero, of_apply]
  split_ifs <;> simp

end Core

/-! ### Laboratories with environments -/

section Lab

variable {EA EB : Type} [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]

variable (Q m EA EB) in
/-- The registers after the first stage: Alice's laboratory `A_out × E_A`, Bob's `B_out × E_B` and
the referee's `R`. -/
abbrev Lab : Type := (((Fin m → Q) × EA) × ((Fin m → Q) × EB)) × (Fin m → Q)

variable (Q m EA EB) in
/-- Regrouping the laboratories into the core registers and the environments. -/
def labEquiv : Lab Q m EA EB ≃ Core Q m × (EA × EB) where
  toFun g := (((g.1.1.1, g.1.2.1), g.2), (g.1.1.2, g.1.2.2))
  invFun p := (((p.1.1.1, p.2.1), (p.1.1.2, p.2.2)), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **A core operator on the laboratories**, `K ⊗ 1_{E_A × E_B}`. -/
def liftE (K : Matrix (Core Q m) (Core Q m) ℂ) : Matrix (Lab Q m EA EB) (Lab Q m EA EB) ℂ :=
  (K ⊗ₖ (1 : Matrix (EA × EB) (EA × EB) ℂ)).submatrix (labEquiv Q m EA EB) (labEquiv Q m EA EB)

omit [Fintype Q] [DecidableEq Q] [Fintype EA] [Fintype EB] in
theorem liftE_apply (K : Matrix (Core Q m) (Core Q m) ℂ) (g g' : Lab Q m EA EB) :
    liftE K g g' = if g.1.1.2 = g'.1.1.2 ∧ g.1.2.2 = g'.1.2.2 then
      K ((g.1.1.1, g.1.2.1), g.2) ((g'.1.1.1, g'.1.2.1), g'.2) else 0 := by
  simp only [liftE, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, labEquiv,
    Equiv.coe_fn_mk, Prod.mk.injEq]
  split_ifs <;> simp

omit [DecidableEq Q] in
theorem liftE_mul (K K' : Matrix (Core Q m) (Core Q m) ℂ) :
    liftE (EA := EA) (EB := EB) K * liftE K' = liftE (K * K') := by
  rw [liftE, liftE, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]
  rfl

omit [Fintype Q] [DecidableEq Q] [Fintype EA] [Fintype EB] in
theorem liftE_conjTranspose (K : Matrix (Core Q m) (Core Q m) ℂ) :
    (liftE (EA := EA) (EB := EB) K)ᴴ = liftE Kᴴ := by
  rw [liftE, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]
  rfl

omit [Fintype Q] [Fintype EA] [Fintype EB] in
theorem liftE_one : liftE (EA := EA) (EB := EB) (1 : Matrix (Core Q m) (Core Q m) ℂ) = 1 := by
  rw [liftE, one_kronecker_one, submatrix_one_equiv]

omit [Fintype Q] [DecidableEq Q] [Fintype EA] [Fintype EB] in
theorem liftE_smul (c : ℝ) (K : Matrix (Core Q m) (Core Q m) ℂ) :
    liftE (EA := EA) (EB := EB) (c • K) = c • liftE K := by
  rw [liftE, smul_kronecker]
  rfl

/-- Alice's first-stage unitary `(U ⊗ 1_{B lab}) ⊗ 1_R`. -/
def aliceOp (U : Matrix ((Fin m → Q) × EA) ((Fin m → Q) × EA) ℂ) :
    Matrix (Lab Q m EA EB) (Lab Q m EA EB) ℂ :=
  (U ⊗ₖ (1 : Matrix ((Fin m → Q) × EB) ((Fin m → Q) × EB) ℂ)) ⊗ₖ
    (1 : Matrix (Fin m → Q) (Fin m → Q) ℂ)

/-- Bob's first-stage unitary `(1_{A lab} ⊗ V) ⊗ 1_R`. -/
def bobOp (V : Matrix ((Fin m → Q) × EB) ((Fin m → Q) × EB) ℂ) :
    Matrix (Lab Q m EA EB) (Lab Q m EA EB) ℂ :=
  ((1 : Matrix ((Fin m → Q) × EA) ((Fin m → Q) × EA) ℂ) ⊗ₖ V) ⊗ₖ
    (1 : Matrix (Fin m → Q) (Fin m → Q) ℂ)

variable (Q m EA EB) in
/-- Regrouping with Bob's laboratory last. -/
def bobLastEquiv : Lab Q m EA EB ≃ (((Fin m → Q) × EA) × (Fin m → Q)) × ((Fin m → Q) × EB) where
  toFun g := ((g.1.1, g.2), g.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (Q m EA EB) in
/-- Regrouping with Alice's laboratory last. -/
def aliceLastEquiv : Lab Q m EA EB ≃ (((Fin m → Q) × EB) × (Fin m → Q)) × ((Fin m → Q) × EA) where
  toFun g := ((g.1.2, g.2), g.1.1)
  invFun p := ((p.2, p.1.1), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype Q] [Fintype EA] [Fintype EB] [DecidableEq EB] in
theorem bobOp_eq_submatrix (V : Matrix ((Fin m → Q) × EB) ((Fin m → Q) × EB) ℂ) :
    bobOp (EA := EA) V = ((1 : Matrix (((Fin m → Q) × EA) × (Fin m → Q))
      (((Fin m → Q) × EA) × (Fin m → Q)) ℂ) ⊗ₖ V).submatrix (bobLastEquiv Q m EA EB)
        (bobLastEquiv Q m EA EB) := by
  ext ⟨⟨⟨a, ea⟩, ⟨b, eb⟩⟩, r⟩ ⟨⟨⟨a', ea'⟩, ⟨b', eb'⟩⟩, r'⟩
  simp only [bobOp, kroneckerMap_apply, submatrix_apply, bobLastEquiv, Equiv.coe_fn_mk,
    Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

omit [Fintype Q] [Fintype EA] [Fintype EB] [DecidableEq EA] in
theorem aliceOp_eq_submatrix (U : Matrix ((Fin m → Q) × EA) ((Fin m → Q) × EA) ℂ) :
    aliceOp (EB := EB) U = ((1 : Matrix (((Fin m → Q) × EB) × (Fin m → Q))
      (((Fin m → Q) × EB) × (Fin m → Q)) ℂ) ⊗ₖ U).submatrix (aliceLastEquiv Q m EA EB)
        (aliceLastEquiv Q m EA EB) := by
  ext ⟨⟨⟨a, ea⟩, ⟨b, eb⟩⟩, r⟩ ⟨⟨⟨a', ea'⟩, ⟨b', eb'⟩⟩, r'⟩
  simp only [aliceOp, kroneckerMap_apply, submatrix_apply, aliceLastEquiv, Equiv.coe_fn_mk,
    Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

omit [Fintype Q] [Fintype EA] [Fintype EB] in
theorem liftE_eq_submatrix_of_isBobDiag {K : Matrix (Core Q m) (Core Q m) ℂ}
    {F : Matrix ((Fin m → Q) × (Fin m → Q)) ((Fin m → Q) × (Fin m → Q)) ℂ}
    (hF : ∀ a b r a' b' r',
      K ((a, b), r) ((a', b'), r') = if b = b' then F (a, r) (a', r') else 0) :
    liftE (EA := EA) (EB := EB) K = ((of fun p p' : ((Fin m → Q) × EA) × (Fin m → Q) =>
      if p.1.2 = p'.1.2 then F (p.1.1, p.2) (p'.1.1, p'.2) else 0) ⊗ₖ
        (1 : Matrix ((Fin m → Q) × EB) ((Fin m → Q) × EB) ℂ)).submatrix
      (bobLastEquiv Q m EA EB) (bobLastEquiv Q m EA EB) := by
  ext ⟨⟨⟨a, ea⟩, ⟨b, eb⟩⟩, r⟩ ⟨⟨⟨a', ea'⟩, ⟨b', eb'⟩⟩, r'⟩
  simp only [liftE_apply, hF, kroneckerMap_apply, submatrix_apply, bobLastEquiv, Equiv.coe_fn_mk,
    Matrix.one_apply, Prod.mk.injEq, of_apply]
  split_ifs <;> simp_all

omit [Fintype Q] [Fintype EA] [Fintype EB] in
theorem liftE_eq_submatrix_of_isAliceDiag {K : Matrix (Core Q m) (Core Q m) ℂ}
    {F : Matrix ((Fin m → Q) × (Fin m → Q)) ((Fin m → Q) × (Fin m → Q)) ℂ}
    (hF : ∀ a b r a' b' r',
      K ((a, b), r) ((a', b'), r') = if a = a' then F (b, r) (b', r') else 0) :
    liftE (EA := EA) (EB := EB) K = ((of fun p p' : ((Fin m → Q) × EB) × (Fin m → Q) =>
      if p.1.2 = p'.1.2 then F (p.1.1, p.2) (p'.1.1, p'.2) else 0) ⊗ₖ
        (1 : Matrix ((Fin m → Q) × EA) ((Fin m → Q) × EA) ℂ)).submatrix
      (aliceLastEquiv Q m EA EB) (aliceLastEquiv Q m EA EB) := by
  ext ⟨⟨⟨a, ea⟩, ⟨b, eb⟩⟩, r⟩ ⟨⟨⟨a', ea'⟩, ⟨b', eb'⟩⟩, r'⟩
  simp only [liftE_apply, hF, kroneckerMap_apply, submatrix_apply, aliceLastEquiv,
    Equiv.coe_fn_mk, Matrix.one_apply, Prod.mk.injEq, of_apply]
  split_ifs <;> simp_all

/-- **Locality**: an operator acting trivially on Bob's outputs commutes with Bob's unitaries. -/
theorem liftE_mul_bobOp {K : Matrix (Core Q m) (Core Q m) ℂ} (hK : IsBobDiag K)
    (V : Matrix ((Fin m → Q) × EB) ((Fin m → Q) × EB) ℂ) :
    liftE K * bobOp (EA := EA) V = bobOp V * liftE K := by
  obtain ⟨F, hF⟩ := hK
  rw [liftE_eq_submatrix_of_isBobDiag hF, bobOp_eq_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

/-- **Locality**: an operator acting trivially on Alice's outputs commutes with her unitaries. -/
theorem liftE_mul_aliceOp {K : Matrix (Core Q m) (Core Q m) ℂ} (hK : IsAliceDiag K)
    (U : Matrix ((Fin m → Q) × EA) ((Fin m → Q) × EA) ℂ) :
    liftE K * aliceOp (EB := EB) U = aliceOp U * liftE K := by
  obtain ⟨F, hF⟩ := hK
  rw [liftE_eq_submatrix_of_isAliceDiag hF, aliceOp_eq_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

omit [Fintype Q] [DecidableEq Q] [Fintype EA] [Fintype EB] in
theorem liftE_sub (K K' : Matrix (Core Q m) (Core Q m) ℂ) :
    liftE (EA := EA) (EB := EB) (K - K') = liftE K - liftE K' := by
  ext g g'
  simp only [liftE_apply, Matrix.sub_apply]
  split_ifs <;> simp

omit [Fintype Q] [DecidableEq Q] [Fintype EA] [Fintype EB] in
theorem liftE_sum {ι : Type} (s : Finset ι) (K : ι → Matrix (Core Q m) (Core Q m) ℂ) :
    liftE (EA := EA) (EB := EB) (∑ i ∈ s, K i) = ∑ i ∈ s, liftE (K i) := by
  ext g g'
  simp only [liftE_apply, Matrix.sum_apply]
  split_ifs <;> simp

omit [Fintype Q] [DecidableEq Q] [Fintype EA] [Fintype EB] in
theorem liftE_posSemidef {K : Matrix (Core Q m) (Core Q m) ℂ} (hK : K.PosSemidef) :
    (liftE (EA := EA) (EB := EB) K).PosSemidef :=
  (hK.kronecker PosSemidef.one).submatrix _

omit [Fintype Q] [Fintype EA] [Fintype EB] in
theorem isEffect_liftE {K : Matrix (Core Q m) (Core Q m) ℂ} (hK : IsEffect K) :
    IsEffect (liftE (EA := EA) (EB := EB) K) := by
  refine ⟨liftE_posSemidef hK.1, ?_⟩
  rw [← liftE_one, ← liftE_sub]
  exact liftE_posSemidef hK.2

theorem aliceOp_mul_bobOp (U : Matrix ((Fin m → Q) × EA) ((Fin m → Q) × EA) ℂ)
    (V : Matrix ((Fin m → Q) × EB) ((Fin m → Q) × EB) ℂ) :
    aliceOp U * bobOp V = bobOp V * aliceOp U := by
  rw [aliceOp, bobOp, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

omit [Fintype Q] [Fintype EA] [Fintype EB] [DecidableEq EA] in
theorem aliceOp_conjTranspose (U : Matrix ((Fin m → Q) × EA) ((Fin m → Q) × EA) ℂ) :
    (aliceOp (EB := EB) U)ᴴ = aliceOp Uᴴ := by
  simp only [aliceOp, conjTranspose_kronecker, conjTranspose_one]

omit [Fintype Q] [Fintype EA] [Fintype EB] [DecidableEq EB] in
theorem bobOp_conjTranspose (V : Matrix ((Fin m → Q) × EB) ((Fin m → Q) × EB) ℂ) :
    (bobOp (EA := EA) V)ᴴ = bobOp Vᴴ := by
  simp only [bobOp, conjTranspose_kronecker, conjTranspose_one]

theorem bobOp_conjTranspose_mul_self {V : Matrix ((Fin m → Q) × EB) ((Fin m → Q) × EB) ℂ}
    (hV : V ∈ unitaryGroup ((Fin m → Q) × EB) ℂ) : (bobOp (EA := EA) V)ᴴ * bobOp V = 1 := by
  rw [bobOp_conjTranspose, bobOp, bobOp, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.one_mul, show Vᴴ * V = 1 from (mem_unitaryGroup_iff'.mp hV), one_kronecker_one,
    one_kronecker_one]

theorem aliceOp_conjTranspose_mul_self {U : Matrix ((Fin m → Q) × EA) ((Fin m → Q) × EA) ℂ}
    (hU : U ∈ unitaryGroup ((Fin m → Q) × EA) ℂ) : (aliceOp (EB := EB) U)ᴴ * aliceOp U = 1 := by
  rw [aliceOp_conjTranspose, aliceOp, aliceOp, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul, show Uᴴ * U = 1 from (mem_unitaryGroup_iff'.mp hU),
    one_kronecker_one, one_kronecker_one]

/-- **Bob's unitary drops out** of the Heisenberg-picture test of an operator acting trivially on
Bob's outputs: `(A B)† L (A B) = A† L A`. -/
theorem conj_aliceOp_mul_bobOp_of_isBobDiag {K : Matrix (Core Q m) (Core Q m) ℂ}
    (hK : IsBobDiag K) (U : Matrix ((Fin m → Q) × EA) ((Fin m → Q) × EA) ℂ)
    {V : Matrix ((Fin m → Q) × EB) ((Fin m → Q) × EB) ℂ}
    (hV : V ∈ unitaryGroup ((Fin m → Q) × EB) ℂ) :
    (aliceOp U * bobOp V)ᴴ * liftE K * (aliceOp U * bobOp V) =
      (aliceOp (EB := EB) U)ᴴ * liftE K * aliceOp U := by
  have hcomm : (aliceOp (EB := EB) U)ᴴ * liftE K * aliceOp U * bobOp V =
      bobOp V * ((aliceOp U)ᴴ * liftE K * aliceOp U) := by
    rw [Matrix.mul_assoc, aliceOp_mul_bobOp, ← Matrix.mul_assoc, Matrix.mul_assoc _ (liftE K),
      liftE_mul_bobOp hK, ← Matrix.mul_assoc, aliceOp_conjTranspose, aliceOp_mul_bobOp,
      ← aliceOp_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [conjTranspose_mul, show (bobOp V)ᴴ * (aliceOp U)ᴴ * liftE K * (aliceOp U * bobOp V) =
    (bobOp V)ᴴ * ((aliceOp U)ᴴ * liftE K * aliceOp U * bobOp V) by simp only [Matrix.mul_assoc],
    hcomm, ← Matrix.mul_assoc, bobOp_conjTranspose_mul_self hV, Matrix.one_mul]

/-- **Alice's unitary drops out** for an operator acting trivially on Alice's outputs. -/
theorem conj_aliceOp_mul_bobOp_of_isAliceDiag {K : Matrix (Core Q m) (Core Q m) ℂ}
    (hK : IsAliceDiag K) {U : Matrix ((Fin m → Q) × EA) ((Fin m → Q) × EA) ℂ}
    (hU : U ∈ unitaryGroup ((Fin m → Q) × EA) ℂ)
    (V : Matrix ((Fin m → Q) × EB) ((Fin m → Q) × EB) ℂ) :
    (aliceOp U * bobOp V)ᴴ * liftE K * (aliceOp U * bobOp V) =
      (bobOp (EA := EA) V)ᴴ * liftE K * bobOp V := by
  rw [aliceOp_mul_bobOp]
  have hcomm : (bobOp (EA := EA) V)ᴴ * liftE K * bobOp V * aliceOp U =
      aliceOp U * ((bobOp V)ᴴ * liftE K * bobOp V) := by
    rw [Matrix.mul_assoc, ← aliceOp_mul_bobOp, ← Matrix.mul_assoc, Matrix.mul_assoc _ (liftE K),
      liftE_mul_aliceOp hK, ← Matrix.mul_assoc, bobOp_conjTranspose, ← aliceOp_mul_bobOp,
      ← bobOp_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [conjTranspose_mul, show (aliceOp U)ᴴ * (bobOp V)ᴴ * liftE K * (bobOp V * aliceOp U) =
    (aliceOp U)ᴴ * ((bobOp V)ᴴ * liftE K * bobOp V * aliceOp U) by simp only [Matrix.mul_assoc],
    hcomm, ← Matrix.mul_assoc, aliceOp_conjTranspose_mul_self hU, Matrix.one_mul]

end Lab

/-! ### Norm tools -/

section Norm

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A Hermitian idempotent dominating `M ≥ 0`, `M' ≥ 0` bounds the overlap:
`‖√M √M'‖ ≤ ‖G H‖` whenever `M ≤ G`, `M' ≤ H` for projectors `G`, `H`. -/
theorem opNorm_msqrt_mul_msqrt_le_of_projections {M M' G H : Matrix n n ℂ}
    (hG : Gᴴ = G) (hGG : G * G = G) (hH : Hᴴ = H) (hHH : H * H = H)
    (hM : M.PosSemidef) (hM' : M'.PosSemidef) (hMG : (G - M).PosSemidef)
    (hMH : (H - M').PosSemidef) : opNorm (msqrt M * msqrt M') ≤ opNorm (G * H) := by
  have hS : (msqrt M)ᴴ = msqrt M := msqrt_psd.isHermitian.eq
  have hS' : (msqrt M')ᴴ = msqrt M' := msqrt_psd.isHermitian.eq
  have h1 : opNorm (msqrt M * msqrt M') ≤ opNorm (G * msqrt M') := by
    refine BB84Game.opNorm_mul_le_of_gram_le ?_ _
    rw [hG, hGG, hS, msqrt_mul_self hM]
    exact hMG
  have h2 : opNorm (G * msqrt M') = opNorm (msqrt M' * G) := by
    rw [← opNorm_conjTranspose (G * msqrt M'), conjTranspose_mul, hG, hS']
  have h3 : opNorm (msqrt M' * G) ≤ opNorm (H * G) := by
    refine BB84Game.opNorm_mul_le_of_gram_le ?_ _
    rw [hH, hHH, hS', msqrt_mul_self hM']
    exact hMH
  have h4 : opNorm (H * G) = opNorm (G * H) := by
    rw [← opNorm_conjTranspose (H * G), conjTranspose_mul, hG, hH]
  linarith

/-- Conjugation by a contraction does not increase the operator norm. -/
theorem opNorm_conj_le {W X : Matrix n n ℂ} (hW : opNorm W ≤ 1) :
    opNorm (Wᴴ * X * W) ≤ opNorm X := by
  have hWh : opNorm Wᴴ ≤ 1 := by rwa [opNorm_conjTranspose]
  calc opNorm (Wᴴ * X * W) ≤ opNorm (Wᴴ * X) * opNorm W := opNorm_mul_le _ _
    _ ≤ opNorm (Wᴴ * X) * 1 := mul_le_mul_of_nonneg_left hW (opNorm_nonneg _)
    _ ≤ opNorm Wᴴ * opNorm X := by rw [mul_one]; exact opNorm_mul_le _ _
    _ ≤ 1 * opNorm X := mul_le_mul_of_nonneg_right hWh (opNorm_nonneg _)
    _ = opNorm X := one_mul _

/-- `X† X = c² P` for a projector `P` gives `‖X‖ ≤ c`. -/
theorem opNorm_le_of_gram_eq_smul_projection {X P : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hP : IsEffect P) (h : Xᴴ * X = (c ^ 2 : ℝ) • P) : opNorm X ≤ c := by
  refine NLQC.Core.opNorm_le_of_conjTranspose_mul_self_le X hc ?_
  rw [h, ← smul_sub]
  exact hP.2.smul (sq_nonneg c)

end Norm

/-! ### The parallel cloning game -/

variable (Q m) in
/-- **A strategy for `m` parallel rounds of the two-party cloning game** (the attack model of the
proof of `thm:optimal2QCGparallel`): an arbitrary state on Alice's laboratory `A_out × E_A`,
Bob's `B_out × E_B` and the referee's `R = (Fin m → Q)`, and unitaries `U_z`, `V_z` on the two
laboratories for each target string `z`. -/
structure ParallelStrategy where
  EA : Type
  EB : Type
  [fEA : Fintype EA]
  [dEA : DecidableEq EA]
  [fEB : Fintype EB]
  [dEB : DecidableEq EB]
  state : Matrix (Lab Q m EA EB) (Lab Q m EA EB) ℂ
  posSemidef : state.PosSemidef
  trace_eq : trace state = 1
  encA : (Fin m → Bool) → Matrix ((Fin m → Q) × EA) ((Fin m → Q) × EA) ℂ
  encB : (Fin m → Bool) → Matrix ((Fin m → Q) × EB) ((Fin m → Q) × EB) ℂ
  encA_unitary : ∀ z, encA z ∈ unitaryGroup ((Fin m → Q) × EA) ℂ
  encB_unitary : ∀ z, encB z ∈ unitaryGroup ((Fin m → Q) × EB) ℂ

attribute [instance] ParallelStrategy.fEA ParallelStrategy.dEA ParallelStrategy.fEB
  ParallelStrategy.dEB

namespace ParallelStrategy

variable (S : ParallelStrategy Q m)

/-- The first stage `W_z = (U_z ⊗ V_z) ⊗ 1_R`. -/
def firstStage (z : Fin m → Bool) : Matrix (Lab Q m S.EA S.EB) (Lab Q m S.EA S.EB) ℂ :=
  aliceOp (S.encA z) * bobOp (S.encB z)

variable [Nonempty Q]

/-- **The probability of the failure pattern `a`** on the target string `z`:
`Tr[(⊗_i siteTest z_i a_i ⊗ 1_E) W_z ρ W_z†]`. -/
noncomputable def success (z a : Fin m → Bool) : ℝ :=
  effectScore (liftE (testCore z a)) (S.firstStage z * S.state * (S.firstStage z)ᴴ)

/-- **The winning probability** `ω(QCG₂^{×m}, S)` for a uniform target string: all rounds pass. -/
noncomputable def value : ℝ := (∑ z, S.success z fun _ => false) / 2 ^ m

/-- The failure patterns with at most `r` failed rounds. -/
def failurePatterns (m r : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun a => (Finset.univ.filter fun i => a i = true).card ≤ r

/-- **The acceptance probability with error tolerance** (`eq:w_T`): at most `r` rounds fail. -/
noncomputable def robustValue (r : ℕ) : ℝ :=
  (∑ z, ∑ a ∈ failurePatterns m r, S.success z a) / 2 ^ m

/-- The Heisenberg-picture acceptance operator `W_z† (testCore z a ⊗ 1) W_z`. -/
noncomputable def heisenberg (z a : Fin m → Bool) :
    Matrix (Lab Q m S.EA S.EB) (Lab Q m S.EA S.EB) ℂ :=
  (S.firstStage z)ᴴ * liftE (testCore z a) * S.firstStage z

omit [Nonempty Q] in
theorem success_eq (z a : Fin m → Bool) :
    S.success z a = effectScore (S.heisenberg z a) S.state := by
  rw [success, heisenberg, effectScore, effectScore]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

theorem heisenberg_posSemidef (z a : Fin m → Bool) : (S.heisenberg z a).PosSemidef :=
  (liftE_posSemidef (isEffect_testCore z a).1).conjTranspose_mul_mul_same _

end ParallelStrategy

/-! ### The overlap of two target strings -/

section Overlap

variable {EA EB : Type} [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]

/-- Commuting a pair of conjugated projectors of different laboratories:
`(A† L A)(B† L' B) = (AB)† (L L') (AB)`. -/
theorem conj_aliceOp_mul_conj_bobOp {P P' : Matrix (Core Q m) (Core Q m) ℂ} (hP : IsBobDiag P)
    (hP' : IsAliceDiag P') (U : Matrix ((Fin m → Q) × EA) ((Fin m → Q) × EA) ℂ)
    (V : Matrix ((Fin m → Q) × EB) ((Fin m → Q) × EB) ℂ) :
    ((aliceOp U)ᴴ * liftE P * aliceOp U) * ((bobOp V)ᴴ * liftE P' * bobOp V) =
      (aliceOp U * bobOp V)ᴴ * (liftE P * liftE P') * (aliceOp U * bobOp V) := by
  have h1 : ∀ X : Matrix (Lab Q m EA EB) (Lab Q m EA EB) ℂ,
      aliceOp U * ((bobOp V)ᴴ * X) = (bobOp V)ᴴ * (aliceOp U * X) := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, bobOp_conjTranspose, aliceOp_mul_bobOp]
  have h2 : ∀ X : Matrix (Lab Q m EA EB) (Lab Q m EA EB) ℂ,
      aliceOp U * (liftE P' * X) = liftE P' * (aliceOp U * X) := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, liftE_mul_aliceOp hP']
  have h3 : ∀ X : Matrix (Lab Q m EA EB) (Lab Q m EA EB) ℂ,
      liftE P * ((bobOp V)ᴴ * X) = (bobOp V)ᴴ * (liftE P * X) := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, bobOp_conjTranspose, liftE_mul_bobOp hP]
  have h4 : (bobOp (EA := EA) V)ᴴ * (aliceOp (EB := EB) U)ᴴ =
      (aliceOp U)ᴴ * (bobOp V)ᴴ := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, aliceOp_mul_bobOp]
  rw [conjTranspose_mul, h4]
  simp only [Matrix.mul_assoc]
  rw [h1, h2, h3]

/-- The same with the laboratories exchanged: `(B† L' B)(A† L A) = (AB)† (L' L) (AB)`. -/
theorem conj_bobOp_mul_conj_aliceOp {P P' : Matrix (Core Q m) (Core Q m) ℂ} (hP : IsBobDiag P)
    (hP' : IsAliceDiag P') (U : Matrix ((Fin m → Q) × EA) ((Fin m → Q) × EA) ℂ)
    (V : Matrix ((Fin m → Q) × EB) ((Fin m → Q) × EB) ℂ) :
    ((bobOp V)ᴴ * liftE P' * bobOp V) * ((aliceOp U)ᴴ * liftE P * aliceOp U) =
      (aliceOp U * bobOp V)ᴴ * (liftE P' * liftE P) * (aliceOp U * bobOp V) := by
  have h1 : ∀ X : Matrix (Lab Q m EA EB) (Lab Q m EA EB) ℂ,
      bobOp V * ((aliceOp U)ᴴ * X) = (aliceOp U)ᴴ * (bobOp V * X) := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aliceOp_conjTranspose, aliceOp_mul_bobOp]
  have h2 : ∀ X : Matrix (Lab Q m EA EB) (Lab Q m EA EB) ℂ,
      bobOp V * (liftE P * X) = liftE P * (bobOp V * X) := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, liftE_mul_bobOp hP]
  have h3 : ∀ X : Matrix (Lab Q m EA EB) (Lab Q m EA EB) ℂ,
      liftE P' * ((aliceOp U)ᴴ * X) = (aliceOp U)ᴴ * (liftE P' * X) := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aliceOp_conjTranspose, liftE_mul_aliceOp hP']
  have h5 : aliceOp (EB := EB) U * bobOp (EA := EA) V = bobOp V * aliceOp U :=
    aliceOp_mul_bobOp U V
  rw [conjTranspose_mul, h5]
  simp only [Matrix.mul_assoc]
  rw [h1, h2, h3]

omit [DecidableEq Q] [DecidableEq EA] [DecidableEq EB] in
theorem conj_projection_isHermitian {W L : Matrix (Lab Q m EA EB) (Lab Q m EA EB) ℂ}
    (hL : Lᴴ = L) : (Wᴴ * L * W)ᴴ = Wᴴ * L * W := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hL, Matrix.mul_assoc]

theorem conj_projection_mul_self {W L : Matrix (Lab Q m EA EB) (Lab Q m EA EB) ℂ}
    (hW : W * Wᴴ = 1) (hL : L * L = L) : (Wᴴ * L * W) * (Wᴴ * L * W) = Wᴴ * L * W := by
  calc (Wᴴ * L * W) * (Wᴴ * L * W) = Wᴴ * L * (W * Wᴴ) * L * W := by
        simp only [Matrix.mul_assoc]
    _ = Wᴴ * L * W := by rw [hW, Matrix.mul_one, Matrix.mul_assoc Wᴴ L L, hL]

theorem aliceOp_mul_conjTranspose {U : Matrix ((Fin m → Q) × EA) ((Fin m → Q) × EA) ℂ}
    (hU : U ∈ unitaryGroup ((Fin m → Q) × EA) ℂ) : aliceOp (EB := EB) U * (aliceOp U)ᴴ = 1 := by
  rw [aliceOp_conjTranspose, aliceOp, aliceOp, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul, show U * Uᴴ = 1 from (mem_unitaryGroup_iff.mp hU),
    one_kronecker_one, one_kronecker_one]

theorem bobOp_mul_conjTranspose {V : Matrix ((Fin m → Q) × EB) ((Fin m → Q) × EB) ℂ}
    (hV : V ∈ unitaryGroup ((Fin m → Q) × EB) ℂ) : bobOp (EA := EA) V * (bobOp V)ᴴ = 1 := by
  rw [bobOp_conjTranspose, bobOp, bobOp, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul, show V * Vᴴ = 1 from (mem_unitaryGroup_iff.mp hV),
    one_kronecker_one, one_kronecker_one]

theorem isIsometry_aliceOp_mul_bobOp {U : Matrix ((Fin m → Q) × EA) ((Fin m → Q) × EA) ℂ}
    {V : Matrix ((Fin m → Q) × EB) ((Fin m → Q) × EB) ℂ}
    (hU : U ∈ unitaryGroup ((Fin m → Q) × EA) ℂ) (hV : V ∈ unitaryGroup ((Fin m → Q) × EB) ℂ) :
    IsIsometry (aliceOp U * bobOp V) := by
  change (aliceOp U * bobOp V)ᴴ * (aliceOp U * bobOp V) = 1
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (aliceOp U)ᴴ,
    aliceOp_conjTranspose_mul_self hU, Matrix.one_mul, bobOp_conjTranspose_mul_self hV]

theorem opNorm_aliceOp_mul_bobOp_le {U : Matrix ((Fin m → Q) × EA) ((Fin m → Q) × EA) ℂ}
    {V : Matrix ((Fin m → Q) × EB) ((Fin m → Q) × EB) ℂ}
    (hU : U ∈ unitaryGroup ((Fin m → Q) × EA) ℂ) (hV : V ∈ unitaryGroup ((Fin m → Q) × EB) ℂ) :
    opNorm (aliceOp U * bobOp V) ≤ 1 := by
  refine IsIsometry.opNorm_le_one ?_
  change (aliceOp U * bobOp V)ᴴ * (aliceOp U * bobOp V) = 1
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (aliceOp U)ᴴ,
    aliceOp_conjTranspose_mul_self hU, Matrix.one_mul, bobOp_conjTranspose_mul_self hV]

variable [Nonempty Q]

/-- `‖(Π_A^S ⊗ 1)(Π_B^S ⊗ 1)‖ ≤ d^{-|S|}`. -/
theorem opNorm_liftE_aliceCore_mul_bobCore_le (S : Finset (Fin m)) :
    opNorm (liftE (EA := EA) (EB := EB) (aliceCore (Q := Q) S) * liftE (bobCore S)) ≤
      (Fintype.card Q : ℝ)⁻¹ ^ S.card := by
  rw [liftE_mul]
  refine opNorm_le_of_gram_eq_smul_projection (by positivity)
    (isEffect_liftE (isEffect_of_projection (bobCore_isHermitian S) (bobCore_mul_self S))) ?_
  rw [liftE_conjTranspose, liftE_mul, gram_aliceCore_mul_bobCore, liftE_smul, ← pow_mul,
    ← pow_mul, mul_comm 2]

/-- `‖(Π_B^S ⊗ 1)(Π_A^S ⊗ 1)‖ ≤ d^{-|S|}`. -/
theorem opNorm_liftE_bobCore_mul_aliceCore_le (S : Finset (Fin m)) :
    opNorm (liftE (EA := EA) (EB := EB) (bobCore (Q := Q) S) * liftE (aliceCore S)) ≤
      (Fintype.card Q : ℝ)⁻¹ ^ S.card := by
  rw [liftE_mul]
  refine opNorm_le_of_gram_eq_smul_projection (by positivity)
    (isEffect_liftE (isEffect_of_projection (aliceCore_isHermitian S) (aliceCore_mul_self S))) ?_
  rw [liftE_conjTranspose, liftE_mul, gram_bobCore_mul_aliceCore, liftE_smul, ← pow_mul,
    ← pow_mul, mul_comm 2]

end Overlap

/-! ### The parallel upper bound -/

section Upper

variable [Nonempty Q]

omit [Nonempty Q] in
/-- Domination of conjugated projectors: if `T P = T` for core projectors, then
`W† (T ⊗ 1) W ≤ W† (P ⊗ 1) W`. -/
theorem posSemidef_conj_liftE_sub {EA EB : Type} [Fintype EA] [DecidableEq EA] [Fintype EB]
    [DecidableEq EB] {T P : Matrix (Core Q m) (Core Q m) ℂ} (hT : IsEffect T) (hTh : Tᴴ = T)
    (hP : Pᴴ = P) (hPP : P * P = P) (hTP : T * P = T)
    (W : Matrix (Lab Q m EA EB) (Lab Q m EA EB) ℂ) :
    (Wᴴ * liftE P * W - Wᴴ * liftE T * W).PosSemidef := by
  have hPT : P * T = T := by
    have := congrArg conjTranspose hTP
    rwa [conjTranspose_mul, hP, hTh] at this
  have hdiff : Pᴴ * (1 - T) * P = P - T := by
    rw [hP, Matrix.mul_sub, Matrix.mul_one, hPT, Matrix.sub_mul, hPP, hTP]
  have h1 : (P - T).PosSemidef := by
    rw [← hdiff]
    exact hT.2.conjTranspose_mul_mul_same P
  have h2 : Wᴴ * liftE P * W - Wᴴ * liftE T * W = Wᴴ * liftE (P - T) * W := by
    rw [liftE_sub, Matrix.mul_sub, Matrix.sub_mul]
  rw [h2]
  exact (liftE_posSemidef h1).conjTranspose_mul_mul_same W

/-- The overlap constant `c_k = (1/√d)^{|{i : k_i ∧ ¬a_i}|}` for the failure pattern `a`. -/
noncomputable def cloningOverlap (d : ℕ) (a k : Fin m → Bool) : ℝ :=
  ∏ i, if k i = true ∧ a i = false then (Real.sqrt d)⁻¹ else 1

theorem cloningOverlap_eq (d : ℕ) (a k : Fin m → Bool) :
    cloningOverlap d a k = (Real.sqrt d)⁻¹ ^
      (Finset.univ.filter fun i => k i = true ∧ a i = false).card := by
  rw [cloningOverlap, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- `d^{-s} ≤ (1/√d)^t` when `t ≤ 2s`. -/
theorem inv_pow_le_inv_sqrt_pow {d : ℕ} (hd : 1 ≤ d) {s t : ℕ} (h : t ≤ 2 * s) :
    ((d : ℝ)⁻¹) ^ s ≤ (Real.sqrt d)⁻¹ ^ t := by
  have hd0 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hsq : ((d : ℝ)⁻¹) = (Real.sqrt d)⁻¹ ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [hsq, ← pow_mul]
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd0) h

namespace ParallelStrategy

variable (S : ParallelStrategy Q m)

open BB84Game in
/-- **The overlap bound for two target strings, by laboratories** (proof of
`thm:optimal2QCGparallel`, with error tolerance as in `lemma:w_FS_routing_with_error`): for a
fixed failure pattern `a` and the strings `z`, `z ⊕ k`, let `S_A` (`S_B`) be the passed rounds
where the strings differ and Alice (Bob) is the target for `z`. Then
`‖√W_z^a √W_{z⊕k}^a‖ ≤ d^{-max(|S_A|, |S_B|)}`: on `S_A` Alice is the target for `z` and Bob for
`z ⊕ k`, and symmetrically on `S_B`. -/
theorem opNorm_msqrt_heisenberg_mul_le_max (a k z : Fin m → Bool) :
    opNorm (msqrt (S.heisenberg z a) * msqrt (S.heisenberg (xorPerm k z) a)) ≤
      (Fintype.card Q : ℝ)⁻¹ ^
        max (((Finset.univ.filter fun i => k i = true ∧ a i = false).filter
              fun i => z i = false).card)
          (((Finset.univ.filter fun i => k i = true ∧ a i = false).filter
              fun i => ¬z i = false).card) := by
  set z' := xorPerm k z
  set T0 := Finset.univ.filter fun i => k i = true ∧ a i = false
  set SA := T0.filter fun i => z i = false
  set SB := T0.filter fun i => ¬z i = false
  have hmem : ∀ i ∈ T0, k i = true ∧ a i = false := fun i hi => (Finset.mem_filter.mp hi).2
  have hSA : ∀ i ∈ SA, z i = false ∧ a i = false := fun i hi => by
    obtain ⟨hi0, hz⟩ := Finset.mem_filter.mp hi
    exact ⟨hz, (hmem i hi0).2⟩
  have hSA' : ∀ i ∈ SA, z' i = true ∧ a i = false := fun i hi => by
    obtain ⟨hi0, hz⟩ := Finset.mem_filter.mp hi
    refine ⟨?_, (hmem i hi0).2⟩
    change xorPerm k z i = true
    rw [xorPerm_apply, hz, (hmem i hi0).1]
    rfl
  have hSB : ∀ i ∈ SB, z i = true ∧ a i = false := fun i hi => by
    obtain ⟨hi0, hz⟩ := Finset.mem_filter.mp hi
    exact ⟨by simpa using hz, (hmem i hi0).2⟩
  have hSB' : ∀ i ∈ SB, z' i = false ∧ a i = false := fun i hi => by
    obtain ⟨hi0, hz⟩ := Finset.mem_filter.mp hi
    refine ⟨?_, (hmem i hi0).2⟩
    change xorPerm k z i = false
    rw [xorPerm_apply, show z i = true by simpa using hz, (hmem i hi0).1]
    rfl
  have hcard : SA.card + SB.card = T0.card := Finset.card_filter_add_card_filter_not _
  have hT0 : (Finset.univ.filter fun i => k i = true ∧ a i = false).card = T0.card := rfl
  have hd0 : (0 : ℝ) ≤ (Fintype.card Q : ℝ)⁻¹ := by positivity
  have hd1 : (Fintype.card Q : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (Fintype.card_pos (α := Q)))
  have hTh : ∀ w, (testCore (Q := Q) w a)ᴴ = testCore w a := fun w =>
    coreOp_isHermitian fun _ => siteTest_isHermitian _ _
  rcases le_total SB.card SA.card with hle | hle
  · -- Alice is the target for `z` on `S_A`, Bob for `z ⊕ k`.
    set A := aliceOp (EB := S.EB) (S.encA z)
    set B := bobOp (EA := S.EA) (S.encB z')
    set G := Aᴴ * liftE (aliceCore SA) * A
    set H := Bᴴ * liftE (bobCore SA) * B
    have hG : G - S.heisenberg z a = (S.firstStage z)ᴴ * liftE (aliceCore SA) * S.firstStage z -
        (S.firstStage z)ᴴ * liftE (testCore z a) * S.firstStage z := by
      rw [firstStage, conj_aliceOp_mul_bobOp_of_isBobDiag (isBobDiag_aliceCore SA) _
        (S.encB_unitary z)]
      rfl
    have hH : H - S.heisenberg z' a = (S.firstStage z')ᴴ * liftE (bobCore SA) * S.firstStage z' -
        (S.firstStage z')ᴴ * liftE (testCore z' a) * S.firstStage z' := by
      rw [firstStage, conj_aliceOp_mul_bobOp_of_isAliceDiag (isAliceDiag_bobCore SA)
        (S.encA_unitary z')]
      rfl
    have hLA : (liftE (EA := S.EA) (EB := S.EB) (aliceCore (Q := Q) SA))ᴴ =
        liftE (aliceCore SA) := by
      rw [liftE_conjTranspose, aliceCore_isHermitian]
    have hLB : (liftE (EA := S.EA) (EB := S.EB) (bobCore (Q := Q) SA))ᴴ = liftE (bobCore SA) := by
      rw [liftE_conjTranspose, bobCore_isHermitian]
    have hLA2 : liftE (EA := S.EA) (EB := S.EB) (aliceCore (Q := Q) SA) * liftE (aliceCore SA) =
        liftE (aliceCore SA) := by rw [liftE_mul, aliceCore_mul_self]
    have hLB2 : liftE (EA := S.EA) (EB := S.EB) (bobCore (Q := Q) SA) * liftE (bobCore SA) =
        liftE (bobCore SA) := by rw [liftE_mul, bobCore_mul_self]
    have hMG : (G - S.heisenberg z a).PosSemidef := by
      rw [hG]
      exact posSemidef_conj_liftE_sub (isEffect_testCore z a) (hTh z)
        (aliceCore_isHermitian SA) (aliceCore_mul_self SA) (testCore_mul_aliceCore hSA) _
    have hMH : (H - S.heisenberg z' a).PosSemidef := by
      rw [hH]
      exact posSemidef_conj_liftE_sub (isEffect_testCore z' a) (hTh z')
        (bobCore_isHermitian SA) (bobCore_mul_self SA) (testCore_mul_bobCore hSA') _
    have h := opNorm_msqrt_mul_msqrt_le_of_projections (conj_projection_isHermitian hLA)
      (conj_projection_mul_self (aliceOp_mul_conjTranspose (S.encA_unitary z)) hLA2)
      (conj_projection_isHermitian hLB)
      (conj_projection_mul_self (bobOp_mul_conjTranspose (S.encB_unitary z')) hLB2)
      (S.heisenberg_posSemidef z a) (S.heisenberg_posSemidef z' a) hMG hMH
    refine h.trans ?_
    rw [conj_aliceOp_mul_conj_bobOp (isBobDiag_aliceCore SA) (isAliceDiag_bobCore SA)]
    refine (opNorm_conj_le (opNorm_aliceOp_mul_bobOp_le (S.encA_unitary z)
      (S.encB_unitary z'))).trans ((opNorm_liftE_aliceCore_mul_bobCore_le SA).trans ?_)
    exact pow_le_pow_of_le_one hd0 hd1 (max_le le_rfl hle)
  · -- Bob is the target for `z` on `S_B`, Alice for `z ⊕ k`.
    set A := aliceOp (EB := S.EB) (S.encA z')
    set B := bobOp (EA := S.EA) (S.encB z)
    set G := Bᴴ * liftE (bobCore SB) * B
    set H := Aᴴ * liftE (aliceCore SB) * A
    have hG : G - S.heisenberg z a = (S.firstStage z)ᴴ * liftE (bobCore SB) * S.firstStage z -
        (S.firstStage z)ᴴ * liftE (testCore z a) * S.firstStage z := by
      rw [firstStage, conj_aliceOp_mul_bobOp_of_isAliceDiag (isAliceDiag_bobCore SB)
        (S.encA_unitary z)]
      rfl
    have hH : H - S.heisenberg z' a =
        (S.firstStage z')ᴴ * liftE (aliceCore SB) * S.firstStage z' -
        (S.firstStage z')ᴴ * liftE (testCore z' a) * S.firstStage z' := by
      rw [firstStage, conj_aliceOp_mul_bobOp_of_isBobDiag (isBobDiag_aliceCore SB) _
        (S.encB_unitary z')]
      rfl
    have hLA : (liftE (EA := S.EA) (EB := S.EB) (aliceCore (Q := Q) SB))ᴴ =
        liftE (aliceCore SB) := by
      rw [liftE_conjTranspose, aliceCore_isHermitian]
    have hLB : (liftE (EA := S.EA) (EB := S.EB) (bobCore (Q := Q) SB))ᴴ = liftE (bobCore SB) := by
      rw [liftE_conjTranspose, bobCore_isHermitian]
    have hLA2 : liftE (EA := S.EA) (EB := S.EB) (aliceCore (Q := Q) SB) * liftE (aliceCore SB) =
        liftE (aliceCore SB) := by rw [liftE_mul, aliceCore_mul_self]
    have hLB2 : liftE (EA := S.EA) (EB := S.EB) (bobCore (Q := Q) SB) * liftE (bobCore SB) =
        liftE (bobCore SB) := by rw [liftE_mul, bobCore_mul_self]
    have hMG : (G - S.heisenberg z a).PosSemidef := by
      rw [hG]
      exact posSemidef_conj_liftE_sub (isEffect_testCore z a) (hTh z)
        (bobCore_isHermitian SB) (bobCore_mul_self SB) (testCore_mul_bobCore hSB) _
    have hMH : (H - S.heisenberg z' a).PosSemidef := by
      rw [hH]
      exact posSemidef_conj_liftE_sub (isEffect_testCore z' a) (hTh z')
        (aliceCore_isHermitian SB) (aliceCore_mul_self SB) (testCore_mul_aliceCore hSB') _
    have h := opNorm_msqrt_mul_msqrt_le_of_projections (conj_projection_isHermitian hLB)
      (conj_projection_mul_self (bobOp_mul_conjTranspose (S.encB_unitary z)) hLB2)
      (conj_projection_isHermitian hLA)
      (conj_projection_mul_self (aliceOp_mul_conjTranspose (S.encA_unitary z')) hLA2)
      (S.heisenberg_posSemidef z a) (S.heisenberg_posSemidef z' a) hMG hMH
    refine h.trans ?_
    rw [conj_bobOp_mul_conj_aliceOp (isBobDiag_aliceCore SB) (isAliceDiag_bobCore SB)]
    refine (opNorm_conj_le (opNorm_aliceOp_mul_bobOp_le (S.encA_unitary z')
      (S.encB_unitary z))).trans ((opNorm_liftE_bobCore_mul_aliceCore_le SB).trans ?_)
    exact pow_le_pow_of_le_one hd0 hd1 (max_le hle le_rfl)

open BB84Game in
/-- **The overlap bound for two target strings with the ceiling** (the larger of `S_A`, `S_B` has
at least `⌈t/2⌉` of the `t = |{i : k_i, ¬a_i}|` rounds):
`‖√W_z^a √W_{z⊕k}^a‖ ≤ d^{-⌈t/2⌉}`, from `opNorm_msqrt_heisenberg_mul_le_max`. -/
theorem opNorm_msqrt_heisenberg_mul_le_pair (a k z : Fin m → Bool) :
    opNorm (msqrt (S.heisenberg z a) * msqrt (S.heisenberg (xorPerm k z) a)) ≤
      (Fintype.card Q : ℝ)⁻¹ ^
        (((Finset.univ.filter fun i => k i = true ∧ a i = false).card + 1) / 2) := by
  have hd0 : (0 : ℝ) ≤ (Fintype.card Q : ℝ)⁻¹ := by positivity
  have hd1 : (Fintype.card Q : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (Fintype.card_pos (α := Q)))
  have hcard := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun i => k i = true ∧ a i = false) (p := fun i => z i = false)
  refine (S.opNorm_msqrt_heisenberg_mul_le_max a k z).trans
    (pow_le_pow_of_le_one hd0 hd1 ?_)
  omega

open BB84Game in
/-- **The overlap bound for two target strings** (proof of `thm:optimal2QCGparallel`):
`‖√W_z^a √W_{z⊕k}^a‖ ≤ (1/√d)^{|{i : k_i, ¬a_i}|}`, from `opNorm_msqrt_heisenberg_mul_le_pair`. -/
theorem opNorm_msqrt_heisenberg_mul_le (a k z : Fin m → Bool) :
    opNorm (msqrt (S.heisenberg z a) * msqrt (S.heisenberg (xorPerm k z) a)) ≤
      cloningOverlap (Fintype.card Q) a k := by
  rw [cloningOverlap_eq]
  exact (S.opNorm_msqrt_heisenberg_mul_le_pair a k z).trans
    (inv_pow_le_inv_sqrt_pow Fintype.card_pos (by omega))

/-- **The parallel cloning bound for a fixed failure pattern `a`**: for every strategy,
`Σ_z Pr[pattern a | z] ≤ Π_i (2 if a_i else 1 + 1/√d)`, by Tomamichel's lemma with the XOR
permutations. -/
theorem sum_success_le (a : Fin m → Bool) :
    ∑ z, S.success z a ≤ ∏ i, (if a i then 2 else 1 + (Real.sqrt (Fintype.card Q))⁻¹) := by
  have h := MoE.re_trace_mul_le_opNorm (∑ z, S.heisenberg z a) S.posSemidef S.trace_eq
  rw [Finset.sum_mul, trace_sum, Complex.re_sum] at h
  simp only [S.success_eq, effectScore]
  refine h.trans ((MoE.opNorm_sum_le_of_latin _ (fun z => S.heisenberg_posSemidef z a)
    BB84Game.xorPerm BB84Game.xorPerm_injective (cloningOverlap (Fintype.card Q) a)
    fun k z => S.opNorm_msqrt_heisenberg_mul_le a k z).trans (le_of_eq ?_))
  simp only [cloningOverlap]
  rw [← Fintype.prod_sum (fun i (b : Bool) =>
    if b = true ∧ a i = false then (Real.sqrt (Fintype.card Q))⁻¹ else 1)]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases a i <;> simp [add_comm]

/-- **The upper half of `thm:optimal2QCGparallel`** for referee dimension `d`:
`ω(QCG₂^{×m}, S) ≤ ((1 + 1/√d)/2)^m`. -/
theorem value_le : S.value ≤ ((1 + (Real.sqrt (Fintype.card Q))⁻¹) / 2) ^ m := by
  have h := S.sum_success_le fun _ => false
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  rw [value, div_pow]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- **With error tolerance** (`lemma:w_FS_routing_with_error`, sharpened): if the referee accepts
when at most `r` rounds fail, `Pr[accept] ≤ Σ_{|a| ≤ r} ((1 + 1/√d)/2)^{m - |a|}`. -/
theorem robustValue_le (r : ℕ) :
    S.robustValue r ≤ ∑ a ∈ failurePatterns m r,
      ((1 + (Real.sqrt (Fintype.card Q))⁻¹) / 2) ^
        (m - (Finset.univ.filter fun i => a i = true).card) := by
  rw [robustValue, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (div_le_div_of_nonneg_right (S.sum_success_le a) (by positivity)).trans (le_of_eq ?_)
  have hsplit : ∏ i, (if a i then (2 : ℝ) else 1 + (Real.sqrt (Fintype.card Q))⁻¹) =
      2 ^ (Finset.univ.filter fun i => a i = true).card *
        (1 + (Real.sqrt (Fintype.card Q))⁻¹) ^
          (m - (Finset.univ.filter fun i => a i = true).card) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun i => a i = true)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    simp only [Bool.not_eq_true]
    have h2 : (Finset.univ.filter fun i => ¬a i = true) =
        Finset.univ.filter fun i => a i = false := by
      ext i; simp
    rw [h2] at h
    omega
  rw [hsplit, div_pow]
  have hk : (Finset.univ.filter fun i => a i = true).card ≤ m := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) fun i => a i = true
  have h2m : (2 : ℝ) ^ m = 2 ^ (Finset.univ.filter fun i => a i = true).card *
      2 ^ (m - (Finset.univ.filter fun i => a i = true).card) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [h2m]
  field_simp

end ParallelStrategy

end Upper

/-! ### The product strategy -/

section Lower

/-- `⟨⊗v|(⊗M)|⊗v⟩ = Π_i ⟨v_i|M_i|v_i⟩`. -/
theorem star_prodVec_dotProduct_piKron_mulVec {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] (v : ι → α → ℂ) (M : ι → Matrix α α ℂ) :
    star (BB84Game.prodVec v) ⬝ᵥ (NLQC.Math.piKron M *ᵥ BB84Game.prodVec v) =
      ∏ i, star (v i) ⬝ᵥ (M i *ᵥ v i) := by
  have h : NLQC.Math.piKron M *ᵥ BB84Game.prodVec v =
      BB84Game.prodVec fun i => M i *ᵥ v i := by
    ext ω
    simp only [mulVec, dotProduct, NLQC.Math.piKron_apply, BB84Game.prodVec,
      ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun i x => M i (ω i) x * v i x)).symm
  rw [h, BB84Game.star_prodVec_dotProduct]

variable [Nonempty Q]

/-- The product vector `⊗_i ψ_s` on the laboratories with trivial environments. -/
noncomputable def productVec (s : Q) : Lab Q m Unit Unit → ℂ :=
  fun g => BB84Game.prodVec (fun _ => optVec s) (siteEquiv Q m ((g.1.1.1, g.1.2.1), g.2))

omit [DecidableEq Q] [Nonempty Q] in
/-- Sums over the laboratories with trivial environments are sums over the rounds. -/
theorem sum_lab_unit {M : Type} [AddCommMonoid M] (F : (Fin m → (Q × Q) × Q) → M) :
    ∑ g : Lab Q m Unit Unit, F (siteEquiv Q m ((g.1.1.1, g.1.2.1), g.2)) = ∑ ω, F ω := by
  rw [← Equiv.sum_comp (siteEquiv Q m) F]
  simp [Fintype.sum_prod_type]

omit [Nonempty Q] in
theorem star_productVec_dotProduct_liftE_mulVec (s : Q)
    (M : Fin m → Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ) :
    star (productVec (m := m) s) ⬝ᵥ (liftE (coreOp M) *ᵥ productVec s) =
      ∏ i, star (optVec s) ⬝ᵥ (M i *ᵥ optVec s) := by
  rw [← star_prodVec_dotProduct_piKron_mulVec]
  set P := BB84Game.prodVec fun (_ : Fin m) => optVec s
  simp only [dotProduct, mulVec, Pi.star_apply, liftE_apply, coreOp, submatrix_apply, productVec]
  simp only [and_self, ↓reduceIte]
  calc ∑ g : Lab Q m Unit Unit, star (P (siteEquiv Q m ((g.1.1.1, g.1.2.1), g.2))) *
        ∑ g' : Lab Q m Unit Unit, NLQC.Math.piKron M (siteEquiv Q m ((g.1.1.1, g.1.2.1), g.2))
          (siteEquiv Q m ((g'.1.1.1, g'.1.2.1), g'.2)) *
            P (siteEquiv Q m ((g'.1.1.1, g'.1.2.1), g'.2))
      = ∑ g : Lab Q m Unit Unit, star (P (siteEquiv Q m ((g.1.1.1, g.1.2.1), g.2))) *
          ∑ ω', NLQC.Math.piKron M (siteEquiv Q m ((g.1.1.1, g.1.2.1), g.2)) ω' * P ω' :=
        Finset.sum_congr rfl fun g _ => by
          rw [sum_lab_unit (F := fun ω' =>
            NLQC.Math.piKron M (siteEquiv Q m ((g.1.1.1, g.1.2.1), g.2)) ω' * P ω')]
    _ = ∑ ω, star (P ω) * ∑ ω', NLQC.Math.piKron M ω ω' * P ω' :=
        sum_lab_unit (F := fun ω => star (P ω) * ∑ ω', NLQC.Math.piKron M ω ω' * P ω')

omit [Nonempty Q] in
theorem star_productVec_dotProduct_self (s : Q) :
    star (productVec (m := m) s) ⬝ᵥ productVec s = 1 := by
  have h := star_productVec_dotProduct_liftE_mulVec (m := m) s fun _ => 1
  rw [coreOp_one, liftE_one, Matrix.one_mulVec] at h
  rw [h]
  simp [dotProduct_optVec_self]

/-- **The product strategy**: `m` copies of the free-referee optimal state of the two-party game,
no first-stage operation. -/
noncomputable def productStrategy (s : Q) : ParallelStrategy Q m where
  EA := Unit
  EB := Unit
  state := pureState (productVec s)
  posSemidef := posSemidef_vecMulVec_self_star _
  trace_eq := by
    rw [← Matrix.mul_one (pureState (productVec s)), Matrix.trace_mul_comm, trace_mul_pureState',
      Matrix.one_mulVec, star_productVec_dotProduct_self]
  encA _ := 1
  encB _ := 1
  encA_unitary _ := one_mem _
  encB_unitary _ := one_mem _

theorem productStrategy_success (s : Q) (z : Fin m → Bool) :
    (productStrategy s).success z (fun _ => false) = ((1 + (Fintype.card Q : ℝ)⁻¹) / 2) ^ m := by
  have hW : (productStrategy (m := m) s).firstStage z = 1 := by
    change (aliceOp (EB := Unit) (1 : Matrix ((Fin m → Q) × Unit) ((Fin m → Q) × Unit) ℂ) *
      bobOp (EA := Unit) (1 : Matrix ((Fin m → Q) × Unit) ((Fin m → Q) × Unit) ℂ) :
        Matrix (Lab Q m Unit Unit) (Lab Q m Unit Unit) ℂ) = 1
    simp only [aliceOp, bobOp, one_kronecker_one, Matrix.mul_one]
  rw [ParallelStrategy.success, hW, Matrix.one_mul, conjTranspose_one, Matrix.mul_one,
    effectScore, productStrategy, trace_mul_pureState', testCore,
    star_productVec_dotProduct_liftE_mulVec]
  simp only [siteTest, Bool.false_eq_true, ↓reduceIte, dotProduct_targetProj_optVec,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **The lower half of `thm:optimal2QCGparallel`**: the product strategy wins every target
string, hence on average, with probability `((1 + 1/d)/2)^m` (`(3/4)^m` for qubits). -/
theorem productStrategy_value (s : Q) :
    (productStrategy (m := m) s).value = ((1 + (Fintype.card Q : ℝ)⁻¹) / 2) ^ m := by
  rw [ParallelStrategy.value]
  simp only [productStrategy_success, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

end Lower

/-! ### The bracket -/

/-- **`thm:optimal2QCGparallel` for referee dimension `d`**: every strategy for `m` parallel
rounds wins with probability at most `((1 + 1/√d)/2)^m`, and the product strategy wins with
probability `((1 + 1/d)/2)^m`. -/
theorem parallelValue_bracket [Nonempty Q] :
    (∀ S : ParallelStrategy Q m, S.value ≤ ((1 + (Real.sqrt (Fintype.card Q))⁻¹) / 2) ^ m) ∧
    ∃ S : ParallelStrategy Q m, S.value = ((1 + (Fintype.card Q : ℝ)⁻¹) / 2) ^ m :=
  ⟨fun S => S.value_le, ⟨productStrategy (Classical.arbitrary Q), productStrategy_value _⟩⟩

/-- **The qubit case**: `(3/4)^m ≤ ω*(QCG₂^{×m}) ≤ β^m`, `β = (1 + 1/√2)/2`. -/
theorem parallelValue_bracket_qubit :
    (∀ S : ParallelStrategy (Fin 2) m, S.value ≤ BB84Game.beta ^ m) ∧
    ∃ S : ParallelStrategy (Fin 2) m, S.value = (3 / 4 : ℝ) ^ m := by
  obtain ⟨h1, S, h2⟩ := parallelValue_bracket (Q := Fin 2) (m := m)
  refine ⟨fun S => ?_, S, ?_⟩
  · have := h1 S
    simpa [BB84Game.beta] using this
  · rw [h2]
    norm_num

/-! ### Error tolerance: counting the failure patterns -/

/-- At most `exp(m h(γ))` failure patterns have at most `r ≤ γ m` failures (`0 < γ ≤ 1/2`). -/
theorem card_failurePatterns_le_exp {r : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 2)
    (hr : (r : ℝ) ≤ γ * m) :
    ((ParallelStrategy.failurePatterns m r).card : ℝ) ≤ Real.exp (m * Real.binEntropy γ) := by
  refine le_trans ?_ (card_errorPatterns_le_exp_binEntropy hγ0 hγ hr)
  have hw : ∀ a : Fin m → Bool, hammingNorm (fun i => if a i then (1 : Fin 2) else 0) =
      (Finset.univ.filter fun i => a i = true).card := fun a => by
    simp only [hammingNorm]
    congr 1
    ext i
    cases a i <;> simp
  refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn
    (fun a i => if a i then (1 : Fin 2) else 0) (fun a ha => ?_) (fun a _ b _ hab => ?_))
  · rw [Finset.mem_coe, mem_errorPatterns, hw]
    exact (Finset.mem_filter.mp ha).2
  · funext i
    have := congrFun hab i
    cases ha : a i <;> cases hb : b i <;> simp_all

/-- `Σ_{|a| ≤ r} x^{m - |a|} ≤ |B_r| x^{m - r}` for `0 ≤ x ≤ 1`. -/
theorem sum_failurePatterns_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (r : ℕ) :
    ∑ a ∈ ParallelStrategy.failurePatterns m r,
        x ^ (m - (Finset.univ.filter fun i => a i = true).card) ≤
      (ParallelStrategy.failurePatterns m r).card * x ^ (m - r) := by
  calc ∑ a ∈ ParallelStrategy.failurePatterns m r,
        x ^ (m - (Finset.univ.filter fun i => a i = true).card)
      ≤ ∑ _a ∈ ParallelStrategy.failurePatterns m r, x ^ (m - r) :=
        Finset.sum_le_sum fun a ha => pow_le_pow_of_le_one hx0 hx1
          (Nat.sub_le_sub_left (Finset.mem_filter.mp ha).2 m)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

omit [DecidableEq Q] in
/-- `(1 + 1/√d)/2 ≤ 1`. -/
theorem one_add_inv_sqrt_div_two_le_one [Nonempty Q] :
    (1 + (Real.sqrt (Fintype.card Q))⁻¹) / 2 ≤ 1 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card Q) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos)
  have := inv_le_one_of_one_le₀ h1
  linarith

/-- **The comparison with `μ_γ`**: for `0 < γ ≤ 1/2` and `r ≤ γ m`,
`|B_r| β^{m - r} ≤ (e^{h(γ)} 2^γ β)^m`, `μ_γ = 2^{γ + h₂(γ)} β` in bits. -/
theorem card_failurePatterns_mul_beta_pow_le {r : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 2)
    (hr : (r : ℝ) ≤ γ * m) :
    ((ParallelStrategy.failurePatterns m r).card : ℝ) * BB84Game.beta ^ (m - r) ≤
      (Real.exp (Real.binEntropy γ) * (2 : ℝ) ^ γ * BB84Game.beta) ^ m := by
  have hβ0 : 0 < BB84Game.beta := BB84Game.half_lt_beta.trans' (by norm_num)
  have hβhalf : 1 / 2 ≤ BB84Game.beta := BB84Game.half_lt_beta.le
  -- `β^{m - r} ≤ 2^r β^m`
  have hshift : BB84Game.beta ^ (m - r) ≤ (2 : ℝ) ^ r * BB84Game.beta ^ m := by
    rcases le_total r m with hrm | hrm
    · have : BB84Game.beta ^ m = BB84Game.beta ^ (m - r) * BB84Game.beta ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hrm]
      rw [this]
      have h2 : (1 : ℝ) ≤ 2 ^ r * BB84Game.beta ^ r := by
        rw [← mul_pow]
        exact one_le_pow₀ (by linarith)
      nlinarith [pow_pos hβ0 (m - r)]
    · rw [Nat.sub_eq_zero_of_le hrm, pow_zero]
      have h2 : (1 : ℝ) ≤ 2 ^ m * BB84Game.beta ^ m := by
        rw [← mul_pow]
        exact one_le_pow₀ (by linarith)
      have h3 : (2 : ℝ) ^ m ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hrm
      nlinarith [pow_pos hβ0 m]
  have h2r : (2 : ℝ) ^ r ≤ ((2 : ℝ) ^ γ) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hcard := card_failurePatterns_le_exp hγ0 hγ hr
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
  calc ((ParallelStrategy.failurePatterns m r).card : ℝ) * BB84Game.beta ^ (m - r)
      ≤ Real.exp (m * Real.binEntropy γ) * ((2 : ℝ) ^ r * BB84Game.beta ^ m) := by
        gcongr
    _ ≤ Real.exp (m * Real.binEntropy γ) * (((2 : ℝ) ^ γ) ^ m * BB84Game.beta ^ m) := by
        gcongr
    _ = _ := by ring

namespace ParallelStrategy

variable [Nonempty Q] (S : ParallelStrategy Q m)

/-- **Error-tolerant bound with the number of failure patterns**:
`Pr[at most r failures] ≤ |B_r| ((1 + 1/√d)/2)^{m - r}`. -/
theorem robustValue_le_card (r : ℕ) :
    S.robustValue r ≤ (failurePatterns m r).card *
      ((1 + (Real.sqrt (Fintype.card Q))⁻¹) / 2) ^ (m - r) :=
  (S.robustValue_le r).trans (sum_failurePatterns_pow_le (by positivity)
    one_add_inv_sqrt_div_two_le_one r)

end ParallelStrategy

/-- **The error-tolerant qubit bound in the form of Escolà-Farràs–Speelman**
(`lemma:w_FS_routing_with_error`, `μ_γ = 2^{γ + h₂(γ)} β`): for `0 < γ ≤ 1/2` and `r ≤ γ m`,
`Pr[at most r failures] ≤ (e^{h(γ)} 2^γ β)^m`. The sharper bound `|B_r| β^{m - r}` is
`robustValue_le_card`. -/
theorem ParallelStrategy.robustValue_le_qubit (S : ParallelStrategy (Fin 2) m) {r : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 2) (hr : (r : ℝ) ≤ γ * m) :
    S.robustValue r ≤
      (Real.exp (Real.binEntropy γ) * (2 : ℝ) ^ γ * BB84Game.beta) ^ m := by
  have h := S.robustValue_le_card r
  have hβ : (1 + (Real.sqrt (Fintype.card (Fin 2)))⁻¹) / 2 = BB84Game.beta := by
    simp [BB84Game.beta]
  rw [hβ] at h
  exact h.trans (card_failurePatterns_mul_beta_pow_le hγ0 hγ hr)

end NLQC.Core.CloningGame
