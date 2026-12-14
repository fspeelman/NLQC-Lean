module

public import NLQC.Papers.BluhmBeyondClifford.CliffordMeasure
public import NLQC.Core.Unitaries.PauliRegisters
public import NLQC.Core.Channels.KrausMaps

@[expose] public section

/-!
# `f`-Bell implies `f`-unitary for Clifford unitaries
-/

namespace NLQC.Papers.BluhmBeyondClifford

open Matrix NLQC NLQC.Core
open scoped Kronecker

variable {X Y ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- The qubits of the register. -/
abbrev Qb (ιA ιB : Type) := ιA ⊕ ιB

/-- The qubits of `QBC`. -/
abbrev Kb (ιA ιB : Type) := (Qb ιA ιB ⊕ Qb ιA ιB) ⊕ Qb ιA ιB

/-- `QBC` as a triple of registers. -/
abbrev compEquiv (ιA ιB : Type) :
    (Kb ιA ιB → Fin 2) ≃ ((Qb ιA ιB → Fin 2) × (Qb ιA ιB → Fin 2)) × (Qb ιA ιB → Fin 2) :=
  (sumSplit _ _).trans (Equiv.prodCongr (sumSplit _ _) (Equiv.refl _))

/-- The three components of a basis label of `QBC`. -/
abbrev lblA (p : Kb ιA ιB → Fin 2) : Qb ιA ιB → Fin 2 := (compEquiv ιA ιB p).1.1
abbrev lblB (p : Kb ιA ιB → Fin 2) : Qb ιA ιB → Fin 2 := (compEquiv ιA ιB p).1.2
abbrev lblC (p : Kb ιA ιB → Fin 2) : Qb ιA ιB → Fin 2 := (compEquiv ιA ιB p).2

/-- `B_{QB} ⊗ I_C`: column `((a, b), c)` is `(X^a Z^b ⊗ 1)|Φ⟩_{QB} ⊗ |c⟩_C`. -/
noncomputable def bellSwitch0 (ιA ιB : Type) [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] : Matrix (Kb ιA ιB → Fin 2) (Kb ιA ιB → Fin 2) ℂ :=
  (((bellU (Qb ιA ιB)).submatrix (sumSplit _ _) (sumSplit _ _)) ⊗ₖ
    (1 : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ)).submatrix (sumSplit _ _) (sumSplit _ _)

theorem isClifford_bellSwitch0 : IsClifford (bellSwitch0 ιA ιB) :=
  (isCliffordPair_bellU.toSum.kron_one).toSum

theorem bellSwitch0_apply (p j : Kb ιA ιB → Fin 2) :
    bellSwitch0 ιA ιB p j =
      bellN (lblA j) (lblB j) (lblA p, lblB p) * (if lblC p = lblC j then 1 else 0) := by
  simp only [bellSwitch0, Matrix.submatrix_apply, kroneckerMap_apply, bellU, Matrix.one_apply]
  rfl

/-- Exchanging the qubits of `B` and `C`. -/
def swapBC : Kb ιA ιB ≃ Kb ιA ιB where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inl (Sum.inr i) => Sum.inr i
    | Sum.inr i => Sum.inl (Sum.inr i)
  invFun
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inl (Sum.inr i) => Sum.inr i
    | Sum.inr i => Sum.inl (Sum.inr i)
  left_inv k := by rcases k with (k | k) | k <;> rfl
  right_inv k := by rcases k with (k | k) | k <;> rfl

/-- `B_{QC} ⊗ I_B`: column `((a, b), c)` is `(X^a Z^b ⊗ 1)|Φ⟩_{QC} ⊗ |c⟩_B`. -/
noncomputable def bellSwitch1 (ιA ιB : Type) [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] : Matrix (Kb ιA ιB → Fin 2) (Kb ιA ιB → Fin 2) ℂ :=
  qubitPerm swapBC * bellSwitch0 ιA ιB

theorem isClifford_bellSwitch1 : IsClifford (bellSwitch1 ιA ιB) :=
  (isClifford_qubitPerm _).mul isClifford_bellSwitch0

theorem bellSwitch1_apply (p j : Kb ιA ιB → Fin 2) :
    bellSwitch1 ιA ιB p j =
      bellN (lblA j) (lblB j) (lblA p, lblC p) * (if lblB p = lblC j then 1 else 0) := by
  rw [bellSwitch1, qubitPerm, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, Matrix.one_apply, id_eq, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, bellSwitch0_apply]
  rfl

omit [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] in
@[simp] theorem lblA_symm (a b c : Qb ιA ιB → Fin 2) :
    lblA ((compEquiv ιA ιB).symm ((a, b), c)) = a := by
  simp only [lblA, Equiv.apply_symm_apply]

omit [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] in
@[simp] theorem lblB_symm (a b c : Qb ιA ιB → Fin 2) :
    lblB ((compEquiv ιA ιB).symm ((a, b), c)) = b := by
  simp only [lblB, Equiv.apply_symm_apply]

omit [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] in
@[simp] theorem lblC_symm (a b c : Qb ιA ιB → Fin 2) :
    lblC ((compEquiv ιA ιB).symm ((a, b), c)) = c := by
  simp only [lblC, Equiv.apply_symm_apply]

theorem sum_Kb (F : (Kb ιA ιB → Fin 2) → ℂ) :
    ∑ p, F p = ∑ a, ∑ b, ∑ c, F ((compEquiv ιA ιB).symm ((a, b), c)) := by
  rw [← Equiv.sum_comp (compEquiv ιA ιB).symm]
  simp only [Fintype.sum_prod_type]

/-- **Alice's encoder**: `|q⟩ ↦ |q⟩_Q ⊗ (1 ⊗ C₀)|Φ⟩_{BB'} ⊗ (1 ⊗ C₁)|Φ⟩_{CC'}`, registers
`(QBC, (B', C'))`. -/
noncomputable def cuEncoder (C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ) :
    Matrix ((Kb ιA ιB → Fin 2) × ((Qb ιA ιB → Fin 2) × (Qb ιA ιB → Fin 2))) (Qb ιA ιB → Fin 2) ℂ :=
  fun r q => (if lblA r.1 = q then 1 else 0) * (bellScale (Qb ιA ιB) * C₀ r.2.1 (lblB r.1)) *
    (bellScale (Qb ιA ιB) * C₁ r.2.2 (lblC r.1))

/-- **Gate teleportation into `B'`** (Bell measurement of `QB`). -/
theorem teleport0 (C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ)
    (j : Kb ιA ιB → Fin 2) (b' c' q : Qb ιA ιB → Fin 2) :
    ∑ p, star (bellSwitch0 ιA ιB p j) * cuEncoder C₀ C₁ (p, (b', c')) q =
      bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) * C₁ c' (lblC j) *
        (C₀ * (pauli (lblA j) (lblB j))ᴴ) b' q := by
  rw [sum_Kb]
  simp only [bellSwitch0_apply, cuEncoder, lblA_symm, lblB_symm, lblC_symm, star_mul', star_ite',
    star_zero, bellN, star_bellScale, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_eq_single q (fun x _ hx => by simp [hx]) (by simp)]
  simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- **Gate teleportation into `C'`** (Bell measurement of `QC`). -/
theorem teleport1 (C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ)
    (j : Kb ιA ιB → Fin 2) (b' c' q : Qb ιA ιB → Fin 2) :
    ∑ p, star (bellSwitch1 ιA ιB p j) * cuEncoder C₀ C₁ (p, (b', c')) q =
      bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) * C₀ b' (lblC j) *
        (C₁ * (pauli (lblA j) (lblB j))ᴴ) c' q := by
  rw [sum_Kb]
  simp only [bellSwitch1_apply, cuEncoder, lblA_symm, lblB_symm, lblC_symm, star_mul', star_ite',
    star_zero, bellN, star_bellScale, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_eq_single q (fun x _ hx => by simp [hx]) (by simp)]
  simp only [↓reduceIte]
  rw [Finset.sum_eq_single (lblC j) (fun x _ hx => by simp [hx]) (by simp)]
  simp only [↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- `C (X^a Z^b)† = ± c (X^σ Z^τ) C` for a Clifford `C`. -/
theorem clifford_mul_pauli_conjTranspose {C : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC : IsClifford C) (a b : Qb ιA ιB → Fin 2) :
    C * (pauli a b)ᴴ =
      (zsign (dot b a) * hC.phase a b) • (pauli (hC.xpart a b) (hC.zpart a b) * C) := by
  have h := hC.conj_eq a b
  calc C * (pauli a b)ᴴ = zsign (dot b a) • (C * pauli a b * (Cᴴ * C)) := by
        rw [pauli_conjTranspose, hC.1, Matrix.mul_one, Matrix.mul_smul]
    _ = zsign (dot b a) • ((C * pauli a b * Cᴴ) * C) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.smul_mul, smul_smul]

theorem isIsometry_cuEncoder {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : C₀ᴴ * C₀ = 1) (hC₁ : C₁ᴴ * C₁ = 1) : IsIsometry (cuEncoder C₀ C₁) := by
  have hs := bellScale_mul_self (ι := Qb ιA ιB)
  have hN : (Fintype.card (Qb ιA ιB → Fin 2) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext q q'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, sum_Kb,
    cuEncoder, lblA_symm, lblB_symm, lblC_symm, star_mul', star_ite', star_zero,
    star_bellScale, ite_mul, one_mul, zero_mul, Matrix.one_apply]
  rw [Finset.sum_eq_single q (fun x _ hx => by simp [hx]) (by simp)]
  have e : ∀ b c b' c' : Qb ιA ιB → Fin 2,
      (bellScale (Qb ιA ιB) * star (C₀ b' b) * (bellScale (Qb ιA ιB) * star (C₁ c' c)) *
        (if q = q' then bellScale (Qb ιA ιB) * C₀ b' b * (bellScale (Qb ιA ιB) * C₁ c' c)
          else 0)) =
      if q = q' then ((Fintype.card (Qb ιA ιB → Fin 2) : ℂ)⁻¹ * (star (C₀ b' b) * C₀ b' b)) *
        ((Fintype.card (Qb ιA ιB → Fin 2) : ℂ)⁻¹ * (star (C₁ c' c) * C₁ c' c)) else 0 :=
    fun b c b' c' => by
      split_ifs
      · rw [← hs]
        ring
      · simp
  simp only [↓reduceIte, e]
  by_cases hq : q = q'
  · simp only [hq, ↓reduceIte]
    have key : ∀ (F G : (Qb ιA ιB → Fin 2) → (Qb ιA ιB → Fin 2) → ℂ),
        ∑ x, ∑ x₁, ∑ x₂, ∑ x₃, F x x₂ * G x₁ x₃ =
          (∑ x, ∑ x₂, F x x₂) * (∑ x₁, ∑ x₃, G x₁ x₃) := by
      intro F G
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => ?_
      exact (Finset.sum_mul_sum _ _ _ _).symm
    rw [key (fun x x₂ => (Fintype.card (Qb ιA ιB → Fin 2) : ℂ)⁻¹ * (star (C₀ x₂ x) * C₀ x₂ x))
      (fun x₁ x₃ => (Fintype.card (Qb ιA ιB → Fin 2) : ℂ)⁻¹ * (star (C₁ x₃ x₁) * C₁ x₃ x₁))]
    simp only [← Finset.mul_sum, sum_normSq_entries hC₀, sum_normSq_entries hC₁,
      inv_mul_cancel₀ hN, mul_one]
  · simp [hq]

/-! ### The protocol -/

/-- Regrouping `B'C'` by laboratory. -/
abbrev sendEquiv (ιA ιB : Type) :
    ((ιA → Fin 2) × (ιA → Fin 2)) × (((ιB → Fin 2) × (ιB → Fin 2)) × Unit) ≃
      (Qb ιA ιB → Fin 2) × (Qb ιA ιB → Fin 2) :=
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodUnique _ Unit)).trans
    (Equiv.prodProdProdComm _ _ _ _)).trans
    (Equiv.prodCongr (sumSplit ιA ιB).symm (sumSplit ιA ιB).symm)

/-- Alice keeps the `ιA` qubits of `B'` and `C'` and sends the `ιB` qubits to Bob. -/
def sendIso : Matrix (((ιA → Fin 2) × (ιA → Fin 2)) × (((ιB → Fin 2) × (ιB → Fin 2)) × Unit))
    ((Qb ιA ιB → Fin 2) × (Qb ιA ιB → Fin 2)) ℂ :=
  (1 : Matrix ((Qb ιA ιB → Fin 2) × (Qb ιA ιB → Fin 2)) _ ℂ).submatrix (sendEquiv ιA ιB) id

theorem isIsometry_sendIso : IsIsometry (sendIso (ιA := ιA) (ιB := ιB)) :=
  isIsometry_one.submatrix_equiv _ (Equiv.refl _)

/-- **Splitting `B'` and `C'`** (resource-free). -/
noncomputable def sendProto :
    ControlledNLQC X Y ((Qb ιA ιB → Fin 2) × (Qb ιA ιB → Fin 2)) Unit
      ((ιA → Fin 2) × (ιA → Fin 2)) ((ιB → Fin 2) × (ιB → Fin 2)) :=
  aliceLocal (fun _ => sendIso) (fun _ => isIsometry_sendIso)

/-- **The second-round isometry of one party**: keep the part of `B'` (`f = 0`) or `C'`
(`f = 1`), apply the correction `corr j`, and keep the outcome and the other part as
environment. -/
def corrStine {T : Type} [DecidableEq T] (b : Bool) (corr : (Kb ιA ιB → Fin 2) → Matrix T T ℂ) :
    Matrix (T × ((Kb ιA ιB → Fin 2) × T)) ((Kb ιA ιB → Fin 2) × (T × T)) ℂ :=
  fun r m => if r.2.1 = m.1 then
    (if b then (if r.2.2 = m.2.1 then corr m.1 r.1 m.2.2 else 0)
      else (if r.2.2 = m.2.2 then corr m.1 r.1 m.2.1 else 0)) else 0

theorem isIsometry_corrStine {T : Type} [Fintype T] [DecidableEq T] (b : Bool)
    {corr : (Kb ιA ιB → Fin 2) → Matrix T T ℂ} (hcorr : ∀ j, (corr j)ᴴ * corr j = 1) :
    IsIsometry (corrStine b corr) := by
  ext ⟨j, t, u⟩ ⟨j', t', u'⟩
  have h := fun j => congrFun (congrFun (hcorr j) t) t'
  have h' := fun j => congrFun (congrFun (hcorr j) u) u'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h h'
  cases b <;>
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, corrStine, Fintype.sum_prod_type,
    Matrix.one_apply, star_ite', star_zero, ite_mul, mul_ite, zero_mul, mul_zero,
    Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] <;>
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] <;>
  by_cases hj : j' = j <;> by_cases hu : u' = u <;> by_cases ht : t' = t <;>
    subst_vars <;> simp_all [Ne.symm]

/-- The Pauli correction on the qubits `emb` of one party: the inverse of
`X^σ Z^τ ∝ C_f (X^a Z^b)† C_f†`, restricted to those qubits. -/
noncomputable def corrFn {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (emb : κ' → Qb ιA ιB) (b : Bool) (j : Kb ιA ιB → Fin 2) : Matrix (κ' → Fin 2) (κ' → Fin 2) ℂ :=
  (pauli (fun i => (if b then hC₁.xpart (lblA j) (lblB j) else hC₀.xpart (lblA j) (lblB j)) (emb i))
    (fun i => (if b then hC₁.zpart (lblA j) (lblB j) else hC₀.zpart (lblA j) (lblB j)) (emb i)))ᴴ

theorem corrFn_unitary {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (emb : κ' → Qb ιA ιB) (b : Bool) (j : Kb ιA ιB → Fin 2) :
    (corrFn hC₀ hC₁ emb b j)ᴴ * corrFn hC₀ hC₁ emb b j = 1 := by
  rw [corrFn, conjTranspose_conjTranspose, pauli_mul_conjTranspose_self]

/-- **The `f`-unitary`(C₀, C₁)` targets**: apply `C_b`; Alice outputs the qubits `ιA`, Bob the
qubits `ιB`. -/
noncomputable def unitaryTarget (C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ)
    (b : Bool) :
    Matrix ((Qb ιA ιB → Fin 2) × Unit) ((Qb ιA ιB → Fin 2) × Unit) ℂ →ₗ[ℂ]
      Matrix ((ιA → Fin 2) × (ιB → Fin 2)) ((ιA → Fin 2) × (ιB → Fin 2)) ℂ :=
  (reindexMap (sumSplit ιA ιB)).comp ((adConj (if b then C₁ else C₀)).comp
    (ptraceB (Qb ιA ιB → Fin 2) Unit))

/-- **The construction of `thm:fcliffordunitary`**, given an `f`-measure`(B_{QB} ⊗ I_C,
B_{QC} ⊗ I_B)` protocol `O`. -/
noncomputable def cliffUnitary {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁)
    (O : ControlledNLQC X Y (Kb ιA ιB → Fin 2) Unit (Kb ιA ιB → Fin 2) (Kb ιA ιB → Fin 2))
    (f : X → Y → Bool) : ControlledNLQC X Y (Qb ιA ιB → Fin 2) Unit (ιA → Fin 2) (ιB → Fin 2) :=
  ((O.par sendProto).pre (fun _ => cuEncoder C₀ C₁) (fun _ => bobUnit)
      (fun _ => isIsometry_cuEncoder hC₀.1 hC₁.1) (fun _ => isIsometry_bobUnit)).post
    (fun x y => corrStine (f x y) (corrFn hC₀ hC₁ Sum.inl (f x y)))
    (fun x y => corrStine (f x y) (corrFn hC₀ hC₁ Sum.inr (f x y)))
    (fun _ _ => isIsometry_corrStine _ (corrFn_unitary hC₀ hC₁ _ _))
    (fun _ _ => isIsometry_corrStine _ (corrFn_unitary hC₀ hC₁ _ _))

/-- The local operations around the oracle. -/
noncomputable def cuCtx {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁) (b : Bool)
    (Φ : Matrix ((Kb ιA ιB → Fin 2) × Unit) ((Kb ιA ιB → Fin 2) × Unit) ℂ →ₗ[ℂ]
      Matrix ((Kb ιA ιB → Fin 2) × (Kb ιA ιB → Fin 2)) ((Kb ιA ιB → Fin 2) × (Kb ιA ιB → Fin 2))
        ℂ) :
    Matrix ((Qb ιA ιB → Fin 2) × Unit) ((Qb ιA ιB → Fin 2) × Unit) ℂ →ₗ[ℂ]
      Matrix ((ιA → Fin 2) × (ιB → Fin 2)) ((ιA → Fin 2) × (ιB → Fin 2)) ℂ :=
  (kronMap (channelOf (corrStine b (corrFn hC₀ hC₁ Sum.inl b)))
      (channelOf (corrStine b (corrFn hC₀ hC₁ Sum.inr b)))).comp
    (((reindexMap (medialEquiv (Kb ιA ιB → Fin 2) (Kb ιA ιB → Fin 2)
        ((ιA → Fin 2) × (ιA → Fin 2)) ((ιB → Fin 2) × (ιB → Fin 2)))).comp
      ((kronMap Φ ((channelOf (aliceLocalStine sendIso)).comp
          (ptraceB ((Qb ιA ιB → Fin 2) × (Qb ιA ιB → Fin 2)) Unit))).comp
        (reindexMap (medialEquiv (Kb ιA ιB → Fin 2) ((Qb ιA ιB → Fin 2) × (Qb ιA ιB → Fin 2))
          Unit Unit)))).comp
      (adConj (cuEncoder C₀ C₁ ⊗ₖ bobUnit)))

theorem channel_cliffUnitary {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁)
    (O : ControlledNLQC X Y (Kb ιA ιB → Fin 2) Unit (Kb ιA ιB → Fin 2) (Kb ιA ιB → Fin 2))
    (f : X → Y → Bool) (x : X) (y : Y) :
    (cliffUnitary hC₀ hC₁ O f).channel x y = cuCtx hC₀ hC₁ (f x y) (O.channel x y) := by
  rw [cliffUnitary, ControlledNLQC.channel_post, ControlledNLQC.channel_pre,
    ControlledNLQC.channel_par, sendProto, channel_aliceLocal]
  rfl

/-- **Local Pauli corrections**: the corrections of the two parties together undo the Pauli
string on the whole register. -/
theorem sum_split_correction (σ τ : Qb ιA ιB → Fin 2)
    (M : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ) (oA : ιA → Fin 2) (oB : ιB → Fin 2)
    (q : Qb ιA ιB → Fin 2) :
    ∑ bA, ∑ bB, (pauli (fun i => σ (Sum.inl i)) (fun i => τ (Sum.inl i)))ᴴ oA bA *
      ((pauli (fun i => σ (Sum.inr i)) (fun i => τ (Sum.inr i)))ᴴ oB bB *
        M ((sumSplit ιA ιB).symm (bA, bB)) q) =
      ((pauli σ τ)ᴴ * M) ((sumSplit ιA ιB).symm (oA, oB)) q := by
  rw [pauli_sum σ τ, Matrix.conjTranspose_submatrix, conjTranspose_kronecker, Matrix.mul_apply,
    ← Equiv.sum_comp (sumSplit ιA ιB).symm, Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply, mul_assoc]

/-- The Kraus operator of encoding, the oracle outcome `j`, and sending. -/
theorem mid_apply (C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ)
    (M : Matrix (Kb ιA ιB → Fin 2) (Kb ιA ιB → Fin 2) ℂ) (j : Kb ιA ιB → Fin 2) (u : Unit)
    (mA : (Kb ιA ιB → Fin 2) × ((ιA → Fin 2) × (ιA → Fin 2)))
    (mB : (Kb ιA ιB → Fin 2) × ((ιB → Fin 2) × (ιB → Fin 2))) (q : Qb ιA ιB → Fin 2) :
    (((((Matrix.of fun o q' => if o = (j, j) then star (cols M j q') else 0) *
          dropUnit (Kb ιA ιB → Fin 2)) ⊗ₖ
        ((Matrix.of fun o q' => aliceLocalStine (sendIso (ιA := ιA) (ιB := ιB)) (o, u) q') *
          dropUnit ((Qb ιA ιB → Fin 2) × (Qb ιA ιB → Fin 2)))).submatrix id
        (medialEquiv (Kb ιA ιB → Fin 2) ((Qb ιA ιB → Fin 2) × (Qb ιA ιB → Fin 2)) Unit
          Unit)).submatrix
        (medialEquiv (Kb ιA ιB → Fin 2) (Kb ιA ιB → Fin 2) ((ιA → Fin 2) × (ιA → Fin 2))
          ((ιB → Fin 2) × (ιB → Fin 2))).symm id *
      (cuEncoder C₀ C₁ ⊗ₖ bobUnit)) (mA, mB) (q, ()) =
      if mA.1 = j ∧ mB.1 = j then ∑ p, star (M p j) *
        cuEncoder C₀ C₁ (p, ((sumSplit ιA ιB).symm (mA.2.1, mB.2.1),
          (sumSplit ιA ιB).symm (mA.2.2, mB.2.2))) q else 0 := by
  obtain ⟨jA, bA, cA⟩ := mA
  obtain ⟨jB, bB, cB⟩ := mB
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
    dropUnit, Matrix.of_apply, Matrix.one_apply, cols, aliceLocalStine, sendIso, bobUnit, id_eq,
    Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply, Equiv.prodUnique_apply,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl,
    mul_one, Fintype.univ_unit, Finset.sum_singleton]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Prod.mk.injEq,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  split_ifs with hc
  · have hB : ∀ x₁ x₂ : Qb ιA ιB → Fin 2, (∑ x : Qb ιA ιB → Fin 2, ∑ x₃ : Qb ιA ιB → Fin 2,
        if x = x₁ ∧ x₃ = x₂ then (if (sumSplit ιA ιB).symm (bA, bB) = x ∧
          (sumSplit ιA ιB).symm (cA, cB) = x₃ then (1 : ℂ) else 0) else 0) =
        if (sumSplit ιA ιB).symm (bA, bB) = x₁ ∧ (sumSplit ιA ιB).symm (cA, cB) = x₂ then 1
          else 0 := fun x₁ x₂ => by
      rw [Finset.sum_eq_single x₁ (fun x _ hx => by simp [hx]) (by simp)]
      rw [Finset.sum_eq_single x₂ (fun x _ hx => by simp [hx]) (by simp)]
      simp
    simp only [hB, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single ((sumSplit ιA ιB).symm (bA, bB))
      (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    rw [Finset.sum_eq_single ((sumSplit ιA ιB).symm (cA, cB))
      (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp only [and_self, ↓reduceIte]
    congr 1
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
    simp
  · rfl

theorem target_apply {o : Type} (C : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ)
    (e : o ≃ (Qb ιA ιB → Fin 2)) (x : o) (q : Qb ιA ιB → Fin 2) :
    (C.submatrix e id * dropUnit (Qb ιA ιB → Fin 2)) x (q, ()) = C (e x) q := by
  simp [Matrix.mul_apply, dropUnit, Matrix.one_apply]

theorem reindexMap_comp_adConj {m n n' : Type} [Fintype m] (M : Matrix n m ℂ) (e : n ≃ n') :
    (reindexMap e).comp (adConj M) = adConj (M.submatrix e.symm id) := by
  rw [adConj_submatrix_left, Equiv.symm_symm]

theorem unitaryTarget_eq (C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ) (b : Bool) :
    unitaryTarget C₀ C₁ b = adConj (((if b then C₁ else C₀).submatrix (sumSplit ιA ιB).symm id) *
      dropUnit (Qb ιA ιB → Fin 2)) := by
  rw [unitaryTarget, ptraceB_unit_eq_adConj, adConj_comp_adConj, reindexMap_comp_adConj,
    Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
  rfl

set_option synthInstance.maxSize 1000 in
/-- **Exactness**: with an exact oracle the construction is `f`-unitary`(C₀, C₁)`. -/
theorem cliffUnitary_exact {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁) (b : Bool) :
    cuCtx hC₀ hC₁ b (measureCliff (bellSwitch0 ιA ιB) (bellSwitch1 ιA ιB) b) =
      unitaryTarget C₀ C₁ b := by
  rw [cuCtx, measureCliff, ptraceB_unit_eq_adConj, ptraceB_unit_eq_adConj, measureCopy_eq_krausSum,
    channelOf_eq_krausSum (aliceLocalStine sendIso), adConj_eq_krausSum (dropUnit _),
    adConj_eq_krausSum (dropUnit _), krausSum_comp, krausSum_comp, kronMap_krausSum,
    krausSum_comp_reindexMap,
    reindexMap_comp_krausSum, adConj_eq_krausSum (cuEncoder C₀ C₁ ⊗ₖ bobUnit), krausSum_comp,
    channelOf_eq_krausSum, channelOf_eq_krausSum, kronMap_krausSum, krausSum_comp,
    unitaryTarget_eq]
  refine krausSum_eq_adConj _ _ (fun (p : (((Kb ιA ιB → Fin 2) × (ιA → Fin 2)) ×
      ((Kb ιA ιB → Fin 2) × (ιB → Fin 2))) × ((((Kb ιA ιB → Fin 2) × Unit) × (Unit × Unit)) ×
        Unit)) => if p.1.1.1 = p.2.1.1.1 ∧ p.1.2.1 = p.2.1.1.1 then
      bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) *
        (zsign (dot (lblB p.2.1.1.1) (lblA p.2.1.1.1)) *
          (if b then hC₁.phase (lblA p.2.1.1.1) (lblB p.2.1.1.1)
            else hC₀.phase (lblA p.2.1.1.1) (lblB p.2.1.1.1))) *
        (if b then C₀ else C₁) ((sumSplit ιA ιB).symm (p.1.1.2, p.1.2.2)) (lblC p.2.1.1.1)
      else 0) ?_ ?_
  · rintro ⟨⟨⟨jA', dA⟩, ⟨jB', dB⟩⟩, ⟨⟨⟨j, u₁⟩, ⟨u₂, u₃⟩⟩, u₄⟩⟩
    ext ⟨oA, oB⟩ ⟨q, u⟩
    cases u
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.of_apply, mid_apply]
    rw [Matrix.smul_apply, target_apply, smul_eq_mul]
    cases b
    · simp only [corrStine, Bool.false_eq_true, ↓reduceIte, ite_mul, zero_mul, mul_ite, mul_zero]
      simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hA : jA' = j
      · by_cases hB : jB' = j
        · simp only [hA, hB, ↓reduceIte, teleport0]
          set σ := hC₀.xpart (lblA j) (lblB j)
          set τ := hC₀.zpart (lblA j) (lblB j)
          have e : ∀ x x₁, corrFn hC₀ hC₁ Sum.inl false j oA x *
              corrFn hC₀ hC₁ Sum.inr false j oB x₁ *
              (bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) *
                C₁ ((sumSplit ιA ιB).symm (dA, dB)) (lblC j) *
                (C₀ * (pauli (lblA j) (lblB j))ᴴ) ((sumSplit ιA ιB).symm (x, x₁)) q) =
              (bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) *
                C₁ ((sumSplit ιA ιB).symm (dA, dB)) (lblC j)) *
              ((pauli (fun i => σ (Sum.inl i)) (fun i => τ (Sum.inl i)))ᴴ oA x *
                ((pauli (fun i => σ (Sum.inr i)) (fun i => τ (Sum.inr i)))ᴴ oB x₁ *
                  (C₀ * (pauli (lblA j) (lblB j))ᴴ) ((sumSplit ιA ιB).symm (x, x₁)) q)) := by
            intro x x₁
            simp only [corrFn, Bool.false_eq_true, ↓reduceIte, σ, τ]
            ring
          rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => e x x₁]
          rw [Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum,
            sum_split_correction, clifford_mul_pauli_conjTranspose hC₀, Matrix.mul_smul,
            ← Matrix.mul_assoc, pauli_conjTranspose_mul_self, Matrix.one_mul, Matrix.smul_apply,
            smul_eq_mul]
          ring
        · simp [hB]
      · simp [hA]
    · simp only [corrStine, ↓reduceIte, ite_mul, zero_mul, mul_ite, mul_zero]
      simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hA : jA' = j
      · by_cases hB : jB' = j
        · simp only [hA, hB, ↓reduceIte, teleport1]
          set σ := hC₁.xpart (lblA j) (lblB j)
          set τ := hC₁.zpart (lblA j) (lblB j)
          have e : ∀ x x₁, corrFn hC₀ hC₁ Sum.inl true j oA x *
              corrFn hC₀ hC₁ Sum.inr true j oB x₁ *
              (bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) *
                C₀ ((sumSplit ιA ιB).symm (dA, dB)) (lblC j) *
                (C₁ * (pauli (lblA j) (lblB j))ᴴ) ((sumSplit ιA ιB).symm (x, x₁)) q) =
              (bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) *
                C₀ ((sumSplit ιA ιB).symm (dA, dB)) (lblC j)) *
              ((pauli (fun i => σ (Sum.inl i)) (fun i => τ (Sum.inl i)))ᴴ oA x *
                ((pauli (fun i => σ (Sum.inr i)) (fun i => τ (Sum.inr i)))ᴴ oB x₁ *
                  (C₁ * (pauli (lblA j) (lblB j))ᴴ) ((sumSplit ιA ιB).symm (x, x₁)) q)) := by
            intro x x₁
            simp only [corrFn, ↓reduceIte, σ, τ]
            ring
          rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => e x x₁]
          rw [Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum,
            sum_split_correction, clifford_mul_pauli_conjTranspose hC₁, Matrix.mul_smul,
            ← Matrix.mul_assoc, pauli_conjTranspose_mul_self, Matrix.one_mul, Matrix.smul_apply,
            smul_eq_mul]
          ring
        · simp [hB]
      · simp [hA]

  · have hs := bellScale_mul_self (ι := Qb ιA ιB)
    have hN : (Fintype.card (Qb ιA ιB → Fin 2) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hcard : (Fintype.card (Kb ιA ιB → Fin 2) : ℂ) =
        (Fintype.card (Qb ιA ιB → Fin 2) : ℂ) ^ 3 := by
      simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
      push_cast
      ring
    have hcol : ∀ (C : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ), Cᴴ * C = 1 →
        ∀ c, ∑ dA, ∑ dB, star (C ((sumSplit ιA ιB).symm (dA, dB)) c) *
          C ((sumSplit ιA ιB).symm (dA, dB)) c = 1 := fun C hC c => by
      have := congrFun (congrFun hC c) c
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at this
      rw [← this, ← Equiv.sum_comp (sumSplit ιA ιB).symm, Fintype.sum_prod_type]
    have hph : ∀ (C : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ) (hC : IsClifford C) j,
        star (zsign (dot (lblB j) (lblA j)) * hC.phase (lblA j) (lblB j)) *
          (zsign (dot (lblB j) (lblA j)) * hC.phase (lblA j) (lblB j)) = 1 := fun C hC j => by
      have h1 := hC.phase_unimodular (lblA j) (lblB j)
      have h2 := zsign_mul_self (dot (lblB j) (lblA j))
      rw [star_mul', star_zsign]
      linear_combination (zsign (dot (lblB j) (lblA j)) * zsign (dot (lblB j) (lblA j))) * h1 + h2
    simp only [star_ite', star_zero, mul_ite, mul_zero, ite_mul, zero_mul,
      Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton]
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have e : ∀ (P c : ℂ), star (bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) *
        P * c) * (bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) * bellScale (Qb ιA ιB) * P * c) =
        (Fintype.card (Qb ιA ιB → Fin 2) : ℂ)⁻¹ ^ 3 * (star P * P) * (star c * c) := by
      intro P c
      simp only [star_mul', star_bellScale, ← hs]
      ring
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, e, hph, ← Finset.mul_sum,
      hcol C₀ hC₀.1, hcol C₁ hC₁.1, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcard] <;> field_simp


theorem isChannel_unitaryTarget {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : C₀ᴴ * C₀ = 1) (hC₁ : C₁ᴴ * C₁ = 1) (b : Bool) :
    IsChannel (unitaryTarget C₀ C₁ b) := by
  rw [unitaryTarget_eq]
  refine isChannel_adConj ?_
  refine IsIsometry.mul ?_ (isIsometry_dropUnit _)
  cases b
  · exact (show IsIsometry C₀ from hC₀).submatrix_equiv _ (Equiv.refl _)
  · exact (show IsIsometry C₁ from hC₁).submatrix_equiv _ (Equiv.refl _)

set_option synthInstance.maxSize 1000 in
/-- **`f`-measure`(B_{QB} ⊗ I_C, B_{QC} ⊗ I_B)` ⇒ `f`-unitary`(C₀, C₁)`**: error preserved,
one oracle use, no further resource. -/
theorem cliffordMeasure_to_cliffordUnitary
    {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ} (hC₀ : IsClifford C₀)
    (hC₁ : IsClifford C₁)
    {O : ControlledNLQC X Y (Kb ιA ιB → Fin 2) Unit (Kb ιA ιB → Fin 2) (Kb ιA ιB → Fin 2)}
    {f : X → Y → Bool} {δ : ℝ}
    (hO : ImplementsControlled O f (measureCliff (bellSwitch0 ιA ιB) (bellSwitch1 ιA ιB)) δ) :
    ImplementsControlled (cliffUnitary hC₀ hC₁ O f) f (unitaryTarget C₀ C₁) δ := by
  intro x y
  rw [channel_cliffUnitary, ← cliffUnitary_exact hC₀ hC₁ (f x y), cuCtx, cuCtx]
  have hS : IsChannel ((channelOf (aliceLocalStine (sendIso (ιA := ιA) (ιB := ιB)))).comp
      (ptraceB ((Qb ιA ιB → Fin 2) × (Qb ιA ιB → Fin 2)) Unit)) := by
    rw [ptraceB_eq_channelOf]
    exact (isChannel_channelOf (isIsometry_sendIso.submatrix_equiv
      (Equiv.prodAssoc _ _ _) (Equiv.refl _))).comp (isChannel_channelOf isIsometry_one)
  refine (diamondError_channel_comp_le ((isChannel_channelOf (isIsometry_corrStine _
      (corrFn_unitary hC₀ hC₁ _ _))).kronMap (isChannel_channelOf (isIsometry_corrStine _
      (corrFn_unitary hC₀ hC₁ _ _)))) _ _).trans
    ((diamondError_comp_channel_le (isChannel_adConj ((isIsometry_cuEncoder hC₀.1 hC₁.1).kronecker
      isIsometry_bobUnit)) _ _).trans
    ((diamondError_channel_comp_le (isChannel_reindexMap _) _ _).trans
    ((diamondError_comp_channel_le (isChannel_reindexMap _) _ _).trans
    ((diamondError_kronMap_le hS (isChannel_measureCliff isClifford_bellSwitch0.2.1
      isClifford_bellSwitch1.2.1 _)).trans ?_))))
  rw [diamondError_self, add_zero]
  exact hO x y

/-- **`thm:fcliffordunitary` (`f`-Bell ⇒ `f`-unitary(Clifford))**: for Clifford `C₀, C₁` on
`n = |ιA| + |ιB|` qubits (Alice outputting `ιA`, Bob `ιB`), `3n` copies of an `f`-Bell protocol
with error `δ` give `f`-unitary`(C₀, C₁)` with error `3n δ`. -/
theorem fBell_to_cliffordUnitary {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁)
    {P : ControlledNLQC X Y (Fin 2 × Fin 2) Unit (Fin 2 × Fin 2) (Fin 2 × Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hP : ImplementsControlled P f (measureBell Unit) δ) :
    ImplementsControlled (cliffUnitary hC₀ hC₁ (cliffMeasure isClifford_bellSwitch0
        isClifford_bellSwitch1 (bellFamily (ι := Kb ιA ιB) P) f) f) f (unitaryTarget C₀ C₁)
      (3 * (Fintype.card ιA + Fintype.card ιB) * δ) := by
  have h := cliffordMeasure_to_cliffordUnitary hC₀ hC₁
    (fBell_to_cliffordMeasure isClifford_bellSwitch0 isClifford_bellSwitch1 hP)
  have hk : (Fintype.card (Kb ιA ιB) : ℝ) = 3 * (Fintype.card ιA + Fintype.card ιB) := by
    simp only [Fintype.card_sum]
    push_cast
    ring
  rwa [hk] at h

end NLQC.Papers.BluhmBeyondClifford
