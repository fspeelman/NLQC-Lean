module

public import NLQC.Core.Protocols.CoherentGates
public import NLQC.Core.Unitaries.TwoQubitCore
public import NLQC.Core.Protocols.GateTeleportation
public import NLQC.Papers.BluhmComplexity.Equivalence

@[expose] public section

/-!
# Coherently controlled tasks: `Cf-SWAP`, `Cf-PHASE`, `Cf-Z`, `Cf-PAULI`, `Cf-U`
-/

namespace NLQC.Papers.BluhmComplexity

open Matrix NLQC NLQC.Core NLQC.Core.ControlledNLQC
open scoped Kronecker

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-! ### The tasks -/

/-- **`Cf-U`** with `n` copies of `η` and `m` Bell pairs, diamond error `ε`. -/
def CfUWith {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : X → Y → Bool) (U : Matrix (A × B) (A × B) ℂ) {RA RB : Type} (η : RA × RB → ℂ)
    (n m : ℕ) (ε : ℝ) : Prop :=
  ∃ P : ControlledNLQC Unit Unit (X × A) (Y × B) (X × A) (Y × B),
    ResourcePlus P.resource η n bellRes m ∧ ImplementsUnitary P (cfU f U) ε

/-- **`Cf-PHASE`** with `n` copies of `η` and `m` Bell pairs, diamond error `ε`. -/
def PhaseWith (f : X → Y → Bool) {RA RB : Type} (η : RA × RB → ℂ) (n m : ℕ) (ε : ℝ) : Prop :=
  ∃ P : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit),
    ResourcePlus P.resource η n bellRes m ∧ ImplementsUnitary P (cfPhase f) ε

/-- The `Cf-SWAP` target: `SWAP` of Alice's and Bob's qubits. -/
abbrev swapTarget : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := swapGate (Fin 2)

/-- The `Cf-PAULI` target `V Z V†` on Alice's qubit (`V = 1`: `Cf-Z`). -/
abbrev pauliTarget (V : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ :=
  aliceOp (V * pauliZ * Vᴴ)

/-- `D_χ = diag((-1)^{χ(a)})`: a `±1` diagonal on Alice's register. -/
def signDiag {A : Type} [DecidableEq A] (χ : A → Bool) : Matrix A A ℂ :=
  Matrix.diagonal fun a => sgnC (χ a)

theorem pauliZ_eq_signDiag : pauliZ = signDiag fun a : Fin 2 => decide (a = 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, signDiag, sgnC]

/-! ### `Cf-SWAP` ⇒ `Cf-PHASE` -/

/-- `ZX`, which maps `|Φ⁺⟩` to the singlet: `(ZX ⊗ 1)|Φ⁺⟩ = (|01⟩ - |10⟩)/√2`. -/
def zxGate : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

theorem zxGate_conjTranspose_mul : zxGateᴴ * zxGate = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zxGate, Matrix.mul_apply, Fin.sum_univ_two]

theorem zxGate_mul_conjTranspose : zxGate * zxGateᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zxGate, Matrix.mul_apply, Fin.sum_univ_two]

/-- The singlet `(|01⟩ - |10⟩)/√2`. -/
noncomputable def singletVec : Fin 2 × Fin 2 → ℂ :=
  fun r => if r.1 = 0 ∧ r.2 = 1 then ((Real.sqrt 2)⁻¹ : ℂ)
    else if r.1 = 1 ∧ r.2 = 0 then -((Real.sqrt 2)⁻¹ : ℂ) else 0

theorem zx_bell : ((zxGateᴴᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) *ᵥ bellRes) = singletVec := by
  funext ⟨a, c⟩
  fin_cases a <;> fin_cases c <;>
    simp [zxGate, bellRes, singletVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply]

theorem swap_singlet : swapTarget *ᵥ singletVec = -singletVec := by
  funext ⟨a, c⟩
  fin_cases a <;> fin_cases c <;>
    simp [swapGate, singletVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two]

theorem zx_singlet : ((zxGateᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ singletVec) = bellRes := by
  funext ⟨a, c⟩
  fin_cases a <;> fin_cases c <;>
    simp [zxGate, bellRes, singletVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, kroneckerMap_apply, Matrix.one_apply]

/-- **The singlet is the `-1` eigenvector of SWAP**, written for `|Φ⁺⟩` after `ZX`. -/
theorem swap_singlet_eigen (b : Bool) (a c : Fin 2) :
    ∑ a', ∑ c', ((zxGateᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (if b then swapTarget else 1) *
      (zxGateᴴᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)) (a, c) (a', c') * bellRes (a', c') =
      sgnC b * bellRes (a, c) := by
  have e : ∀ (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      ∑ a', ∑ c', M (a, c) (a', c') * bellRes (a', c') = (M *ᵥ bellRes) (a, c) := fun M => by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, zx_bell]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mulVec, zx_singlet, sgnC, one_mul]
  · simp only [↓reduceIte, swap_singlet, Matrix.mulVec_neg, zx_singlet, sgnC, Pi.neg_apply,
      neg_one_mul]

/-- **`lem:cfswapTOcfphase`**: `Cf-SWAP` with `n` copies and `m` Bell pairs gives `Cf-PHASE`
with one more Bell pair (prepared as the singlet, the `-1` eigenstate of SWAP), same error. -/
theorem cfswap_to_cfphase (f : X → Y → Bool) {RA RB : Type} {η : RA × RB → ℂ} {n m : ℕ}
    {ε : ℝ} (h : CfUWith f swapTarget η n m ε) : PhaseWith f η n (m + 1) ε := by
  obtain ⟨P, hR, hP⟩ := h
  have hc := hP.conjTarget (VA := zxGateᴴ) (VB := 1)
    (by rw [conjTranspose_conjTranspose]; exact zxGate_mul_conjTranspose)
    (by rw [conjTranspose_conjTranspose]; exact zxGate_conjTranspose_mul) (by simp) (by simp)
  have he := hc.eigenShared isUnitVector_bellRes (c := fun x y => sgnC (f x y))
    (fun x y a c => swap_singlet_eigen (f x y) a c)
  refine ⟨_, ?_, he⟩
  exact resourcePlus_eigenShared hR isUnitVector_bellRes ResourcePlus.extra

/-! ### `Cf-PAULI` ⇒ `Cf-PHASE` -/

/-- The column `V|a₁⟩` is an eigenvector of `V D_χ V†` with eigenvalue `(-1)^{χ(a₁)}`. -/
theorem conj_signDiag_col {A : Type} [Fintype A] [DecidableEq A] {V : Matrix A A ℂ}
    (hV : Vᴴ * V = 1) (χ : A → Bool) (a₁ : A) (a : A) :
    ∑ a', (V * signDiag χ * Vᴴ) a a' * V a' a₁ = sgnC (χ a₁) * V a a₁ := by
  have e : V * signDiag χ * Vᴴ * V = V * signDiag χ := by
    rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have := congrFun (congrFun e a) a₁
  rw [Matrix.mul_apply] at this
  rw [this]
  simp [signDiag, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]

/-- **`Cf-(V D_χ V†)` ⇒ `Cf-PHASE`**: Alice's target in `V|a₁⟩` with `χ(a₁) = 1`. Same
resource and error. -/
theorem cfdiag_to_phase {A : Type} [Fintype A] [DecidableEq A] (f : X → Y → Bool)
    {V : Matrix A A ℂ} (hV : Vᴴ * V = 1) (χ : A → Bool) {a₁ : A} (ha₁ : χ a₁ = true)
    {RA RB : Type} {η : RA × RB → ℂ} {n m : ℕ} {ε : ℝ}
    (h : CfUWith f (aliceOp (V * signDiag χ * Vᴴ)) η n m ε) : PhaseWith f η n m ε := by
  obtain ⟨P, hR, hP⟩ := h
  have hA : ∑ a, star (V a a₁) * V a a₁ = 1 := by
    have := congrFun (congrFun hV a₁) a₁
    simpa [Matrix.mul_apply] using this
  have hB : ∑ b : Unit, star ((fun _ : Unit => (1 : ℂ)) b) * (fun _ : Unit => (1 : ℂ)) b = 1 := by
    simp
  refine ⟨_, resourcePlus_eigenLocal hR hA hB, hP.eigenLocal hA hB (c := fun x y => sgnC (f x y))
    ?_⟩
  intro x y a b
  have hcol := conj_signDiag_col hV χ a₁ a
  rw [ha₁] at hcol
  cases b
  simp only [Fintype.sum_unique, mul_one]
  rcases Bool.eq_false_or_eq_true (f x y) with hf | hf
  · simp only [hf, ↓reduceIte, aliceOp, kroneckerMap_apply, Matrix.one_apply_eq, mul_one, sgnC]
    rw [hcol]
    simp [sgnC]
  · simp [hf, sgnC, Matrix.one_apply]

/-- **`Cf-PAULI` ⇒ `Cf-PHASE`** (`thm:cfphaseTOcfpauli`, second half): `A'` in `V|1⟩`. -/
theorem cfpauli_to_phase (f : X → Y → Bool) {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    {RA RB : Type} {η : RA × RB → ℂ} {n m : ℕ} {ε : ℝ}
    (h : CfUWith f (pauliTarget V) η n m ε) : PhaseWith f η n m ε := by
  rw [pauliTarget, pauliZ_eq_signDiag] at h
  exact cfdiag_to_phase f hV _ (a₁ := 1) (by simp) h

/-! ### `Cf-PHASE` ⇒ `Cf-PAULI` and `±1` diagonals on Alice's side -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- `Cf-PHASE` for `f(x, y) ∧ χ(a)` is `Cf-D_χ`: the diagonal family of `(-1)^{f ∧ χ}`. -/
theorem diagFam_sign_eq {A : Type} [Fintype A] [DecidableEq A] (f : X → Y → Bool)
    (χ : A → Bool) (x : X) (y : Y) :
    diagFam (fun (xa : X × A) (yu : Y × Unit) => sgnC (f xa.1 yu.1 && χ xa.2)) x y =
      if f x y then aliceOp (signDiag χ) else 1 := by
  rcases Bool.eq_false_or_eq_true (f x y) with hf | hf <;> ext ⟨a, u⟩ ⟨a', u'⟩ <;>
    simp [diagFam, signDiag, sgnC, hf, Matrix.diagonal_apply, kroneckerMap_apply,
      Matrix.one_apply]

/-- **`Cf-PHASE` ⇒ `Cf-(V D_χ V†)`** for any `±1` diagonal `D_χ` on Alice's register and unitary
`V`: one extra Bell pair (`thm:PhaseANDclosure` with Alice's bit `χ(a)`), same error. -/
theorem phase_to_cfdiag {A : Type} [Fintype A] [DecidableEq A] [Inhabited A] [Inhabited X]
    [Inhabited Y] (f : X → Y → Bool) {V : Matrix A A ℂ} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    (χ : A → Bool) {RA RB : Type} {η : RA × RB → ℂ} {n m : ℕ} {ε : ℝ}
    (h : PhaseWith f η n m ε) : CfUWith f (aliceOp (V * signDiag χ * Vᴴ)) η n (m + 1) ε := by
  obtain ⟨P, hR, hP⟩ := h
  have h1 := hP.andAlice (X' := X × A) (Y' := Y × Unit) Prod.fst Prod.fst fun xa => χ xa.2
  have h2 := (ImplementsUnitary.unabsorb (d := fun (xa : X × A) (yu : Y × Unit) =>
    sgnC (f xa.1 yu.1 && χ xa.2)) h1).conjTarget (VA := V) (VB := 1) hV hV' (by simp) (by simp)
  refine ⟨_, ?_, h2.of_eq ?_⟩
  · exact resourcePlus_andAlice hR f _ _ _
  · rw [conjTranspose_one]
    unfold cfU
    congr 1
    funext x y
    rw [diagFam_sign_eq]
    rcases Bool.eq_false_or_eq_true (f x y) with hf | hf
    · simp only [hf, ↓reduceIte, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
        hV', Matrix.one_kronecker_one]

/-- **`Cf-PHASE` ⇒ `Cf-PAULI`** (`thm:cfphaseTOcfpauli`, first half): one extra Bell pair. -/
theorem phase_to_cfpauli [Inhabited X] [Inhabited Y] (f : X → Y → Bool)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) {RA RB : Type}
    {η : RA × RB → ℂ} {n m : ℕ} {ε : ℝ} (h : PhaseWith f η n m ε) :
    CfUWith f (pauliTarget V) η n (m + 1) ε := by
  rw [pauliTarget, pauliZ_eq_signDiag]
  exact phase_to_cfdiag f hV hV' _ h

/-- The multi-controlled `Z` on `k + 1` qubits of Alice, `C^k Z = diag((-1)^{z₀ ∧ ⋯ ∧ z_k})`. -/
def mczGate (k : ℕ) : Matrix (Fin (k + 1) → Fin 2) (Fin (k + 1) → Fin 2) ℂ :=
  signDiag fun z => decide (∀ i, z i = 1)

/-- **`Cf-PHASE` ⇒ `Cf-C^k Z`** (the `f ∧ z₁ ∧ z₂ ∧ ⋯` remark of Section 4.2): one extra Bell
pair for any number of controls, same error. -/
theorem phase_to_mcz [Inhabited X] [Inhabited Y] (f : X → Y → Bool) (k : ℕ) {RA RB : Type}
    {η : RA × RB → ℂ} {n m : ℕ} {ε : ℝ} (h : PhaseWith f η n m ε) :
    CfUWith f (aliceOp (mczGate k)) η n (m + 1) ε := by
  have := phase_to_cfdiag f (V := 1) (by simp) (by simp) (fun z : Fin (k + 1) → Fin 2 =>
    decide (∀ i, z i = 1)) h
  simpa [mczGate] using this

/-- **`Cf-C^k Z` ⇒ `Cf-PHASE`**: all of Alice's target qubits in `|1⟩`; same resource. -/
theorem mcz_to_phase (f : X → Y → Bool) (k : ℕ) {RA RB : Type} {η : RA × RB → ℂ} {n m : ℕ}
    {ε : ℝ} (h : CfUWith f (aliceOp (mczGate k)) η n m ε) : PhaseWith f η n m ε := by
  refine cfdiag_to_phase f (V := 1) (by simp) (fun z : Fin (k + 1) → Fin 2 =>
    decide (∀ i, z i = 1)) (a₁ := fun _ => 1) (by simp) ?_
  simpa [mczGate] using h

/-! ### `Cf-PHASE` for `f ∧ z₁` is `Cf-Z` -/

/-- **`Cf-PHASE` for `f(x, y) ∧ χ(a)` (`a` Alice's extra register) is exactly `Cf-D_χ`**, the
register becoming the target: same resource and error. For `χ(z) = z₁ ∧ ⋯ ∧ z_k` this is the
remark of Section 4.2 that `Cf-PHASE` for `f ∧ z₁ ∧ z₂ ∧ ⋯` is `Cf-CZ`, `Cf-CCZ`, …
(`phaseAnd_to_mcz`). -/
theorem phaseAnd_to_cfdiag {A : Type} [Fintype A] [DecidableEq A] (f : X → Y → Bool)
    (χ : A → Bool) {RA RB : Type} {η : RA × RB → ℂ} {n m : ℕ} {ε : ℝ}
    (h : PhaseWith (fun (xa : X × A) (y : Y) => f xa.1 y && χ xa.2) η n m ε) :
    CfUWith f (aliceOp (signDiag χ)) η n m ε := by
  obtain ⟨P, hR, hP⟩ := h
  have h1 := hP.relabel (Equiv.refl _) (Equiv.prodPUnit Y).symm (Equiv.refl _) (Equiv.refl _)
  have h2 := ImplementsUnitary.unabsorb (d := fun (xa : X × A) (yu : Y × Unit) =>
    sgnC (f xa.1 yu.1 && χ xa.2)) h1
  refine ⟨_, ?_, h2.of_eq ?_⟩
  · exact hR
  · unfold cfU
    congr 1
    funext x y
    rw [diagFam_sign_eq f χ x y]

/-- **`Cf-D_χ` is `Cf-PHASE` for `f(x, y) ∧ χ(a)`**: same resource and error. -/
theorem cfdiag_to_phaseAnd {A : Type} [Fintype A] [DecidableEq A] (f : X → Y → Bool)
    (χ : A → Bool) {RA RB : Type} {η : RA × RB → ℂ} {n m : ℕ} {ε : ℝ}
    (h : CfUWith f (aliceOp (signDiag χ)) η n m ε) :
    PhaseWith (fun (xa : X × A) (y : Y) => f xa.1 y && χ xa.2) η n m ε := by
  obtain ⟨P, hR, hP⟩ := h
  have h1 := ImplementsUnitary.absorb (d := fun (xa : X × A) (yu : Y × Unit) =>
    sgnC (f xa.1 yu.1 && χ xa.2)) (hP.of_eq ?_)
  · have h2 := h1.relabel (Equiv.refl _) (Equiv.prodPUnit Y) (Equiv.refl _) (Equiv.refl _)
    exact ⟨_, hR, h2⟩
  · unfold cfU
    congr 1
    funext x y
    rw [diagFam_sign_eq f χ x y]

/-- **`Cf-PHASE` for `f(x, y) ∧ z₁` (`z₁` Alice's bit) is exactly `Cf-Z`** (proof of
`thm:cfphaseTOcfpauli`). -/
theorem phaseAnd_to_cfz (f : X → Y → Bool) {RA RB : Type} {η : RA × RB → ℂ} {n m : ℕ} {ε : ℝ}
    (h : PhaseWith (fun (xz : X × Fin 2) (y : Y) => f xz.1 y && decide (xz.2 = 1)) η n m ε) :
    CfUWith f (pauliTarget 1) η n m ε := by
  have := phaseAnd_to_cfdiag f (fun a : Fin 2 => decide (a = 1)) h
  rwa [pauliTarget, Matrix.one_mul, conjTranspose_one, Matrix.mul_one, pauliZ_eq_signDiag]

/-- **`Cf-Z` is `Cf-PHASE` for `f(x, y) ∧ z₁`**: same resource and error. -/
theorem cfz_to_phaseAnd (f : X → Y → Bool) {RA RB : Type} {η : RA × RB → ℂ} {n m : ℕ} {ε : ℝ}
    (h : CfUWith f (pauliTarget 1) η n m ε) :
    PhaseWith (fun (xz : X × Fin 2) (y : Y) => f xz.1 y && decide (xz.2 = 1)) η n m ε := by
  rw [pauliTarget, Matrix.one_mul, conjTranspose_one, Matrix.mul_one, pauliZ_eq_signDiag] at h
  exact cfdiag_to_phaseAnd f (fun a : Fin 2 => decide (a = 1)) h

/-- **`Cf-PHASE` for `f ∧ z₀ ∧ ⋯ ∧ z_k` is `Cf-C^k Z`** (Section 4.2): same resource and
error. -/
theorem phaseAnd_to_mcz (f : X → Y → Bool) (k : ℕ) {RA RB : Type} {η : RA × RB → ℂ} {n m : ℕ}
    {ε : ℝ} (h : PhaseWith (fun (xz : X × (Fin (k + 1) → Fin 2)) (y : Y) =>
      f xz.1 y && decide (∀ i, xz.2 i = 1)) η n m ε) :
    CfUWith f (aliceOp (mczGate k)) η n m ε :=
  phaseAnd_to_cfdiag f (fun z : Fin (k + 1) → Fin 2 => decide (∀ i, z i = 1)) h

/-! ### The reductions as `def:reduction` with additional Bell pairs -/

/-- `Cf-PHASE` as a task predicate. -/
def phaseTask (f : X → Y → Bool) : (RA RB : Type) → (RA × RB → ℂ) → ℕ → ℕ → ℝ → Prop :=
  fun _ _ η n m ε => PhaseWith f η n m ε

/-- `Cf-U` as a task predicate. -/
def cfUTask {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : X → Y → Bool) (U : Matrix (A × B) (A × B) ℂ) :
    (RA RB : Type) → (RA × RB → ℂ) → ℕ → ℕ → ℝ → Prop :=
  fun _ _ η n m ε => CfUWith f U η n m ε

theorem isResourceReductionPlus_id {F G : (RA RB : Type) → (RA × RB → ℂ) → ℕ → ℕ → ℝ → Prop}
    {β : ℕ} (h : ∀ RA RB η n m ε, F RA RB η n m ε → G RA RB η n (m + β) ε) :
    IsResourceReductionPlus F G 1 β id := by
  refine ⟨fun RA RB η n m ε _ hF => ?_, fun ε hε => hε, Filter.tendsto_id⟩
  rw [one_mul, one_mul]
  exact h RA RB η n m ε hF

/-- **`lem:cfswapTOcfphase`** as a reduction: `(α, β, δ) = (1, 1 Bell pair, ε)`. -/
theorem lem_cfswapTOcfphase (f : X → Y → Bool) :
    IsResourceReductionPlus (cfUTask f swapTarget) (phaseTask f) 1 1 id :=
  isResourceReductionPlus_id fun _ _ _ _ _ _ h => cfswap_to_cfphase f h

/-- **`thm:cfphaseTOcfpauli`**: `Cf-PHASE ⇒ Cf-PAULI` with one Bell pair and `Cf-PAULI ⇒
Cf-PHASE` with none, both with the same error, for every unitary `V` (`Cf-Z`: `V = 1`). -/
theorem thm_cfphaseTOcfpauli [Inhabited X] [Inhabited Y] (f : X → Y → Bool)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) :
    IsResourceReductionPlus (phaseTask f) (cfUTask f (pauliTarget V)) 1 1 id ∧
      IsResourceReductionPlus (cfUTask f (pauliTarget V)) (phaseTask f) 1 0 id :=
  ⟨isResourceReductionPlus_id fun _ _ _ _ _ _ h => phase_to_cfpauli f hV hV' h,
    isResourceReductionPlus_id fun _ _ _ _ _ _ h => cfpauli_to_phase f hV h⟩

/-! ### Appendix `sec:phaseproperties` -/

/-- **`thm:oplusphase`**: resource `η₁ ⊗ η₂`, error `ε₁ + ε₂`. -/
theorem thm_oplusphase [Inhabited X] [Inhabited Y] {f₁ f₂ : X → Y → Bool} {RA RB : Type}
    {η : RA × RB → ℂ} {n m n' m' : ℕ} {ε₁ ε₂ : ℝ} (h₁ : PhaseWith f₁ η n m ε₁)
    (h₂ : PhaseWith f₂ η n' m' ε₂) :
    PhaseWith (fun x y => f₁ x y ^^ f₂ x y) η (n + n') (m + m') (ε₁ + ε₂) := by
  obtain ⟨P, hR, hP⟩ := h₁
  obtain ⟨Q, hR', hQ⟩ := h₂
  exact ⟨_, resourcePlus_scalarMul hR hR', hP.phaseXor hQ⟩

/-- **`thm:PhaseANDclosure`**: `Cf-PHASE` for `f(x, y) ∧ z`, `z` a bit of Bob, from
`Cf-PHASE` for `f` with one extra Bell pair and the same error. -/
theorem thm_PhaseANDclosure [Inhabited X] [Inhabited Y] (f : X → Y → Bool) {RA RB : Type}
    {η : RA × RB → ℂ} {n m : ℕ} {ε : ℝ} (h : PhaseWith f η n m ε) :
    PhaseWith (fun (x : X) (yz : Y × Bool) => f x yz.1 && yz.2) η n (m + 1) ε := by
  obtain ⟨P, hR, hP⟩ := h
  exact ⟨_, resourcePlus_andBob hR f id Prod.fst Prod.snd, hP.andBob id Prod.fst Prod.snd⟩

/-- **`thm:PhaseANDclosure`, Alice's bit**. -/
theorem phaseAndAlice [Inhabited X] [Inhabited Y] (f : X → Y → Bool) {RA RB : Type}
    {η : RA × RB → ℂ} {n m : ℕ} {ε : ℝ} (h : PhaseWith f η n m ε) :
    PhaseWith (fun (xz : X × Bool) (y : Y) => f xz.1 y && xz.2) η n (m + 1) ε := by
  obtain ⟨P, hR, hP⟩ := h
  exact ⟨_, resourcePlus_andAlice hR f Prod.fst id Prod.snd, hP.andAlice Prod.fst id Prod.snd⟩

/-- **`thm:phaseclosure`**: for `g(k, ℓ) = ⊕_{i < m} h_i(k) ∧ h'_i(ℓ)` (rank at most `m`),
`Cf-PHASE` for `f ∧ g` uses `m` copies of the resource for `f` and `2m` further Bell pairs,
error `m ε`. -/
theorem thm_phaseclosure {K L : Type} [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
    [Inhabited X] [Inhabited Y] [Inhabited K] [Inhabited L] (f : X → Y → Bool)
    (h : ℕ → K → Bool) (h' : ℕ → L → Bool) (m : ℕ) {RA RB : Type} {η : RA × RB → ℂ} {n k : ℕ}
    {ε : ℝ} (hf : PhaseWith f η n k ε) :
    PhaseWith (fun (xk : X × K) (yl : Y × L) => f xk.1 yl.1 && rankSum h h' m xk.2 yl.2) η
      (m * n) (m * k + 2 * m) (m * ε) := by
  obtain ⟨P, hR, hP⟩ := hf
  exact ⟨_, resourcePlus_rankClosure hR f h h' m, implementsUnitary_rankClosure hP h h' m⟩

/-! ### Appendix `sec:coherentUproperties` and local unitaries -/

/-- **`thm:tensorproduct`**: `Cf-(U₁ ⊗ U₂)` with resource `η₁ ⊗ η₂`, errors add. -/
theorem thm_tensorproduct [Inhabited X] [Inhabited Y] {A₁ B₁ A₂ B₂ : Type} [Fintype A₁]
    [Fintype B₁] [Fintype A₂] [Fintype B₂] [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂]
    [DecidableEq B₂] {f : X → Y → Bool} {U₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ}
    {U₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ} (hU₁ : IsIsometry U₁) {RA RB : Type} {η : RA × RB → ℂ}
    {n m n' m' : ℕ} {ε₁ ε₂ : ℝ} (h₁ : CfUWith f U₁ η n m ε₁) (h₂ : CfUWith f U₂ η n' m' ε₂) :
    CfUWith f (pairKron U₁ U₂) η (n + n') (m + m') (ε₁ + ε₂) := by
  obtain ⟨P, hR, hP⟩ := h₁
  obtain ⟨Q, hR', hQ⟩ := h₂
  exact ⟨_, resourcePlus_tensorCtrl hR hR', hP.tensorCtrl hQ hU₁⟩

/-- **`thm:powers`** (commuting unitaries, read as unitaries diagonal in a common orthonormal
basis `V`): `Cf-(U₁ U₂)` with resource `η₁ ⊗ η₂`, errors add. -/
theorem thm_powers [Inhabited X] [Inhabited Y] {A : Type} [Fintype A] [DecidableEq A]
    [Inhabited A] {f : X → Y → Bool} {V : Matrix A A ℂ} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    {μ ν : A → ℂ} (hμ : ∀ a, ‖μ a‖ = 1) {RA RB : Type} {η : RA × RB → ℂ} {n m n' m' : ℕ}
    {ε₁ ε₂ : ℝ} (h₁ : CfUWith f (aliceOp (V * Matrix.diagonal μ * Vᴴ)) η n m ε₁)
    (h₂ : CfUWith f (aliceOp (V * Matrix.diagonal ν * Vᴴ)) η n' m' ε₂) :
    CfUWith f (aliceOp ((V * Matrix.diagonal μ * Vᴴ) * (V * Matrix.diagonal ν * Vᴴ))) η
      (n + n') (m + m') (ε₁ + ε₂) := by
  obtain ⟨P, hR, hP⟩ := h₁
  obtain ⟨Q, hR', hQ⟩ := h₂
  exact ⟨_, resourcePlus_powersCtrl hV hV' hR hR', hP.powersCtrl hV hV' hμ hQ⟩

/-- **Local-unitary invariance of the coherent classes**: `Cf-U` gives
`Cf-((V_A ⊗ V_B) U (V_A ⊗ V_B)†)` with the same resource and error. -/
theorem cfU_localUnitary {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {f : X → Y → Bool} {U : Matrix (A × B) (A × B) ℂ} {VA : Matrix A A ℂ} {VB : Matrix B B ℂ}
    (hA : VAᴴ * VA = 1) (hA' : VA * VAᴴ = 1) (hB : VBᴴ * VB = 1) (hB' : VB * VBᴴ = 1)
    {RA RB : Type} {η : RA × RB → ℂ} {n m : ℕ} {ε : ℝ} (h : CfUWith f U η n m ε) :
    CfUWith f ((VA ⊗ₖ VB) * U * (VAᴴ ⊗ₖ VBᴴ)) η n m ε := by
  obtain ⟨P, hR, hP⟩ := h
  refine ⟨_, ?_, (hP.conjTarget hA hA' hB hB').of_eq (cfU_conj_eq f U hA' hB')⟩
  exact hR

/-! ### Coherent control gives classical control (`remark:coherenttoincoherent`) -/

/-- **`remark:coherenttoincoherent`**: `Cf-U` gives the classically controlled `U^{f(x,y)}`
with the same resource and error. -/
theorem cfU_to_controlled {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {f : X → Y → Bool} {U : Matrix (A × B) (A × B) ℂ} {RA RB : Type} {η : RA × RB → ℂ}
    {n m : ℕ} {ε : ℝ} (h : CfUWith f U η n m ε) :
    ∃ Q : ControlledNLQC X Y A B A B, ResourcePlus Q.resource η n bellRes m ∧
      ImplementsControlled Q f (fun b => adConj (if b then U else 1)) ε := by
  obtain ⟨P, hR, hP⟩ := h
  exact ⟨toControlled P, hR, hP.toControlled⟩

/-- Bob's qubit starts in `|0⟩`. -/
def zeroIn : Matrix (Fin 2) Unit ℂ := Matrix.of fun i _ => if i = 0 then 1 else 0

theorem isIsometry_zeroIn : IsIsometry zeroIn := by
  ext u v
  simp [zeroIn, Matrix.mul_apply]

theorem route_swap_marginal (b : Bool) :
    ((if b then ptraceA (Fin 2) (Fin 2) else ptraceB (Fin 2) (Fin 2)).comp
      (adConj (if b then swapTarget else 1))).comp (adConj ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        zeroIn)) = ptraceB (Fin 2) Unit := by
  cases b <;> ext Z i j <;>
    simp [swapGate, zeroIn, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply] <;>
    fin_cases i <;> fin_cases j <;> simp

/-- **`Cf-SWAP` ⇒ `f`-route** (`remark:coherenttoincoherent` with `remark:routeandSWAP`): same
resource and error; Bob's qubit is prepared in `|0⟩`. -/
theorem cfswap_to_route {f : X → Y → Bool} {RA RB : Type} {η : RA × RB → ℂ} {n m : ℕ} {ε : ℝ}
    (h : CfUWith f swapTarget η n m ε) :
    ∃ Q : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2), ResourcePlus Q.resource η n bellRes m ∧
      IsRoute Q f ε := by
  obtain ⟨Q, hR, hQ⟩ := cfU_to_controlled h
  refine ⟨Q.pre (fun _ => 1) (fun _ => zeroIn) (fun _ => isIsometry_one)
    (fun _ => isIsometry_zeroIn), ?_, fun x y => ?_⟩
  · exact hR
  show diamondError (_ ∘ₗ _) _ ≤ ε
  rw [ControlledNLQC.channel_pre]
  have e := route_swap_marginal (f x y)
  rw [← e, ← LinearMap.comp_assoc]
  refine (diamondError_comp_channel_le (isChannel_adConj (isIsometry_one.kronecker
    isIsometry_zeroIn)) _ _).trans ?_
  have hM : IsChannel (if f x y then ptraceA (Fin 2) (Fin 2) else ptraceB (Fin 2) (Fin 2)) :=
    isChannel_routeMarginal (Q := Fin 2) (f x y)
  exact (diamondError_channel_comp_le hM _ _).trans (hQ x y)

/-- **`Cf-SWAP` ⇒ `f`-route** with the resource of Theorem 1 (`m = 0` Bell pairs). -/
theorem cfswap_routeWith {f : X → Y → Bool} {RA RB : Type} {η : RA × RB → ℂ} {n : ℕ} {ε : ℝ}
    (h : CfUWith f swapTarget η n 0 ε) : RouteWith f η n ε := by
  obtain ⟨Q, hR, hQ⟩ := cfswap_to_route h
  exact ⟨Q, hR.toCopies, hQ⟩

/-- **`Cf-SWAP` ⇒ `f`-measure** (through `f`-route and `lem:frouteTOfmeasure`), `2n` copies. -/
theorem cfswap_measureWith {f : X → Y → Bool} {RA RB : Type} {η : RA × RB → ℂ} {n : ℕ} {ε : ℝ}
    (h : CfUWith f swapTarget η n 0 ε) : MeasureWith f η (2 * n) (2 * ε) :=
  route_measure_arrow (cfswap_routeWith h)

end NLQC.Papers.BluhmComplexity
