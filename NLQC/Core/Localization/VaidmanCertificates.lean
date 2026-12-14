module

public import NLQC.Core.Localization.VaidmanShapes

@[expose] public section

/-!
# Certified gauges and targets for pairs of shapes

Source: Pauwels et al., arXiv:2408.00831v2, `app:vaidman`.

A **target** `τ` (`Target`) is the exact basis `M_τ = (I ⊗ U) S M_i P` (`Target.M`) built from a
representative `M_i = n^{-1/2} repHat i`, a single-qubit unitary `U = 2^{-h/2} bobHat u`, the
party swap `S` (or the identity) and a permutation `P`; it is equivalent to `M_i`
(`Target.basisEquiv`), and `N_σ(M_τ) = sc⁻¹ T_σ` with exact `T_σ` (`Target.bobN_M`).

A **leaf** (`Leaf`) gives a gauge `D = diag(κ_c x^{g_c})` and a target. `pairCheck` checks a
certificate for the equations of a pair of shapes whose leaves satisfy
`D† N_X D = N_X(M_τ)` and `D† N_Z D = N_Z(M_τ)` entrywise (`checkLeaf`). Then every unitary
`M` whose `(N_X, N_Z)` have these shapes is equivalent to the target of some leaf
(`classify_pair`), by the uniqueness of the intertwiner.
-/

namespace NLQC.Core

open Matrix NLQC.Math NLQC.Math.ZOmega VaidmanData
open scoped Kronecker

local notation "Q2" => Fin 2 × Fin 2

instance : Star ZOmega := ⟨ZOmega.conj⟩

theorem ZOmega.star_def' (x : ZOmega) : star x = ZOmega.conj x := rfl

/-! ### Exact matrices -/

/-- A `4 × 4` matrix from its row lists (indices `2a + b`). -/
def matOfList (l : List (List ZOmega)) : Matrix Q2 Q2 ZOmega :=
  of fun r c => (l.getD (q2idx r) []).getD (q2idx c) 0

/-- A `2 × 2` matrix from its row lists. -/
def mat2OfList (l : List (List ZOmega)) : Matrix (Fin 2) (Fin 2) ZOmega :=
  of fun r c => (l.getD r.val []).getD c.val 0

/-- `√n M_i`. -/
def repHat (i : ℕ) : Matrix Q2 Q2 ZOmega := matOfList (repHatList.getD i [])

/-- `n` of `M_i`. -/
def repNorm (i : ℕ) : ℕ := repNormList.getD i 1

/-- `√2^h U`. -/
def bobHat (u : ℕ) : Matrix (Fin 2) (Fin 2) ZOmega := mat2OfList (bobHatList.getD u [])

/-- `h` of `U`. -/
def bobH (u : ℕ) : ℕ := bobHList.getD u 0

/-- The permutation matrix with `P (π c) c = 1`. -/
def permZ (π : List ℕ) : Matrix Q2 Q2 ZOmega :=
  of fun r c => if q2idx r = π.getD (q2idx c) 0 then 1 else 0

/-- The party swap. -/
def swapZ : Matrix Q2 Q2 ZOmega := of fun r c => if r = (c.2, c.1) then 1 else 0

/-- The complex matrix of an exact matrix. -/
noncomputable abbrev cpx {m n : Type*} (A : Matrix m n ZOmega) : Matrix m n ℂ := A.map toCHom

theorem cpx_mul {l m n : Type*} [Fintype m] (A : Matrix l m ZOmega) (B : Matrix m n ZOmega) :
    cpx (A * B) = cpx A * cpx B := Matrix.map_mul

theorem cpx_ct {m n : Type*} (A : Matrix m n ZOmega) : cpx Aᴴ = (cpx A)ᴴ := by
  ext i j; simp [cpx, ZOmega.star_def', toC_conj]

theorem cpx_one {n : Type*} [DecidableEq n] : cpx (1 : Matrix n n ZOmega) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem cpx_smul_nat {m n : Type*} (k : ℕ) (A : Matrix m n ZOmega) :
    cpx ((k : ZOmega) • A) = (k : ℂ) • cpx A := by
  ext i j; simp [cpx, toC_mul]

theorem cpx_swapZ : cpx swapZ = swapGate (Fin 2) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [cpx, swapZ, swapGate, map_apply, of_apply]
  split_ifs <;> simp

theorem cpx_kronecker {m n m' n' : Type*} (A : Matrix m n ZOmega) (B : Matrix m' n' ZOmega) :
    cpx (A ⊗ₖ B) = cpx A ⊗ₖ cpx B := kronecker_map toCHom A B

theorem cpx_pauliWR (s : Fin 2 × Fin 2) : cpx (pauliWR s : Matrix (Fin 2) (Fin 2) ZOmega) =
    pauliW s := pauliWR_map toCHom s

/-! ### List-based exact matrix operations (fast to evaluate) -/

/-- Product by list sums. -/
def mulQ (A B : Matrix Q2 Q2 ZOmega) : Matrix Q2 Q2 ZOmega :=
  of fun r c => (allQ2.map fun k => A r k * B k c).sum

theorem mulQ_eq (A B : Matrix Q2 Q2 ZOmega) : mulQ A B = A * B := by
  refine Matrix.ext fun r c => ?_
  simp only [mulQ, of_apply, Matrix.mul_apply]
  exact sum_allQ2 (fun k => A r k * B k c)

/-- `2 × 2` product. -/
def mul2 (A B : Matrix (Fin 2) (Fin 2) ZOmega) : Matrix (Fin 2) (Fin 2) ZOmega :=
  of fun r c => A r 0 * B 0 c + A r 1 * B 1 c

theorem mul2_eq (A B : Matrix (Fin 2) (Fin 2) ZOmega) : mul2 A B = A * B := by
  refine Matrix.ext fun r c => ?_
  simp [mul2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Entrywise equality test. -/
def eqQ (A B : Matrix Q2 Q2 ZOmega) : Bool := allQ2.all fun r => allQ2.all fun c => A r c == B r c

theorem eqQ_iff {A B : Matrix Q2 Q2 ZOmega} : eqQ A B = true ↔ A = B := by
  simp only [eqQ, allQ2_all, beq_iff_eq]
  exact ⟨fun h => Matrix.ext h, fun h r c => by rw [h]⟩

/-- `2 × 2` equality test. -/
def eq2 (A B : Matrix (Fin 2) (Fin 2) ZOmega) : Bool :=
  [0, 1].all fun r : Fin 2 => [0, 1].all fun c : Fin 2 => A r c == B r c

theorem eq2_iff {A B : Matrix (Fin 2) (Fin 2) ZOmega} : eq2 A B = true ↔ A = B := by
  simp only [eq2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine Matrix.ext fun r c => ?_
    fin_cases r <;> fin_cases c <;> assumption
  · rintro rfl; simp

/-- Row-monomiality test. -/
def rowMonoQ (A : Matrix Q2 Q2 ZOmega) : Bool :=
  allQ2.all fun z => allQ2.any fun z' => allQ2.all fun w => w == z' || A z w == 0

theorem rowMonoQ_spec {A : Matrix Q2 Q2 ZOmega} (h : rowMonoQ A = true) : IsRowMonomialR A := by
  intro z
  simp only [rowMonoQ, allQ2_all, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨z', _, hz'⟩ := h z
  exact ⟨z', fun w => by simpa using hz' w⟩

/-! ### Targets -/

/-- A target `(I ⊗ U) S M_i P`. -/
structure Target where
  rep : ℕ
  swap : Bool
  bob : ℕ
  perm : ℕ
  deriving Inhabited

namespace Target

/-- The exact matrix `√(n 2^h) (I ⊗ U) S M_i P`. -/
def R (τ : Target) : Matrix Q2 Q2 ZOmega :=
  mulQ (mulQ (mulQ ((1 : Matrix (Fin 2) (Fin 2) ZOmega) ⊗ₖ bobHat τ.bob)
    (if τ.swap then swapZ else 1)) (repHat τ.rep)) (permZ (permList.getD τ.perm []))

/-- The scale `n 2^h`. -/
def sc (τ : Target) : ℕ := repNorm τ.rep * 2 ^ bobH τ.bob

/-- `T_σ = R† (I ⊗ σ) R`. -/
def T (τ : Target) (σ : Matrix (Fin 2) (Fin 2) ZOmega) : Matrix Q2 Q2 ZOmega :=
  mulQ (mulQ τ.Rᴴ ((1 : Matrix (Fin 2) (Fin 2) ZOmega) ⊗ₖ σ)) τ.R

/-- The exact identities of a target. -/
def valid (τ : Target) : Bool :=
  eq2 (mul2 (bobHat τ.bob)ᴴ (bobHat τ.bob)) (((2 ^ bobH τ.bob : ℕ) : ZOmega) • 1) &&
    eqQ (mulQ (repHat τ.rep)ᴴ (repHat τ.rep)) (((repNorm τ.rep : ℕ) : ZOmega) • 1) &&
    decide (0 < repNorm τ.rep) &&
    eqQ (mulQ (permZ (permList.getD τ.perm []))ᴴ (permZ (permList.getD τ.perm []))) 1 &&
    rowMonoQ (permZ (permList.getD τ.perm []))

/-- The target basis. -/
noncomputable def M (τ : Target) : Matrix Q2 Q2 ℂ := ((Real.sqrt τ.sc)⁻¹ : ℂ) • cpx τ.R

end Target

/-- The representative `M_i = n^{-1/2} repHat i`. -/
noncomputable def repC (i : ℕ) : Matrix Q2 Q2 ℂ := ((Real.sqrt (repNorm i))⁻¹ : ℂ) • cpx (repHat i)

theorem smul_cpx_mem_unitary {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ} (hk : 0 < k)
    {A : Matrix n n ZOmega} (h : Aᴴ * A = (k : ZOmega) • 1) :
    ((Real.sqrt k)⁻¹ : ℂ) • cpx A ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_smul, star_eq_conjTranspose, ← cpx_ct, Matrix.smul_mul,
    Matrix.mul_smul, ← cpx_mul, h, cpx_smul_nat, cpx_one, smul_smul, smul_smul]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : star ((Real.sqrt k)⁻¹ : ℂ) * ((Real.sqrt k)⁻¹ : ℂ) * (k : ℂ) = 1 := by
    rw [show star ((Real.sqrt k)⁻¹ : ℂ) = ((Real.sqrt k)⁻¹ : ℂ) from by
      rw [← Complex.ofReal_inv]; exact Complex.conj_ofReal _]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hk'.le]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hk'.ne')
  rw [this, one_smul]

namespace Target

variable {τ : Target}

theorem valid_spec (h : τ.valid = true) :
    (bobHat τ.bob)ᴴ * bobHat τ.bob = ((2 ^ bobH τ.bob : ℕ) : ZOmega) • 1 ∧
      (repHat τ.rep)ᴴ * repHat τ.rep = ((repNorm τ.rep : ℕ) : ZOmega) • 1 ∧ 0 < repNorm τ.rep ∧
      (permZ (permList.getD τ.perm []))ᴴ * permZ (permList.getD τ.perm []) = 1 ∧
      IsRowMonomialR (permZ (permList.getD τ.perm [])) := by
  simp only [valid, Bool.and_eq_true, eq2_iff, eqQ_iff, mul2_eq, mulQ_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, rowMonoQ_spec h.2⟩

theorem sc_pos (h : τ.valid = true) : 0 < τ.sc :=
  Nat.mul_pos (valid_spec h).2.2.1 (pow_pos two_pos _)

/-- The Bob unitary `U = 2^{-h/2} bobHat u`. -/
noncomputable def U (τ : Target) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt (2 ^ bobH τ.bob : ℕ))⁻¹ : ℂ) • cpx (bobHat τ.bob)

theorem U_mem (h : τ.valid = true) : τ.U ∈ unitaryGroup (Fin 2) ℂ :=
  smul_cpx_mem_unitary (pow_pos two_pos _) (valid_spec h).1

theorem repC_mem (h : τ.valid = true) : repC τ.rep ∈ unitaryGroup Q2 ℂ :=
  smul_cpx_mem_unitary (valid_spec h).2.2.1 (valid_spec h).2.1

theorem perm_monomial (h : τ.valid = true) :
    IsMonomialUnitary (cpx (permZ (permList.getD τ.perm []))) := by
  refine ⟨?_, (valid_spec h).2.2.2.2.map toCHom⟩
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ← cpx_ct, ← cpx_mul, (valid_spec h).2.2.2.1,
    cpx_one]

theorem M_eq : τ.M = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ τ.U) *
    swapIf τ.swap * repC τ.rep * cpx (permZ (permList.getD τ.perm [])) := by
  have hS : cpx (if τ.swap then swapZ else 1) = swapIf τ.swap := by
    cases τ.swap
    · simp [swapIf]
    · simp [swapIf, cpx_swapZ]
  rw [M, R, mulQ_eq, mulQ_eq, mulQ_eq, cpx_mul, cpx_mul, cpx_mul, cpx_kronecker, cpx_one, hS, U,
    repC, kronecker_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [sc, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_inv]

/-- Targets are equivalent to their representatives. -/
theorem basisEquiv (h : τ.valid = true) : BasisEquiv (repC τ.rep) τ.M :=
  ⟨1, τ.U, τ.swap, _, one_mem _, U_mem h, perm_monomial h, M_eq⟩

theorem M_mem (h : τ.valid = true) : τ.M ∈ unitaryGroup Q2 ℂ := by
  rw [M_eq]
  have hS : swapIf τ.swap ∈ unitaryGroup Q2 ℂ := by
    cases τ.swap
    · exact one_mem _
    · exact swapGate_mem_unitaryGroup
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (kronecker_mem_unitaryGroup (one_mem _) (U_mem h)) hS) (repC_mem h)) (perm_monomial h).1

theorem bobN_M (σ : Matrix (Fin 2) (Fin 2) ZOmega) :
    bobN τ.M (cpx σ) = ((τ.sc : ℂ)⁻¹) • cpx (τ.T σ) := by
  have hr : star ((Real.sqrt τ.sc)⁻¹ : ℂ) = ((Real.sqrt τ.sc)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv]; exact Complex.conj_ofReal _
  rw [bobN, M, T, mulQ_eq, mulQ_eq, star_smul, hr, star_eq_conjTranspose, ← cpx_ct, cpx_mul,
    cpx_mul, cpx_kronecker,
    cpx_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast; rfl

end Target

/-! ### Leaves -/

/-- Check one entry `conj(κ_r) κ_c (N)_{rc} x^{g_c - g_r} = tgt / sc`. -/
def checkEntry (rs : List Rule) (κr κc : ZOmega) (gr gc : Expo) (P : Poly) (sc tgt : ZOmega) :
    Bool :=
  match P with
  | [] => tgt == 0
  | [(a0, e)] =>
    let t := reduceTerm rs (ZOmega.conj κr * κc * a0, 1, eadd (esub e gr) gc)
    t.2.2.all (· == 0) && sc * t.1 == tgt * t.2.1
  | _ => false

/-- A leaf: a gauge `κ, g` and a target. -/
structure Leaf where
  kap : List ZOmega
  g : List Expo
  tgt : Target
  deriving Inhabited

/-- `κ_c`. -/
def Leaf.kapAt (L : Leaf) (c : Q2) : ZOmega := L.kap.getD (q2idx c) 0

/-- `g_c`. -/
def Leaf.gAt (L : Leaf) (c : Q2) : Expo := L.g.getD (q2idx c) []

/-- Check a leaf for the shapes `A`, `B` with classes `kX`, `kZ`. -/
def checkLeaf (A B : SMat) (kX kZ : ℕ) (rs : List Rule) (L : Leaf) : Bool :=
  L.tgt.valid && allQ2.all (fun c => L.kapAt c * ZOmega.conj (L.kapAt c) == 1) &&
    allQ2.all fun r => allQ2.all fun c =>
      checkEntry rs (L.kapAt r) (L.kapAt c) (L.gAt r) (L.gAt c) (A r c) (L.tgt.sc : ZOmega)
          (sqrtClass kX * L.tgt.T (pauliWR (1, 0)) r c) &&
        checkEntry rs (L.kapAt r) (L.kapAt c) (L.gAt r) (L.gAt c) (B r c) (L.tgt.sc : ZOmega)
          (sqrtClass kZ * L.tgt.T (pauliWR (0, 1)) r c)

/-- Check a certificate for the pair of shapes `(jX, jZ)`. -/
def pairCheck (jX jZ : List ℕ) (cert : Cert) (leaves : List Leaf) : Bool :=
  uniformClass jX (classOf (shapeCol jX (0, 0))) &&
    uniformClass jZ (classOf (shapeCol jZ (0, 0))) &&
    Cert.check (pairEqs (shapeSym jX 0) (shapeSym jZ 4))
      (fun rs ℓ => decide (ℓ < leaves.length) &&
        checkLeaf (shapeSym jX 0) (shapeSym jZ 4) (classOf (shapeCol jX (0, 0)))
          (classOf (shapeCol jZ (0, 0))) rs (leaves.getD ℓ default)) [] cert

section Soundness

variable {x : ℕ → ℂ}

theorem mono_zeros : ∀ (e : Expo) (k : ℕ), e.all (· == 0) = true → monoExpo x e k = 1
  | [], _, _ => rfl
  | a :: e, k, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [monoExpo, h.1, zpow_zero, one_mul, mono_zeros e (k + 1) h.2]

theorem norm_mono (hx : ∀ k, ‖x k‖ = 1) : ∀ (e : Expo) (k : ℕ), ‖monoExpo x e k‖ = 1
  | [], _ => by simp [monoExpo]
  | a :: e, k => by rw [monoExpo, norm_mul, norm_zpow, hx k, _root_.one_zpow, one_mul, norm_mono hx e]

theorem checkEntry_sound (hx : ∀ k, ‖x k‖ = 1) {rs : List Rule} (hrs : ∀ r ∈ rs, r.Sound x)
    {κr κc : ZOmega} {gr gc : Expo} {P : Poly} {sc tgt : ZOmega} (hsc : toC sc ≠ 0)
    (h : checkEntry rs κr κc gr gc P sc tgt = true) :
    star (toC κr * monoExpo x gr 0) * Poly.eval x P * (toC κc * monoExpo x gc 0) = toC tgt / toC sc := by
  have hx0 : ∀ k, x k ≠ 0 := fun k h0 => by
    have := hx k; rw [h0, norm_zero] at this; exact zero_ne_one this
  unfold checkEntry at h
  split at h
  · rw [beq_iff_eq] at h; simp [h]
  · rename_i a0 e
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hz, heq⟩ := h
    have h1 : (1 : ZOmega) ≠ 0 := by decide
    obtain ⟨hd, hv⟩ := reduceTerm_sound hx0 rs hrs (ZOmega.conj κr * κc * a0, 1,
      eadd (esub e gr) gc) h1
    have hd' := toC_ne_zero hd
    simp only [Frac.eval, mono_zeros _ _ hz, mul_one, toC_one, div_one, toC_mul,
      toC_conj] at hv
    have hmono : monoExpo x (eadd (esub e gr) gc) 0 =
        monoExpo x e 0 * star (monoExpo x gr 0) * monoExpo x gc 0 := by
      rw [mono_eadd hx0, mono_esub hx0, star_mono hx, mono_escale hx0, _root_.zpow_neg_one,
        div_eq_mul_inv]
    rw [hmono] at hv
    have hval : toC (reduceTerm rs (ZOmega.conj κr * κc * a0, 1, eadd (esub e gr) gc)).1 /
        toC (reduceTerm rs (ZOmega.conj κr * κc * a0, 1, eadd (esub e gr) gc)).2.1 =
          toC tgt / toC sc := by
      rw [div_eq_div_iff hd' hsc, ← toC_mul, ← toC_mul, mul_comm, heq, mul_comm]
    rw [eval_cons, eval_nil, add_zero, star_mul', ← hval, hv]
    ring
  · simp at h

theorem toC_conj_mul_self {κ : ZOmega} (h : κ * ZOmega.conj κ = 1) : ‖toC κ‖ = 1 := by
  have := congrArg toC h
  rw [toC_mul, toC_conj, toC_one, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at this
  have h2 : ‖toC κ‖ ^ 2 = 1 := by exact_mod_cast this
  nlinarith [norm_nonneg (toC κ)]

theorem conj_sqrtClass (k : ℕ) : star (toC (sqrtClass k)) = toC (sqrtClass k) := by
  rw [← toC_conj]
  congr 1
  unfold sqrtClass
  split_ifs <;> rfl

theorem isMonomialUnitary_diagonal {d : Q2 → ℂ} (hd : ∀ c, ‖d c‖ = 1) :
    IsMonomialUnitary (diagonal d) := by
  refine ⟨?_, fun z => ⟨z, fun w hw => diagonal_apply_ne _ (Ne.symm hw)⟩⟩
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  ext c
  simp only [Pi.star_apply, RCLike.star_def]
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hd c]
  simp

/-- **Classification of a pair of shapes**: if `pairCheck` succeeds, every unitary whose `N_X`
and `N_Z` have the shapes `jX`, `jZ` (with unit phases) is equivalent to the target of a leaf. -/
theorem classify_pair {jX jZ : List ℕ} {cert : Cert} {leaves : List Leaf}
    (h : pairCheck jX jZ cert leaves = true) {M : Matrix Q2 Q2 ℂ} (hM : M ∈ unitaryGroup Q2 ℂ)
    {q s : Q2 → ℂ} (hq : ∀ c, ‖q c‖ = 1) (hs : ∀ c, ‖s c‖ = 1)
    (hX : bobN M pX = shapeMat jX q) (hZ : bobN M pZ = shapeMat jZ s) :
    ∃ L ∈ leaves, BasisEquiv L.tgt.M M := by
  set kX := classOf (shapeCol jX (0, 0))
  set kZ := classOf (shapeCol jZ (0, 0))
  set A := shapeSym jX 0
  set B := shapeSym jZ 4
  simp only [pairCheck, Bool.and_eq_true] at h
  obtain ⟨⟨hkX, hkZ⟩, hc⟩ := h
  set x := pairVar q s
  have hx : ∀ k, ‖x k‖ = 1 := norm_pairVar hq hs
  have hx0 : ∀ k, x k ≠ 0 := fun k h0 => by
    have := hx k; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hA : A.eval x = toC (sqrtClass kX) • bobN M pX := by
    rw [hX]; exact eval_shapeSym (by norm_num) hkX (fun c => pairVar_left q s c)
  have hB : B.eval x = toC (sqrtClass kZ) • bobN M pZ := by
    rw [hZ]; exact eval_shapeSym le_rfl hkZ (fun c => pairVar_right q s c)
  have heqs : ∀ p ∈ pairEqs A B, Poly.eval x p = 0 := by
    refine pairEqs_eval hx ?_ ?_ ?_
    · rw [hA, conjTranspose_smul, conj_sqrtClass, bobN_ct pX_ct]
    · rw [hB, conjTranspose_smul, conj_sqrtClass, bobN_ct pZ_ct]
    · rw [hA, hB, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_smul, mul_comm (toC (sqrtClass kZ)), ← smul_add, bobN_anticomm hM, smul_zero]
  obtain ⟨rs, ℓ, hrs, hleaf⟩ := Cert.check_sound hx _ _ heqs cert [] (by simp) hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hleaf
  obtain ⟨hℓ, hL⟩ := hleaf
  set L := leaves.getD ℓ default
  have hLmem : L ∈ leaves := by
    simp only [L, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hℓ, Option.getD_some]
    exact List.getElem_mem hℓ
  refine ⟨L, hLmem, ?_⟩
  simp only [checkLeaf, Bool.and_eq_true, allQ2_all, beq_iff_eq] at hL
  obtain ⟨⟨hval, hκ⟩, hent⟩ := hL
  have hsc : toC (L.tgt.sc : ZOmega) ≠ 0 := by
    have := Target.sc_pos hval
    rw [show toC (L.tgt.sc : ZOmega) = (L.tgt.sc : ℂ) by simp [toC]]
    exact_mod_cast this.ne'
  -- the gauge
  set d : Q2 → ℂ := fun c => toC (L.kapAt c) * monoExpo x (L.gAt c) 0
  have hd : ∀ c, ‖d c‖ = 1 := fun c => by
    simp only [d, norm_mul, toC_conj_mul_self (hκ c), norm_mono hx, one_mul]
  have hgauge : ∀ (σ : Matrix (Fin 2) (Fin 2) ZOmega) (C : SMat) (k : ℕ),
      C.eval x = toC (sqrtClass k) • bobN M (cpx σ) →
      (∀ r c, checkEntry rs (L.kapAt r) (L.kapAt c) (L.gAt r) (L.gAt c) (C r c)
        (L.tgt.sc : ZOmega) (sqrtClass k * L.tgt.T σ r c) = true) →
      bobN (M * diagonal d) (cpx σ) = bobN L.tgt.M (cpx σ) := by
    intro σ C k hC hchk
    rw [bobN_mul_diagonal, Target.bobN_M]
    ext r c
    have he := checkEntry_sound hx hrs hsc (hchk r c)
    have hCrc : Poly.eval x (C r c) = toC (sqrtClass k) * bobN M (cpx σ) r c := by
      have := congrFun (congrFun hC r) c
      simpa [SMat.eval] using this
    rw [hCrc, toC_mul] at he
    have hk := sqrtClass_ne_zero k
    simp only [star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal, diagonal_mul,
      Matrix.smul_apply, smul_eq_mul, cpx, map_apply, toCHom_apply, Pi.star_apply]
    have hsc' : toC (L.tgt.sc : ZOmega) = (L.tgt.sc : ℂ) := by simp [toC]
    rw [hsc'] at he
    field_simp at he ⊢
    linear_combination he
  have hXg := hgauge (pauliWR (1, 0)) A kX (by rw [cpx_pauliWR]; exact hA)
    (fun r c => ((hent r c)).1)
  have hZg := hgauge (pauliWR (0, 1)) B kZ (by rw [cpx_pauliWR]; exact hB)
    (fun r c => ((hent r c)).2)
  rw [cpx_pauliWR] at hXg hZg
  have hMD : M * diagonal d ∈ unitaryGroup Q2 ℂ :=
    Submonoid.mul_mem _ hM (isMonomialUnitary_diagonal hd).1
  obtain ⟨U, hU, hUeq⟩ := eq_kronecker_one_of_bobN_eq hMD (Target.M_mem hval) hXg hZg
  refine BasisEquiv.symm ⟨U, 1, false, diagonal d, hU, one_mem _, isMonomialUnitary_diagonal hd, ?_⟩
  rw [hUeq]
  simp [swapIf, Matrix.mul_assoc]

end Soundness

end NLQC.Core

/-! ### Exact Bloch-overlap invariants -/

namespace NLQC.Core

open Matrix NLQC.Math NLQC.Math.ZOmega
open scoped Kronecker

/-- The coefficient matrix of column `j` of an exact matrix. -/
def coeffZ (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ZOmega) (j : Fin 2 × Fin 2) :
    Matrix (Fin 2) (Fin 2) ZOmega := of fun a b => R (a, b) j

/-- Exact `tr ρ_A(ψ_j) ρ_A(ψ_k)` (unnormalized). -/
def overlapAZ (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ZOmega) (j k : Fin 2 × Fin 2) : ZOmega :=
  (coeffZ R j * (coeffZ R j)ᴴ * (coeffZ R k * (coeffZ R k)ᴴ)).trace

/-- Exact `tr ρ_B(ψ_j) ρ_B(ψ_k)` (unnormalized). -/
def overlapBZ (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ZOmega) (j k : Fin 2 × Fin 2) : ZOmega :=
  ((coeffZ R j)ᵀ * ((coeffZ R j)ᵀ)ᴴ * ((coeffZ R k)ᵀ * ((coeffZ R k)ᵀ)ᴴ)).trace

/-- Exact power sums, as list sums over `allQ2`. -/
def blochSumZ (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ZOmega) (p : ℕ) : ZOmega :=
  (allQ2.map fun j => (allQ2.map fun k => overlapAZ R j k ^ p).sum).sum +
    (allQ2.map fun j => (allQ2.map fun k => overlapBZ R j k ^ p).sum).sum

theorem cpx_trace (A : Matrix (Fin 2) (Fin 2) ZOmega) : toC A.trace = (cpx A).trace := by
  simp [Matrix.trace, cpx, Fin.sum_univ_two, toC_add]

theorem coeffMat_colOf_smul_cpx (c : ℂ) (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ZOmega)
    (j : Fin 2 × Fin 2) : coeffMat (colOf (c • cpx R) j) = c • cpx (coeffZ R j) := by
  ext a b; simp [coeffMat, colOf, coeffZ, cpx]

/-- **Exact evaluation of the invariants** of `n^{-1/2} R`. -/
theorem blochPowerSum_smul_cpx {n : ℕ} (hn : 0 < n)
    (R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ZOmega) (p : ℕ) :
    blochPowerSum (((Real.sqrt n)⁻¹ : ℂ) • cpx R) p = toC (blochSumZ R p) / (n : ℂ) ^ (2 * p) := by
  have hr : star ((Real.sqrt n)⁻¹ : ℂ) = ((Real.sqrt n)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv]; exact Complex.conj_ofReal _
  have hc : ((Real.sqrt n)⁻¹ : ℂ) * ((Real.sqrt n)⁻¹ : ℂ) = (n : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast; rfl
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hA : ∀ j k, overlapA (((Real.sqrt n)⁻¹ : ℂ) • cpx R) j k =
      toC (overlapAZ R j k) / (n : ℂ) ^ 2 := by
    intro j k
    rw [overlapA, redA, redA, coeffMat_colOf_smul_cpx, coeffMat_colOf_smul_cpx, overlapAZ,
      cpx_trace, cpx_mul, cpx_mul, cpx_mul, cpx_ct, cpx_ct]
    simp only [conjTranspose_smul, hr, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
      smul_eq_mul]
    rw [hc]
    field_simp
  have hB : ∀ j k, overlapB (((Real.sqrt n)⁻¹ : ℂ) • cpx R) j k =
      toC (overlapBZ R j k) / (n : ℂ) ^ 2 := by
    intro j k
    rw [overlapB, redB, redB, coeffMat_colOf_smul_cpx, coeffMat_colOf_smul_cpx, overlapBZ,
      cpx_trace, cpx_mul, cpx_mul, cpx_mul, cpx_ct, cpx_ct]
    have ht : ∀ A : Matrix (Fin 2) (Fin 2) ZOmega, cpx Aᵀ = (cpx A)ᵀ := fun A => rfl
    simp only [ht, transpose_smul, conjTranspose_smul, hr, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, trace_smul, smul_eq_mul]
    rw [hc]
    field_simp
  have hsum : ∀ f : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ZOmega,
      toC ((allQ2.map fun j => (allQ2.map fun k => f j k ^ p).sum).sum) =
        ∑ j, ∑ k, toC (f j k) ^ p := by
    intro f
    simp only [sum_allQ2]
    rw [← toCHom_apply, map_sum]
    simp only [map_sum, map_pow, toCHom_apply]
  rw [blochPowerSum, blochSumZ, toC_add, hsum, hsum, add_div, Finset.sum_div, Finset.sum_div]
  simp only [hA, hB, div_pow, Finset.sum_div, ← pow_mul]

end NLQC.Core

namespace NLQC.Core

/-- The embedding of `ℤ[ζ₈]` with its conjugation. -/
noncomputable def ZOmega.embedding : ConjEmbedding NLQC.Math.ZOmega :=
  ⟨NLQC.Math.ZOmega.conj, NLQC.Math.ZOmega.toCHom, NLQC.Math.ZOmega.toC_conj⟩

/-- The representatives as exact bases. -/
def repExact (i : ℕ) : ExactBasis NLQC.Math.ZOmega := ⟨repNorm i, repHat i⟩

theorem repC_eq_exact (i : ℕ) : repC i = (repExact i).M ZOmega.embedding := by
  simp [repC, repExact, ExactBasis.M, ZOmega.embedding, cpx, Complex.ofReal_inv]

end NLQC.Core
