module

public import NLQC.Math.MonomialCertificate
public import NLQC.Core.Localization.BasisEquivalence
public import NLQC.Core.Localization.VaidmanData

@[expose] public section

/-!
# Shapes of Bob's Pauli operators in the finite Vaidman hierarchy
-/

namespace NLQC.Core

open Matrix NLQC.Math NLQC.Math.ZOmega VaidmanData
open scoped Kronecker

local notation "Q2" => Fin 2 × Fin 2

/-! ### Indexing -/

/-- The index `2a + b` of `(a, b)`. -/
def q2idx (p : Q2) : ℕ := 2 * p.1.val + p.2.val

/-- The four indices in order. -/
def allQ2 : List Q2 := [(0, 0), (0, 1), (1, 0), (1, 1)]

theorem mem_allQ2 (p : Q2) : p ∈ allQ2 := by
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;> simp [allQ2]

theorem sum_allQ2 {β : Type*} [AddCommMonoid β] (f : Q2 → β) :
    (allQ2.map f).sum = ∑ p, f p := by
  simp [allQ2, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]

theorem allQ2_all {P : Q2 → Bool} : allQ2.all P = true ↔ ∀ p, P p = true := by
  simp only [List.all_eq_true]
  exact ⟨fun h p => h p (mem_allQ2 p), fun h p _ => h p⟩

/-! ### Symbolic matrices -/

/-- A symbolic `4 × 4` matrix of Laurent polynomials. -/
abbrev SMat := Q2 → Q2 → Poly

/-- Product. -/
def SMat.mul (A B : SMat) : SMat := fun r c => allQ2.flatMap fun k => (A r k).mul (B k c)

/-- Sum. -/
def SMat.add (A B : SMat) : SMat := fun r c => A r c ++ B r c

/-- Difference. -/
def SMat.sub (A B : SMat) : SMat := fun r c => A r c ++ (B r c).neg

/-- Conjugate transpose (for unit variables). -/
def SMat.ct (A : SMat) : SMat := fun r c => (A c r).conj

/-- The entries, row by row. -/
def SMat.entries (A : SMat) : List Poly := allQ2.flatMap fun r => allQ2.map fun c => A r c

/-- The value at `x`. -/
noncomputable def SMat.eval (x : ℕ → ℂ) (A : SMat) : Matrix Q2 Q2 ℂ :=
  of fun r c => Poly.eval x (A r c)

section SMatEval

variable {x : ℕ → ℂ}

theorem eval_flatMap {α : Type*} (l : List α) (f : α → Poly) :
    Poly.eval x (l.flatMap f) = (l.map fun a => Poly.eval x (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, eval_append, ih, List.map_cons, List.sum_cons]

theorem SMat.eval_mul (hx : ∀ k, x k ≠ 0) (A B : SMat) :
    (A.mul B).eval x = A.eval x * B.eval x := by
  ext r c
  simp only [SMat.eval, SMat.mul, of_apply, eval_flatMap, NLQC.Math.eval_mul x hx,
    Matrix.mul_apply, sum_allQ2]

theorem SMat.eval_add (A B : SMat) : (A.add B).eval x = A.eval x + B.eval x := by
  ext r c; simp [SMat.eval, SMat.add, eval_append]

theorem SMat.eval_sub (A B : SMat) : (A.sub B).eval x = A.eval x - B.eval x := by
  ext r c; simp [SMat.eval, SMat.sub, eval_append, eval_neg, sub_eq_add_neg]

theorem SMat.eval_ct (hx : ∀ k, ‖x k‖ = 1) (A : SMat) : A.ct.eval x = (A.eval x)ᴴ := by
  ext r c; simp [SMat.eval, SMat.ct, eval_conj x hx]

theorem SMat.mem_entries {A : SMat} {p : Poly} : p ∈ A.entries ↔ ∃ r c, A r c = p := by
  simp only [SMat.entries, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨r, _, c, _, h⟩; exact ⟨r, c, h⟩
  · rintro ⟨r, c, h⟩; exact ⟨r, mem_allQ2 r, c, mem_allQ2 c, h⟩

theorem SMat.eval_entries_eq_zero {A : SMat} (h : A.eval x = 0) :
    ∀ p ∈ A.entries, Poly.eval x p = 0 := by
  intro p hp
  obtain ⟨r, c, rfl⟩ := SMat.mem_entries.mp hp
  simpa [SMat.eval] using congrFun (congrFun h r) c

end SMatEval

/-- The equations of a pair of shapes: `A = A†`, `B = B†`, `AB + BA = 0`. -/
def pairEqs (A B : SMat) : List Poly :=
  (A.sub A.ct).entries ++ (B.sub B.ct).entries ++ ((A.mul B).add (B.mul A)).entries

theorem pairEqs_eval {x : ℕ → ℂ} (hx : ∀ k, ‖x k‖ = 1) {A B : SMat}
    (hA : (A.eval x)ᴴ = A.eval x) (hB : (B.eval x)ᴴ = B.eval x)
    (hAB : A.eval x * B.eval x + B.eval x * A.eval x = 0) :
    ∀ p ∈ pairEqs A B, Poly.eval x p = 0 := by
  have hx0 : ∀ k, x k ≠ 0 := fun k h0 => by
    have := hx k; rw [h0, norm_zero] at this; exact zero_ne_one this
  intro p hp
  simp only [pairEqs, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · refine SMat.eval_entries_eq_zero ?_ p hp
    rw [SMat.eval_sub, SMat.eval_ct hx, hA, sub_self]
  · refine SMat.eval_entries_eq_zero ?_ p hp
    rw [SMat.eval_sub, SMat.eval_ct hx, hB, sub_self]
  · refine SMat.eval_entries_eq_zero ?_ p hp
    rw [SMat.eval_add, SMat.eval_mul hx0, SMat.eval_mul hx0, hAB]

/-! ### Stabilizer states and shapes -/

/-- Entry `r` of the scaled stabilizer state `j`. -/
def stabEntry (j : ℕ) (r : Q2) : ZOmega := (stabHat.getD j []).getD (q2idx r) 0

/-- The support size of state `j`. -/
def classOf (j : ℕ) : ℕ := stabClass.getD j 1

/-- `√k` for `k = 1, 2` and `2` otherwise. -/
def sqrtClass (k : ℕ) : ZOmega := if k = 1 then 1 else if k = 2 then sqrtTwo else ⟨2, 0, 0, 0⟩

theorem sqrtClass_ne_zero (k : ℕ) : toC (sqrtClass k) ≠ 0 := by
  unfold sqrtClass
  split_ifs
  · simp
  · rw [toC_sqrtTwo]; exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  · exact toC_ne_zero (by decide)

/-- The state of column `c` of a shape. -/
def shapeCol (j : List ℕ) (c : Q2) : ℕ := j.getD (q2idx c) 0

/-- The unit exponent of variable `v` (eight variables). -/
def unitE (v : ℕ) : Expo := (List.range 8).map fun k => if k = v then 1 else 0

theorem mono_unitE (x : ℕ → ℂ) {v : ℕ} (hv : v < 8) : monoExpo x (unitE v) 0 = x v := by
  have h8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  interval_cases v <;> simp [unitE, h8, monoExpo]

/-- The symbolic shape matrix with variables `x_{off + c}`. -/
def shapeSym (j : List ℕ) (off : ℕ) : SMat := fun r c =>
  if stabEntry (shapeCol j c) r = 0 then [] else [(stabEntry (shapeCol j c) r, unitE (off + q2idx c))]

/-- The normalized stabilizer state `j`. -/
noncomputable def stabC (j : ℕ) (r : Q2) : ℂ :=
  toC (stabEntry j r) / toC (sqrtClass (classOf j))

/-- The matrix with columns `q_c s_{j_c}`. -/
noncomputable def shapeMat (j : List ℕ) (q : Q2 → ℂ) : Matrix Q2 Q2 ℂ :=
  of fun r c => q c * stabC (shapeCol j c) r

/-- All columns of the shape have support size `k`. -/
def uniformClass (j : List ℕ) (k : ℕ) : Bool := allQ2.all fun c => classOf (shapeCol j c) == k

theorem q2idx_lt (c : Q2) : q2idx c < 4 := by
  obtain ⟨a, b⟩ := c; fin_cases a <;> fin_cases b <;> decide

theorem eval_shapeSym {j : List ℕ} {k off : ℕ} (hoff : off ≤ 4) (hk : uniformClass j k = true)
    {x : ℕ → ℂ} {q : Q2 → ℂ} (hq : ∀ c, x (off + q2idx c) = q c) :
    (shapeSym j off).eval x = toC (sqrtClass k) • shapeMat j q := by
  have hk' := allQ2_all.mp hk
  ext r c
  have hc : classOf (shapeCol j c) = k := by simpa using hk' c
  have hv : off + q2idx c < 8 := by have := q2idx_lt c; omega
  simp only [SMat.eval, shapeSym, shapeMat, stabC, of_apply, Matrix.smul_apply, smul_eq_mul, hc]
  have hs := sqrtClass_ne_zero k
  split_ifs with h0
  · simp [h0]
  · rw [eval_cons, eval_nil, add_zero, mono_unitE x hv, hq c]
    field_simp

/-! ### Pair variables -/

/-- The eight phases of `(N_X, N_Z)` as Laurent variables. -/
def pairVar (q s : Q2 → ℂ) (v : ℕ) : ℂ :=
  [q (0, 0), q (0, 1), q (1, 0), q (1, 1), s (0, 0), s (0, 1), s (1, 0), s (1, 1)].getD v 1

theorem pairVar_left (q s : Q2 → ℂ) (c : Q2) : pairVar q s (0 + q2idx c) = q c := by
  obtain ⟨a, b⟩ := c; fin_cases a <;> fin_cases b <;> rfl

theorem pairVar_right (q s : Q2 → ℂ) (c : Q2) : pairVar q s (4 + q2idx c) = s c := by
  obtain ⟨a, b⟩ := c; fin_cases a <;> fin_cases b <;> rfl

theorem norm_pairVar {q s : Q2 → ℂ} (hq : ∀ c, ‖q c‖ = 1) (hs : ∀ c, ‖s c‖ = 1) (v : ℕ) :
    ‖pairVar q s v‖ = 1 := by
  rcases lt_or_ge v 8 with hv | hv
  · interval_cases v <;> simp [pairVar, hq, hs]
  · rw [pairVar, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; simp

/-! ### Bob's Pauli operators in the frame of `M` -/

/-- `N_σ = M† (I ⊗ σ) M`. -/
def bobN (M : Matrix Q2 Q2 ℂ) (σ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Q2 Q2 ℂ :=
  star M * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ σ) * M

/-- Pauli `X`. -/
def pX : Matrix (Fin 2) (Fin 2) ℂ := pauliW (1, 0)

/-- Pauli `Z`. -/
def pZ : Matrix (Fin 2) (Fin 2) ℂ := pauliW (0, 1)

theorem pX_ct : pXᴴ = pX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pX, pauliW]

theorem pZ_ct : pZᴴ = pZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pZ, pauliW]

theorem pX_mul_pZ : pX * pZ = -(pZ * pX) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pX, pZ, pauliW, Matrix.mul_apply]

theorem bobN_ct {M : Matrix Q2 Q2 ℂ} {σ : Matrix (Fin 2) (Fin 2) ℂ} (hσ : σᴴ = σ) :
    (bobN M σ)ᴴ = bobN M σ := by
  simp only [bobN, conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
    conjTranspose_kronecker, conjTranspose_one, hσ, Matrix.mul_assoc]

theorem bobN_anticomm {M : Matrix Q2 Q2 ℂ} (hM : M ∈ unitaryGroup Q2 ℂ) :
    bobN M pX * bobN M pZ + bobN M pZ * bobN M pX = 0 := by
  have h : M * star M = 1 := (mem_unitaryGroup_iff).mp hM
  have hmul : ∀ σ τ : Matrix (Fin 2) (Fin 2) ℂ, bobN M σ * bobN M τ = bobN M (σ * τ) := by
    intro σ τ
    simp only [bobN, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc M (star M), h, Matrix.one_mul, ← Matrix.mul_assoc
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ σ), ← mul_kronecker_mul, Matrix.one_mul]
  have hneg : ∀ σ : Matrix (Fin 2) (Fin 2) ℂ, bobN M (-σ) = -bobN M σ := by
    intro σ
    have : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (-σ)) = -((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ σ) := by
      ext; simp [kroneckerMap_apply]
    simp only [bobN, this, Matrix.mul_neg, Matrix.neg_mul]
  rw [hmul, hmul, pX_mul_pZ, hneg, neg_add_cancel]

theorem bobN_mul_diagonal (M : Matrix Q2 Q2 ℂ) (σ : Matrix (Fin 2) (Fin 2) ℂ) (D : Matrix Q2 Q2 ℂ) :
    bobN (M * D) σ = star D * bobN M σ * D := by
  simp only [bobN, star_mul, Matrix.mul_assoc]

theorem bobN_kronecker_one {M : Matrix Q2 Q2 ℂ} {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    bobN ((U ⊗ₖ 1) * M) σ = bobN M σ := by
  have h : star U * U = 1 := (mem_unitaryGroup_iff').mp hU
  have key : star (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ σ) *
      (U ⊗ₖ 1) = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ σ := by
    rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      ← star_eq_conjTranspose, h]
  simp only [bobN, star_mul]
  calc star M * star (U ⊗ₖ 1) * (1 ⊗ₖ σ) * ((U ⊗ₖ 1) * M) =
      star M * (star (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ σ) *
        (U ⊗ₖ 1)) * M := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [key]

/-- **Uniqueness of the intertwiner** (`app:vaidman`): two unitaries with the same `N_X` and
`N_Z` differ by a unitary of Alice. -/
theorem eq_kronecker_one_of_bobN_eq {M M' : Matrix Q2 Q2 ℂ} (hM : M ∈ unitaryGroup Q2 ℂ)
    (hM' : M' ∈ unitaryGroup Q2 ℂ) (hX : bobN M pX = bobN M' pX) (hZ : bobN M pZ = bobN M' pZ) :
    ∃ U ∈ unitaryGroup (Fin 2) ℂ, M' = (U ⊗ₖ 1) * M := by
  set V := M' * star M with hV
  have hMM : M * star M = 1 := (mem_unitaryGroup_iff).mp hM
  have hMM' : M' * star M' = 1 := (mem_unitaryGroup_iff).mp hM'
  have hMM'' : star M * M = 1 := (mem_unitaryGroup_iff').mp hM
  have hcomm : ∀ σ, bobN M σ = bobN M' σ →
      V * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ σ) = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ σ) * V := by
    intro σ h
    have h2 : M' * bobN M σ * star M = M' * bobN M' σ * star M := by rw [h]
    simp only [bobN, Matrix.mul_assoc] at h2
    rw [hMM, Matrix.mul_one, ← Matrix.mul_assoc M' (star M'), hMM', Matrix.one_mul] at h2
    rw [hV]
    simpa only [Matrix.mul_assoc] using h2
  have cX := hcomm pX hX
  have cZ := hcomm pZ hZ
  -- entries of `V`
  have eX : ∀ a b : Fin 2, ∀ i j : Fin 2, V (a, i) (b, j + 1) = V (a, i + 1) (b, j) := by
    intro a b i j
    have := congrFun (congrFun cX (a, i)) (b, j)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      pX, pauliW, of_apply, Fin.sum_univ_two] at this
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all
  have eZ : ∀ a b : Fin 2, V (a, 0) (b, 1) = 0 ∧ V (a, 1) (b, 0) = 0 := by
    intro a b
    have h1 := congrFun (congrFun cZ (a, 0)) (b, 1)
    have h2 := congrFun (congrFun cZ (a, 1)) (b, 0)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      pZ, pauliW, of_apply, Fin.sum_univ_two] at h1 h2
    fin_cases a <;> fin_cases b <;>
      (simp at h1 h2 ⊢; exact ⟨by linear_combination -h1 / 2, by linear_combination h2 / 2⟩)
  set U : Matrix (Fin 2) (Fin 2) ℂ := of fun a b => V (a, 0) (b, 0)
  have hVU : V = U ⊗ₖ 1 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [kroneckerMap_apply, Matrix.one_apply, U, of_apply]
    fin_cases i <;> fin_cases j
    · simp
    · simp [(eZ a b).1]
    · simp [(eZ a b).2]
    · have := eX a b 1 0
      simp only [show (1 : Fin 2) + 1 = 0 from rfl, zero_add] at this
      simp [this]
  have hVunit : V ∈ unitaryGroup Q2 ℂ := Submonoid.mul_mem _ hM' (Unitary.star_mem hM)
  refine ⟨U, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff']
    have h := (mem_unitaryGroup_iff').mp hVunit
    rw [hVU, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, ←
      mul_kronecker_mul, Matrix.one_mul] at h
    ext a b
    have := congrFun (congrFun h (a, 0)) (b, 0)
    simpa [kroneckerMap_apply, Matrix.one_apply, star_eq_conjTranspose] using this
  · rw [← hVU, hV, Matrix.mul_assoc, hMM'', Matrix.mul_one]

end NLQC.Core
