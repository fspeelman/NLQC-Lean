module

public import NLQC.Core.Games.ParallelPMRoutingFlag

@[expose] public section

/-!
# Adding a phase-covariant round to a parallel prepare-and-measure strategy
-/

-- The laboratories have five function-type registers; their decidable equality needs a larger
-- instance-search size than the default.
set_option synthInstance.maxSize 512

namespace NLQC.Core.CloningGame.PMExtend

open Matrix NLQC NLQC.Math NLQC.Core.DecoderScore NLQC.Core.BoundedWorkspace
open scoped ComplexOrder Kronecker

variable {m : ℕ} {EA EB : Type} [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]

theorem fin_succ_fun_eq_iff {α : Type} (b b' : Fin (m + 1) → α) :
    b = b' ↔ b 0 = b' 0 ∧ Fin.tail b = Fin.tail b' := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, ht⟩
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun ht j

variable (m EA EB) in
/-- Splitting off round `0`: `Lab_{m+1} ≃ Lab_m × ((O_A, O_B), R)`. -/
def labSplit : Lab (Fin 2) (m + 1) EA EB ≃ Lab (Fin 2) m EA EB × TestIndex where
  toFun g := ((((Fin.tail g.1.1.1, g.1.1.2), (Fin.tail g.1.2.1, g.1.2.2)), Fin.tail g.2),
    ((g.1.1.1 0, g.1.2.1 0), g.2 0))
  invFun p := (((Fin.cons p.2.1.1 p.1.1.1.1, p.1.1.1.2), (Fin.cons p.2.1.2 p.1.1.2.1, p.1.1.2.2)),
    Fin.cons p.2.2 p.1.2)
  left_inv g := by
    obtain ⟨⟨⟨a, ea⟩, ⟨b, eb⟩⟩, r⟩ := g
    simp only [Fin.cons_self_tail]
  right_inv p := by
    obtain ⟨⟨⟨⟨a, ea⟩, ⟨b, eb⟩⟩, r⟩, ⟨⟨a0, b0⟩, r0⟩⟩ := p
    simp only [Fin.tail_cons, Fin.cons_zero]

omit [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB] in
theorem labSplit_apply (g : Lab (Fin 2) (m + 1) EA EB) :
    labSplit m EA EB g = ((((Fin.tail g.1.1.1, g.1.1.2), (Fin.tail g.1.2.1, g.1.2.2)),
      Fin.tail g.2), ((g.1.1.1 0, g.1.2.1 0), g.2 0)) := rfl

variable (m EA) in
/-- Splitting off round `0` of one laboratory: `(a, e) ↦ ((a_{1..m}, e), a₀)`. -/
def partySplit (E : Type) : (Fin (m + 1) → Fin 2) × E ≃ ((Fin m → Fin 2) × E) × Fin 2 where
  toFun p := ((Fin.tail p.1, p.2), p.1 0)
  invFun q := (Fin.cons q.2 q.1.1, q.1.2)
  left_inv p := by
    obtain ⟨a, e⟩ := p
    simp only [Fin.cons_self_tail]
  right_inv q := by
    obtain ⟨⟨a, e⟩, a0⟩ := q
    simp only [Fin.tail_cons, Fin.cons_zero]

theorem partySplit_apply (E : Type) (p : (Fin (m + 1) → Fin 2) × E) :
    partySplit m E p = ((Fin.tail p.1, p.2), p.1 0) := rfl

/-- A decoder of the rounds `1, …, m` extended by the identity on the output of round `0`. -/
noncomputable def extendDec {E : Type} [Fintype E] [DecidableEq E]
    (U : Matrix ((Fin m → Fin 2) × E) ((Fin m → Fin 2) × E) ℂ) :
    Matrix ((Fin (m + 1) → Fin 2) × E) ((Fin (m + 1) → Fin 2) × E) ℂ :=
  (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix (partySplit m E) (partySplit m E)

theorem extendDec_mem {E : Type} [Fintype E] [DecidableEq E]
    {U : Matrix ((Fin m → Fin 2) × E) ((Fin m → Fin 2) × E) ℂ}
    (hU : U ∈ unitaryGroup ((Fin m → Fin 2) × E) ℂ) :
    extendDec U ∈ unitaryGroup ((Fin (m + 1) → Fin 2) × E) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, extendDec, conjTranspose_submatrix,
    submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.mul_one, ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hU, one_kronecker_one,
    submatrix_one_equiv]

omit [Fintype EA] [Fintype EB] in
theorem liftE_pmCore_succ (z : Fin (m + 1) → Bool) :
    liftE (EA := EA) (EB := EB) (pmCore z) =
      (liftE (EA := EA) (EB := EB) (pmCore (Fin.tail z)) ⊗ₖ routePMTest (z 0)).submatrix
        (labSplit m EA EB) (labSplit m EA EB) := by
  ext ⟨⟨⟨a, ea⟩, ⟨b, eb⟩⟩, r⟩ ⟨⟨⟨a', ea'⟩, ⟨b', eb'⟩⟩, r'⟩
  rw [submatrix_apply, kroneckerMap_apply, labSplit_apply, labSplit_apply, liftE_apply,
    liftE_apply, pmCore, pmCore, coreOp_apply, coreOp_apply, Fin.prod_univ_succ]
  simp only [Fin.tail]
  split_ifs <;> ring

omit [Fintype EB] in
theorem aliceOp_extendDec (U : Matrix ((Fin m → Fin 2) × EA) ((Fin m → Fin 2) × EA) ℂ) :
    aliceOp (EB := EB) (extendDec U) =
      (aliceOp (EB := EB) U ⊗ₖ (1 : Matrix TestIndex TestIndex ℂ)).submatrix
        (labSplit m EA EB) (labSplit m EA EB) := by
  ext ⟨⟨⟨a, ea⟩, ⟨b, eb⟩⟩, r⟩ ⟨⟨⟨a', ea'⟩, ⟨b', eb'⟩⟩, r'⟩
  simp only [aliceOp, extendDec, submatrix_apply, kroneckerMap_apply, labSplit_apply,
    partySplit_apply, Matrix.one_apply, Prod.mk.injEq, fin_succ_fun_eq_iff b b', fin_succ_fun_eq_iff r r']
  split_ifs <;> simp_all

omit [Fintype EA] in
theorem bobOp_extendDec (V : Matrix ((Fin m → Fin 2) × EB) ((Fin m → Fin 2) × EB) ℂ) :
    bobOp (EA := EA) (extendDec V) =
      (bobOp (EA := EA) V ⊗ₖ (1 : Matrix TestIndex TestIndex ℂ)).submatrix
        (labSplit m EA EB) (labSplit m EA EB) := by
  ext ⟨⟨⟨a, ea⟩, ⟨b, eb⟩⟩, r⟩ ⟨⟨⟨a', ea'⟩, ⟨b', eb'⟩⟩, r'⟩
  simp only [bobOp, extendDec, submatrix_apply, kroneckerMap_apply, labSplit_apply,
    partySplit_apply, Matrix.one_apply, Prod.mk.injEq, fin_succ_fun_eq_iff a a', fin_succ_fun_eq_iff r r']
  split_ifs <;> simp_all

/-! ### The extended strategy -/

theorem trace_submatrix_equiv' {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix κ κ ℂ)
    (e : ι ≃ κ) : trace (A.submatrix e e) = trace A := by
  simp only [Matrix.trace, Matrix.diag, submatrix_apply]
  exact Equiv.sum_comp e (fun k => A k k)

/-- **One more round played with the state `w`** of `((O_A, O_B), R)` (not decoded): round `0`
is `w`, the rounds `1, …, m` are played by `S` on the rest of the target string. -/
noncomputable def extendWith (w : TestIndex → ℂ) (hw : star w ⬝ᵥ w = 1)
    (S : ParallelStrategy (Fin 2) m) : ParallelStrategy (Fin 2) (m + 1) where
  EA := S.EA
  EB := S.EB
  state := (S.state ⊗ₖ pureState w).submatrix (labSplit m S.EA S.EB) (labSplit m S.EA S.EB)
  posSemidef := (S.posSemidef.kronecker (posSemidef_vecMulVec_self_star _)).submatrix _
  trace_eq := by
    rw [trace_submatrix_equiv', trace_kronecker, S.trace_eq, ← Matrix.one_mul (pureState w),
      trace_mul_pureState', one_mulVec, hw, one_mul]
  encA z := extendDec (S.encA (Fin.tail z))
  encB z := extendDec (S.encB (Fin.tail z))
  encA_unitary z := extendDec_mem (S.encA_unitary _)
  encB_unitary z := extendDec_mem (S.encB_unitary _)

/-- **The extended strategy passes round `0` independently with probability `β`** when `w` is
accepted with probability `β` for both targets. -/
theorem extendWith_pmSuccess {w : TestIndex → ℂ} (hw : star w ⬝ᵥ w = 1)
    (hβ : ∀ b, star w ⬝ᵥ (routePMTest b *ᵥ w) = ((BB84Game.beta : ℝ) : ℂ))
    (S : ParallelStrategy (Fin 2) m) (z : Fin (m + 1) → Bool) :
    (extendWith w hw S).pmSuccess z = BB84Game.beta * S.pmSuccess (Fin.tail z) := by
  set e := labSplit m S.EA S.EB
  change effectScore (liftE (EA := S.EA) (EB := S.EB) (pmCore z))
    ((aliceOp (EB := S.EB) (extendDec (S.encA (Fin.tail z))) *
        bobOp (EA := S.EA) (extendDec (S.encB (Fin.tail z)))) *
      (S.state ⊗ₖ pureState w).submatrix e e *
      (aliceOp (EB := S.EB) (extendDec (S.encA (Fin.tail z))) *
        bobOp (EA := S.EA) (extendDec (S.encB (Fin.tail z))))ᴴ) = _
  rw [aliceOp_extendDec, bobOp_extendDec, submatrix_mul_equiv, ← mul_kronecker_mul,
    Matrix.mul_one, liftE_pmCore_succ, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, effectScore, submatrix_mul_equiv, trace_submatrix_equiv',
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, ← mul_kronecker_mul, trace_kronecker, trace_mul_pureState',
    hβ, ParallelStrategy.pmSuccess, effectScore, mul_comm, Complex.re_ofReal_mul]
  rfl

/-- **Value of the extended strategy**: `pmValue (extendWith w S) = β · pmValue S`. -/
theorem extendWith_pmValue {w : TestIndex → ℂ} (hw : star w ⬝ᵥ w = 1)
    (hβ : ∀ b, star w ⬝ᵥ (routePMTest b *ᵥ w) = ((BB84Game.beta : ℝ) : ℂ))
    (S : ParallelStrategy (Fin 2) m) :
    (extendWith w hw S).pmValue = BB84Game.beta * S.pmValue := by
  rw [ParallelStrategy.pmValue, ParallelStrategy.pmValue,
    ← (Fin.consEquiv fun _ : Fin (m + 1) => Bool).sum_comp]
  have ht : ∀ p : Bool × (Fin m → Bool), Fin.tail ((Fin.consEquiv fun _ => Bool) p) = p.2 :=
    fun p => by
      ext i
      rfl
  simp only [extendWith_pmSuccess hw hβ, ht, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.mul_sum]
  rw [pow_succ]
  field_simp
  ring

/-- **One more phase-covariant round**: `extendWith` the phase-covariant cloning state `pmVec`. -/
noncomputable def extendPC (S : ParallelStrategy (Fin 2) m) : ParallelStrategy (Fin 2) (m + 1) :=
  extendWith pmVec star_pmVec_dotProduct_self S

/-- **Value of the phase-covariant extension**: `pmValue (extendPC S) = β · pmValue S`. -/
theorem extendPC_pmValue (S : ParallelStrategy (Fin 2) m) :
    (extendPC S).pmValue = BB84Game.beta * S.pmValue :=
  extendWith_pmValue _ star_pmVec_dotProduct_routePMTest_mulVec S

/-! ### Every `m ≥ 2`: the value exceeds `β^m` -/

/-- **Flag attack plus product rounds**: for every `n` some strategy of `n + 2` rounds has value
`457057/627264 · β^n`. -/
theorem exists_pmValue_eq (n : ℕ) :
    ∃ S : ParallelStrategy (Fin 2) (n + 2), S.pmValue = 457057 / 627264 * BB84Game.beta ^ n := by
  induction n with
  | zero => exact ⟨PMFlag.flagStrategy, by rw [PMFlag.flagStrategy_pmValue]; ring⟩
  | succ n ih =>
    obtain ⟨S, hS⟩ := ih
    exact ⟨extendPC S, by rw [extendPC_pmValue, hS]; ring⟩

/-- **The conjectured value `β^m` is false for every `m ≥ 2`**: some fixed-state strategy of `m`
parallel prepare-and-measure rounds passes with probability above `β^m`. -/
theorem exists_beta_pow_lt_pmValue {m : ℕ} (hm : 2 ≤ m) :
    ∃ S : ParallelStrategy (Fin 2) m, BB84Game.beta ^ m < S.pmValue := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨S, hS⟩ := exists_pmValue_eq n
  refine ⟨S, ?_⟩
  rw [hS, pow_add, mul_comm (BB84Game.beta ^ n)]
  have hb : 0 < BB84Game.beta ^ n := pow_pos (BB84Game.half_lt_beta.trans' (by norm_num)) n
  exact mul_lt_mul_of_pos_right PMFlag.beta_sq_lt_flagValue hb

end NLQC.Core.CloningGame.PMExtend
