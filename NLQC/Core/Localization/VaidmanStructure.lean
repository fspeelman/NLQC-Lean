module

public import NLQC.Core.Localization.VaidmanLevelOne
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-!
# The structure of `V̄₁`: stabilizer shapes

Source: Pauwels et al., arXiv:2408.00831v2, `app:vaidman` (`eq:app:3ebit-2`): elements of
`V̄₁` are intertwiners between the two-qubit Pauli group and monomial representations.

If `N` is unitary and every `N† P N` (`P` a two-qubit Pauli operator) is monomial, then the
Paulis permute the lines of the columns of `N`. By pigeonhole, each column is a common
eigenvector of two distinct commuting non-identity Paulis, hence a multiple of a stabilizer
state (`exists_stab_of_eigen`). The Paulis act transitively on the four states of a stabilizer
basis, so all columns belong to one stabilizer basis, and `N = shapeMat j q` for one of the 360
shapes `j ∈ allShapes` and unit phases `q` (`exists_allShape`).
-/

set_option Elab.async false

namespace NLQC.Core

open Matrix NLQC.Math NLQC.Math.ZOmega VaidmanData
open scoped Kronecker

local notation "Q2" => Fin 2 × Fin 2

/-- Two-qubit Pauli labels `((x₁, z₁), (x₂, z₂))` of `X^{x₁}Z^{z₁} ⊗ X^{x₂}Z^{z₂}`. -/
abbrev Pauli2 := Q2 × Q2

/-- The table index `4 (2x₁ + z₁) + 2x₂ + z₂`. -/
def pidx (p : Pauli2) : ℕ := 4 * q2idx p.1 + q2idx p.2

/-- The exact Pauli operator. -/
def pauliExact (p : Pauli2) : Matrix Q2 Q2 ZOmega := pauliWR p.1 ⊗ₖ pauliWR p.2

/-- The complex Pauli operator. -/
def pauliCpx (p : Pauli2) : Matrix Q2 Q2 ℂ := pauliW p.1 ⊗ₖ pauliW p.2

theorem cpx_pauliExact (p : Pauli2) : cpx (pauliExact p) = pauliCpx p := by
  rw [pauliExact, cpx_kronecker, cpx_pauliWR, cpx_pauliWR]; rfl

/-! ### Tables -/

/-- `τ(p, j)`. -/
def tauT (p : Pauli2) (j : ℕ) : ℕ := (pauliTau.getD (pidx p) []).getD j 0

/-- `μ(p, j)`. -/
def muT (p : Pauli2) (j : ℕ) : ZOmega := (pauliMu.getD (pidx p) []).getD j 0

/-- The eigenvalue candidates `1, -1, i, -i`. -/
def eigT (a : ℕ) : ZOmega := eigList.getD a 0

/-- The joint eigenstate of commuting `P_u, P_v`. -/
def stabOfT (u v : Pauli2) (a b : ℕ) : ℕ :=
  ((stabOfList.find? fun e => e.1 == (pidx u, pidx v, a, b)).map (·.2)).getD 0

/-- The scaled state `j` as a vector. -/
def stabVec (j : ℕ) : Q2 → ZOmega := fun r => stabEntry j r

/-! ### Single-qubit Pauli entries and signs -/

/-- Entries of `X^x Z^z`. -/
def wEntry (s : Fin 2 × Fin 2) (i j : Fin 2) : ZOmega :=
  if i = j + s.1 then (if s.2 = 1 ∧ j = 1 then -1 else 1) else 0

/-- Entries of the two-qubit Pauli operator. -/
def pEntry (p : Pauli2) (r c : Q2) : ZOmega := wEntry p.1 r.1 c.1 * wEntry p.2 r.2 c.2

/-- The sign `(-1)^{z x'}` of `X^x Z^z X^{x'} Z^{z'} = ± X^{x+x'} Z^{z+z'}`. -/
def sgn1 (s t : Fin 2 × Fin 2) : ZOmega := if s.2 = 1 ∧ t.1 = 1 then -1 else 1

/-- The sign of `P_p P_q = σ(p, q) P_{p+q}`. -/
def sgn (p q : Pauli2) : ZOmega := sgn1 p.1 q.1 * sgn1 p.2 q.2

theorem toC_wEntry (s : Fin 2 × Fin 2) (i j : Fin 2) : toC (wEntry s i j) = pauliW s i j := by
  simp only [wEntry, pauliW, of_apply]
  split_ifs <;> simp [toC_neg]

theorem pauliCpx_apply (p : Pauli2) (r c : Q2) : pauliCpx p r c = toC (pEntry p r c) := by
  rw [pauliCpx, kroneckerMap_apply, pEntry, toC_mul, toC_wEntry, toC_wEntry]

theorem pauliW_mul' (s t : Fin 2 × Fin 2) :
    pauliW s * pauliW t = toC (sgn1 s t) • pauliW (s + t) := by
  rw [pauliW_mul]
  congr 1
  simp only [sgn1]
  split_ifs <;> simp [toC_neg]

theorem pauliCpx_mul (p q : Pauli2) :
    pauliCpx p * pauliCpx q = toC (sgn p q) • pauliCpx (p + q) := by
  rw [pauliCpx, pauliCpx, ← mul_kronecker_mul, pauliW_mul', pauliW_mul', smul_kronecker,
    kronecker_smul, smul_smul, sgn, toC_mul]
  rfl

theorem pauliCpx_zero : pauliCpx 0 = 1 := by
  rw [pauliCpx, show (0 : Pauli2).1 = 0 from rfl, show (0 : Pauli2).2 = 0 from rfl,
    show (0 : Fin 2 × Fin 2) = (0, 0) from rfl, pauliW_zero, one_kronecker_one]

theorem pauliCpx_mem (p : Pauli2) : pauliCpx p ∈ unitaryGroup Q2 ℂ :=
  kronecker_mem_unitaryGroup (pauliBasis.mem _) (pauliBasis.mem _)

theorem sgn_cases : ∀ p q : Pauli2, (sgn p q = 1 ∨ sgn p q = -1) ∧
    (sgn p q = sgn q p ∨ sgn p q = -sgn q p) := by decide

theorem toC_sgn_sq (p q : Pauli2) : toC (sgn p q) * toC (sgn p q) = 1 := by
  rcases (sgn_cases p q).1 with h | h <;> rw [h] <;> simp [toC_neg]

/-- The unique column of a nonzero entry of row `r`. -/
def pCol (p : Pauli2) (r : Q2) : Q2 := (r.1 - p.1.1, r.2 - p.2.1)

theorem pEntry_eq_zero : ∀ p : Pauli2, ∀ r k : Q2, k ≠ pCol p r → pEntry p r k = 0 := by decide

/-- `P_p v`, computed entrywise. -/
def pApply (p : Pauli2) (v : Q2 → ZOmega) : Q2 → ZOmega :=
  fun r => pEntry p r (pCol p r) * v (pCol p r)

theorem pauliCpx_mulVec (p : Pauli2) (v : Q2 → ZOmega) :
    pauliCpx p *ᵥ (fun k => toC (v k)) = fun r => toC (pApply p v r) := by
  ext r
  simp only [mulVec, dotProduct, pauliCpx_apply, pApply, toC_mul]
  rw [Finset.sum_eq_single (pCol p r)]
  · intro k _ hk; rw [pEntry_eq_zero p r k hk, toC_zero, zero_mul]
  · simp

/-! ### Exact checks -/

/-- `⟨v, w⟩ = ∑ conj(v_r) w_r` by list sums. -/
def dotQ (v w : Q2 → ZOmega) : ZOmega := (allQ2.map fun r => ZOmega.conj (v r) * w r).sum

/-- All sixteen Pauli labels. -/
def allPauli : List Pauli2 := allQ2.flatMap fun a => allQ2.map fun b => (a, b)

theorem mem_allPauli (p : Pauli2) : p ∈ allPauli := by
  simp only [allPauli, List.mem_flatMap, List.mem_map]
  exact ⟨p.1, mem_allQ2 _, p.2, mem_allQ2 _, rfl⟩

/-- The Pauli action table `P_p ŝ_j = μ ŝ_{τ(p, j)}`. -/
def actionAt (i : ℕ) : Bool :=
  let p := allPauli.getD i 0
  (List.range 60).all fun j =>
    (allQ2.all fun r => pApply p (stabVec j) r == muT p j * stabVec (tauT p j) r) &&
      muT p j * ZOmega.conj (muT p j) == 1 && decide (tauT p j < 60) &&
      classOf (tauT p j) == classOf j

/-- The projector identities `k (1 + ā P_u)(1 + b̄ P_v) = 4 ŝ ŝ†`, entrywise. -/
def projAt (i : ℕ) : Bool :=
  let u := allPauli.getD i 0
  allPauli.all fun v =>
    if u = 0 ∨ v = 0 ∨ u = v ∨ sgn u v ≠ sgn v u then true
    else (List.range 4).all fun a => (List.range 4).all fun b =>
      if eigT a * eigT a = sgn u u ∧ eigT b * eigT b = sgn v v then
        decide (stabOfT u v a b < 60) && allQ2.all fun r => allQ2.all fun c =>
          ((classOf (stabOfT u v a b) : ℕ) : ZOmega) *
              ((if r = c then 1 else 0) + ZOmega.conj (eigT a) * pEntry u r c +
                ZOmega.conj (eigT b) * pEntry v r c +
                ZOmega.conj (eigT a) * ZOmega.conj (eigT b) * sgn u v * pEntry (u + v) r c) ==
            4 * (stabVec (stabOfT u v a b) r * ZOmega.conj (stabVec (stabOfT u v a b) c))
      else true

/-- Norms, non-proportionality, orbits and bases of the stabilizer states. -/
def statesAt (i : ℕ) : Bool :=
  (List.range 6).all fun j₀ => let j := 6 * i + j₀
    dotQ (stabVec j) (stabVec j) == ((classOf j : ℕ) : ZOmega) &&
      (classOf j == 1 || classOf j == 2 || classOf j == 4) &&
      decide (j / 4 < 15) && (stabBasis.getD (j / 4) []).elem j &&
      ((stabBasis.getD (j / 4) []).all fun t => allPauli.any fun p => tauT p j == t) &&
      (List.range 60).all fun j' => j == j' ||
        dotQ (stabVec j) (stabVec j') * ZOmega.conj (dotQ (stabVec j) (stabVec j')) !=
          ((classOf j * classOf j' : ℕ) : ZOmega)

/-- The orderings of each stabilizer basis are shapes. -/
def basisShapesOK : Bool :=
  (List.range 15).all fun L =>
    (stabBasis.getD L []).all fun a => (stabBasis.getD L []).all fun b =>
      (stabBasis.getD L []).all fun c => (stabBasis.getD L []).all fun d =>
        if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then allShapes.elem [a, b, c, d] else true

set_option maxRecDepth 100000 in
theorem actionAt_0 : actionAt 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem actionAt_1 : actionAt 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem actionAt_2 : actionAt 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem actionAt_3 : actionAt 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem actionAt_4 : actionAt 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem actionAt_5 : actionAt 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem actionAt_6 : actionAt 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem actionAt_7 : actionAt 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem actionAt_8 : actionAt 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem actionAt_9 : actionAt 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem actionAt_10 : actionAt 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem actionAt_11 : actionAt 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem actionAt_12 : actionAt 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem actionAt_13 : actionAt 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem actionAt_14 : actionAt 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem actionAt_15 : actionAt 15 = true := by decide +kernel

theorem actionAt_all : ∀ i < 16, actionAt i = true := by
  intro i hi
  interval_cases i
  exacts [actionAt_0, actionAt_1, actionAt_2, actionAt_3, actionAt_4, actionAt_5, actionAt_6,
    actionAt_7, actionAt_8, actionAt_9, actionAt_10, actionAt_11, actionAt_12, actionAt_13,
    actionAt_14, actionAt_15]

set_option maxRecDepth 100000 in
theorem projAt_0 : projAt 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem projAt_1 : projAt 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem projAt_2 : projAt 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem projAt_3 : projAt 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem projAt_4 : projAt 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem projAt_5 : projAt 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem projAt_6 : projAt 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem projAt_7 : projAt 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem projAt_8 : projAt 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem projAt_9 : projAt 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem projAt_10 : projAt 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem projAt_11 : projAt 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem projAt_12 : projAt 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem projAt_13 : projAt 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem projAt_14 : projAt 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem projAt_15 : projAt 15 = true := by decide +kernel

theorem projAt_all : ∀ i < 16, projAt i = true := by
  intro i hi
  interval_cases i
  exacts [projAt_0, projAt_1, projAt_2, projAt_3, projAt_4, projAt_5, projAt_6, projAt_7,
    projAt_8, projAt_9, projAt_10, projAt_11, projAt_12, projAt_13, projAt_14, projAt_15]

set_option maxRecDepth 100000 in
theorem statesAt_0 : statesAt 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem statesAt_1 : statesAt 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem statesAt_2 : statesAt 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem statesAt_3 : statesAt 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem statesAt_4 : statesAt 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem statesAt_5 : statesAt 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem statesAt_6 : statesAt 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem statesAt_7 : statesAt 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem statesAt_8 : statesAt 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem statesAt_9 : statesAt 9 = true := by decide +kernel

theorem statesAt_all : ∀ i < 10, statesAt i = true := by
  intro i hi
  interval_cases i
  exacts [statesAt_0, statesAt_1, statesAt_2, statesAt_3, statesAt_4, statesAt_5, statesAt_6,
    statesAt_7, statesAt_8, statesAt_9]

set_option maxRecDepth 100000 in
theorem basisShapesOK_eq : basisShapesOK = true := by decide +kernel

theorem pauli_add_eq_zero : ∀ p q : Pauli2, p + q = 0 → p = q := by decide

theorem eigT_values : eigT 0 = 1 ∧ eigT 1 = -1 ∧ eigT 2 = ⟨0, 0, 1, 0⟩ ∧ eigT 3 = ⟨0, 0, -1, 0⟩ ∧
    (1 : ZOmega) * 1 = 1 ∧ (-1 : ZOmega) * -1 = 1 ∧ (⟨0, 0, 1, 0⟩ : ZOmega) * ⟨0, 0, 1, 0⟩ = -1 ∧
    (⟨0, 0, -1, 0⟩ : ZOmega) * ⟨0, 0, -1, 0⟩ = -1 := by decide

end NLQC.Core

namespace NLQC.Core

open Matrix NLQC.Math NLQC.Math.ZOmega VaidmanData
open scoped Kronecker

local notation "Q2" => Fin 2 × Fin 2

/-! ### The tables as propositions -/

theorem allPauli_length : allPauli.length = 16 := rfl

theorem allPauli_index (p : Pauli2) : ∃ i < 16, allPauli.getD i 0 = p := by
  obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp (mem_allPauli p)
  refine ⟨i, hi, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, h]

theorem action_spec (p : Pauli2) {j : ℕ} (hj : j < 60) :
    (∀ r, pApply p (stabVec j) r = muT p j * stabVec (tauT p j) r) ∧
      muT p j * ZOmega.conj (muT p j) = 1 ∧ tauT p j < 60 ∧ classOf (tauT p j) = classOf j := by
  obtain ⟨i, hi, rfl⟩ := allPauli_index p
  have h := actionAt_all i hi
  simp only [actionAt, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h j hj
  exact ⟨fun r => h1 r (mem_allQ2 r), h2, h3, h4⟩

theorem proj_spec {u v : Pauli2} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (hc : sgn u v = sgn v u)
    {a b : ℕ} (ha : a < 4) (hb : b < 4) (ha' : eigT a * eigT a = sgn u u)
    (hb' : eigT b * eigT b = sgn v v) : stabOfT u v a b < 60 ∧ ∀ r c,
      ((classOf (stabOfT u v a b) : ℕ) : ZOmega) *
          ((if r = c then 1 else 0) + ZOmega.conj (eigT a) * pEntry u r c +
            ZOmega.conj (eigT b) * pEntry v r c +
            ZOmega.conj (eigT a) * ZOmega.conj (eigT b) * sgn u v * pEntry (u + v) r c) =
        4 * (stabVec (stabOfT u v a b) r * ZOmega.conj (stabVec (stabOfT u v a b) c)) := by
  obtain ⟨i, hi, hiu⟩ := allPauli_index u
  have h := projAt_all i hi
  unfold projAt at h
  rw [hiu, List.all_eq_true] at h
  have h1 := h v (mem_allPauli v)
  have hcond : ¬(u = 0 ∨ v = 0 ∨ u = v ∨ sgn u v ≠ sgn v u) := by tauto
  rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), List.all_eq_true] at h1
  have h2 := h1 a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h2
  have h3 := h2 b (List.mem_range.mpr hb)
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨ha', hb'⟩), Bool.and_eq_true, decide_eq_true_eq] at h3
  refine ⟨h3.1, fun r c => ?_⟩
  have h4 := (allQ2_all.mp h3.2) r
  rw [allQ2_all] at h4
  exact beq_iff_eq.mp (h4 c)

theorem states_spec {j : ℕ} (hj : j < 60) :
    dotQ (stabVec j) (stabVec j) = ((classOf j : ℕ) : ZOmega) ∧
      (classOf j = 1 ∨ classOf j = 2 ∨ classOf j = 4) ∧ j / 4 < 15 ∧
      j ∈ stabBasis.getD (j / 4) [] ∧
      (∀ t ∈ stabBasis.getD (j / 4) [], ∃ p : Pauli2, tauT p j = t) ∧
      ∀ j' < 60, j ≠ j' → dotQ (stabVec j) (stabVec j') *
        ZOmega.conj (dotQ (stabVec j) (stabVec j')) ≠ ((classOf j * classOf j' : ℕ) : ZOmega) := by
  have h := statesAt_all (j / 6) (by omega)
  simp only [statesAt, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, decide_eq_true_eq, List.elem_iff, List.any_eq_true, bne_iff_ne] at h
  have := h (j % 6) (Nat.mod_lt _ (by norm_num))
  rw [show 6 * (j / 6) + j % 6 = j by omega] at this
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := this
  refine ⟨h1, by omega, h3, h4, fun t ht => ?_, fun j' hj' hne => ?_⟩
  · obtain ⟨p, _, hp⟩ := h5 t ht; exact ⟨p, hp⟩
  · rcases h6 j' hj' with h | h
    · exact absurd h hne
    · exact h

theorem basis_shapes {L : ℕ} (hL : L < 15) {a b c d : ℕ} (ha : a ∈ stabBasis.getD L [])
    (hb : b ∈ stabBasis.getD L []) (hc : c ∈ stabBasis.getD L []) (hd : d ∈ stabBasis.getD L [])
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    [a, b, c, d] ∈ allShapes := by
  have h := basisShapesOK_eq
  simp only [basisShapesOK, List.all_eq_true, List.mem_range] at h
  have := h L hL a ha b hb c hc d hd
  simp only [ne_eq, h1, h2, h3, h4, h5, h6, not_false_eq_true, and_self, ↓reduceIte,
    List.elem_iff] at this
  exact this

end NLQC.Core
