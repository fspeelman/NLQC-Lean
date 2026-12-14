module

public import NLQC.Core.Games.LossBB84Game
public import NLQC.Core.Workspace.MVLGateReduction
public import NLQC.Papers.MayVerduynLunel.GateReduction

@[expose] public section

/-!
# May–Verduyn Lunel, end of Section 4: the ideal-input boundary attack with `O(1)` operations
-/

namespace NLQC.Papers.MayVerduynLunel

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core NLQC.Core.LossBB84
  NLQC.Core.BB84Game NLQC.Core.DecoderScore NLQC.Core.MVLGate
open scoped Kronecker ComplexOrder

/-- The paper's `ε(1 - L)/s + 2L + η/s` (`s = sin²(π/8) = 1 - β`, preparation error `ζ`). The
security region of Corollary 11 is `ipRegionValue ε L ζ < 1`. -/
noncomputable def ipRegionValue (ε L ζ : ℝ) : ℝ :=
  ε * (1 - L) / (1 - beta) + 2 * L + ζ / (1 - beta)

theorem ipRegion_s_eq_sin_sq : 1 - beta = Real.sin (Real.pi / 8) ^ 2 := by
  rw [beta_eq_cos_sq, ← Real.sin_sq_add_cos_sq (Real.pi / 8)]
  ring

theorem ipRegion_s_pos : 0 < 1 - beta := by linarith [beta_lt_one]

/-- With `E = mean(1 - C - L)` and `L = mean(both ⊥)`, the paper's quantity at `ζ = 0` with the
conditional error `ε = E/(1 - L)` is `E/s + 2L`. -/
theorem ipRegionValue_div (E L : ℝ) (hL : L < 1) :
    ipRegionValue (E / (1 - L)) L 0 = E / (1 - beta) + 2 * L := by
  have hL' : (1 - L) ≠ 0 := by linarith
  rw [ipRegionValue, div_mul_cancel₀ _ hL', zero_div, add_zero]


/-! ### Projectors and the measurement operators on the input qubit -/

theorem bd_pureState_conjTranspose (u : Fin 2 → ℂ) : (pureState u)ᴴ = pureState u := by
  rw [pureState, conjTranspose_vecMulVec, star_star]

theorem bd_pureState_mul_self {u : Fin 2 → ℂ} (hu : star u ⬝ᵥ u = 1) :
    pureState u * pureState u = pureState u := by
  rw [pureState, vecMulVec_mul_vecMulVec, hu, one_smul]

/-- The Breidbart projectors `Π_0 = |φ⟩⟨φ|`, `Π_1 = 1 - |φ⟩⟨φ|`. -/
noncomputable def bdBreid (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b then 1 - pureState breidbartVec else pureState breidbartVec

/-- The single-qubit measurement operators of the five wire labels. -/
noncomputable def bdOp (p : ℝ) (i : Fin 5) (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if i = 0 then ((Real.sqrt (if b then 1 - p else p) : ℝ) : ℂ) • 1
  else if i = 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • 1
  else if i = 2 then bdBreid b
  else if i = 3 then bb84Effect false (strictBit b)
  else bb84Effect true (strictBit b)

/-- A Hermitian idempotent `P` satisfies `Pᴴ P = P`. -/
theorem bd_proj {P : Matrix (Fin 2) (Fin 2) ℂ} (hh : Pᴴ = P) (hP : P * P = P) : Pᴴ * P = P := by
  rw [hh, hP]

theorem bdBreid_proj (b : Bool) : (bdBreid b)ᴴ * bdBreid b = bdBreid b := by
  have hh := bd_pureState_conjTranspose breidbartVec
  have hP := bd_pureState_mul_self star_breidbartVec_dotProduct_self
  cases b
  · exact bd_proj hh hP
  · simp only [bdBreid, ↓reduceIte, conjTranspose_sub, conjTranspose_one, hh, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP]
    abel

theorem bd_bb84Effect_proj (θ : Bool) (z : Fin 2) :
    (bb84Effect θ z)ᴴ * bb84Effect θ z = bb84Effect θ z :=
  bd_proj (bd_pureState_conjTranspose _)
    (bd_pureState_mul_self (star_qubitBasis_dotProduct_self θ z))

theorem bd_bb84Effect_add (θ : Bool) : bb84Effect θ 0 + bb84Effect θ 1 = 1 := by
  rw [← pureState_qubitBasis_sum θ, Fin.sum_univ_two]
  rfl

theorem bd_smul_one_gram (c : ℝ) :
    ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * ((c : ℂ) • 1) = ((c ^ 2 : ℝ) : ℂ) • 1 := by
  rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal, smul_mul_smul,
    Matrix.one_mul]
  push_cast
  ring_nf

theorem bdOp_complete {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin 5) :
    (bdOp p i false)ᴴ * bdOp p i false + (bdOp p i true)ᴴ * bdOp p i true = 1 := by
  fin_cases i
  · simp only [bdOp, Fin.zero_eta, ↓reduceIte, Bool.false_eq_true, bd_smul_one_gram,
      Real.sq_sqrt hp0, Real.sq_sqrt (sub_nonneg.mpr hp1), ← add_smul]
    push_cast
    simp
  · simp only [bdOp, Fin.mk_one, one_ne_zero, ↓reduceIte, bd_smul_one_gram, ← add_smul]
    have h2 : ((Real.sqrt 2)⁻¹ ^ 2 : ℝ) = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h2]
    push_cast
    simp only [add_halves, one_smul]
  · simp only [bdOp, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [bdBreid_proj, bdBreid_proj]
    simp only [bdBreid, Bool.false_eq_true, ↓reduceIte]
    abel
  · simp only [bdOp, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, bd_bb84Effect_proj,
      strictBit, Bool.false_eq_true]
    exact bd_bb84Effect_add false
  · simp only [bdOp, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, bd_bb84Effect_proj,
      strictBit, Bool.false_eq_true]
    exact bd_bb84Effect_add true

/-! ### The strategy -/

/-- Alice's semantics on `Fin 2 × Unit` (the input qubit and the trivial resource). -/
noncomputable def bdSemA {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Semantics 5 (Fin 2 × Unit) where
  gate _ _ _ := 1
  gate_unitary _ _ _ := by simp
  meas i b := bdOp p i b ⊗ₖ (1 : Matrix Unit Unit ℂ)
  meas_complete i := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← add_kronecker, bdOp_complete hp0 hp1 i, Matrix.one_mul,
      one_kronecker_one]

/-- Bob's trivial semantics. -/
noncomputable def bdSemB : Semantics 5 Unit where
  gate _ _ _ := 1
  gate_unitary _ _ _ := by simp
  meas _ b := if b then 0 else 1
  meas_complete _ := by simp

/-- **Alice's program**: coin (wire 0); on `false` the Breidbart measurement (wire 2); on
`true` a fair coin (wire 1), then the computational (wire 3) or Hadamard (wire 4) measurement. -/
def bdProg : Program 5 :=
  .meas 0 fun c => if c then .meas 1 fun g => (if g then .meas 4 fun _ => .halt
    else .meas 3 fun _ => .halt) else .meas 2 fun _ => .halt

/-- **The answer** read from Alice's transcript in basis `θ = f(x, y)`: the outcome of the last
measurement, except `⊥` after a basis guess that differs from `θ`. -/
def bdAnswer (θ : Bool) (t : List (Step 5)) : Answer :=
  match t.getLast? with
  | some (.meas i b) =>
    if i = 2 then some (strictBit b)
    else if i = 3 then (if θ then none else some (strictBit b))
    else if i = 4 then (if θ then some (strictBit b) else none)
    else none
  | _ => none

/-- **The boundary attack** for `f` with Breidbart weight `p`. -/
noncomputable abbrev bdStrategy {X Y : Type} (f : X → Y → Bool) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : Strategy X Y 5 where
  RegA := Fin 2 × Unit
  RegB := Unit
  MemA := Fin 2 × Unit
  MemB := Unit
  semA := bdSemA hp0 hp1
  semB := bdSemB
  progA _ := bdProg
  progB _ := .halt
  exchange _ _ := 1
  exchange_isometry _ _ := by simp
  decA x y tA _ := strictConstPOVM _ (bdAnswer (f x y) tA)
  decB x y tA _ := strictConstPOVM _ (bdAnswer (f x y) tA)

/-- The ideal input: the standard preparation without a shared resource. -/
noncomputable def bdPrep : Matrix (((Fin 2 × Unit) × Unit)) (Fin 2) ℂ :=
  standardPrep (fun _ : Unit × Unit => (1 : ℂ))

theorem bdPrep_isometry : bdPrepᴴ * bdPrep = 1 :=
  standardPrep_isometry (by simp [dotProduct])

/-! ### Kraus operators and answer effects -/

/-- The `2 × 2` Kraus operator of a transcript (the first step acts first). -/
noncomputable def bdMk (p : ℝ) : List (Step 5) → Matrix (Fin 2) (Fin 2) ℂ
  | [] => 1
  | .gate _ _ _ :: t => bdMk p t
  | .meas i b :: t => bdMk p t * bdOp p i b

theorem bdSemA_kraus {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : List (Step 5)) :
    (bdSemA hp0 hp1).kraus t = bdMk p t ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  induction t with
  | nil => rw [Semantics.kraus_nil, bdMk, one_kronecker_one]
  | cons s t ih =>
    rw [Semantics.kraus_cons, ih]
    cases s with
    | gate g i j => simp [Semantics.stepOp, bdSemA, bdMk]
    | meas i b =>
      simp only [Semantics.stepOp, bdSemA, bdMk, ← mul_kronecker_mul, Matrix.one_mul]

theorem bdPrep_sandwich (N : Matrix (Fin 2) (Fin 2) ℂ) :
    bdPrepᴴ * ((N ⊗ₖ (1 : Matrix Unit Unit ℂ)) ⊗ₖ (1 : Matrix Unit Unit ℂ)) * bdPrep = N := by
  ext i j
  simp [bdPrep, standardPrep, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type]

theorem bd_gram {X Y : Type} (f : X → Y → Bool) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (t : List (Step 5)) :
    ((bdStrategy f hp0 hp1).branchOp t [] * bdPrep)ᴴ *
        ((bdStrategy f hp0 hp1).branchOp t [] * bdPrep) = (bdMk p t)ᴴ * bdMk p t := by
  have h := (bdStrategy f hp0 hp1).conjTranspose_branchOp_mul_self t []
  have e : ((bdStrategy f hp0 hp1).branchOp t [] * bdPrep)ᴴ *
      ((bdStrategy f hp0 hp1).branchOp t [] * bdPrep) = bdPrepᴴ *
        (((bdStrategy f hp0 hp1).branchOp t [])ᴴ * (bdStrategy f hp0 hp1).branchOp t []) *
          bdPrep := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e, h]
  change bdPrepᴴ * ((((bdSemA hp0 hp1).kraus t)ᴴ * (bdSemA hp0 hp1).kraus t) ⊗ₖ
    ((bdSemB.kraus [])ᴴ * bdSemB.kraus [])) * bdPrep = _
  rw [bdSemA_kraus, Semantics.kraus_nil, conjTranspose_one, Matrix.one_mul,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    bdPrep_sandwich]

theorem bd_opProb {X Y : Type} (f : X → Y → Bool) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : X) (y : Y) (o o' : Answer) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (bdStrategy f hp0 hp1).opProb bdPrep x y o o' ρ =
      ∑ t ∈ bdProg.paths, if o = bdAnswer (f x y) t ∧ o' = bdAnswer (f x y) t then
        effectScore ((bdMk p t)ᴴ * bdMk p t) ρ else 0 := by
  rw [Strategy.opProb_eq, Strategy.opEffect, effectScore_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change effectScore (∑ tB ∈ ({[]} : Finset (List (Step 5))), _) ρ = _
  rw [Finset.sum_singleton, strictConstPOVM_kron]
  split_ifs
  · rw [Matrix.mul_one, bd_gram]
  · simp [effectScore]

theorem bd_gram_smul (c : ℝ) {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : Pᴴ * P = P) :
    ((c : ℂ) • P)ᴴ * ((c : ℂ) • P) = ((c ^ 2 : ℝ) : ℂ) • P := by
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul, hP]
  push_cast
  ring_nf

theorem bdMk_breid (p : ℝ) (b : Bool) :
    bdMk p [.meas 0 false, .meas 2 b] = ((Real.sqrt p : ℝ) : ℂ) • bdBreid b := by
  simp [bdMk, bdOp]

theorem bdMk_guess (p : ℝ) (g b : Bool) (i : Fin 5) (hi : i = 3 ∨ i = 4) :
    bdMk p [.meas 0 true, .meas 1 g, .meas i b] =
      ((Real.sqrt (1 - p) * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        bb84Effect (decide (i = 4)) (strictBit b) := by
  rcases hi with rfl | rfl <;>
  · simp only [bdMk, bdOp, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, decide_true, decide_false]
    push_cast
    ring_nf

theorem bd_breid_score (θ b : Bool) :
    effectScore (bdBreid b) (bb84Effect θ (strictBit b)) = beta := by
  have hβ := re_trace_bb84Effect_zero θ
  have htr : trace (pureState breidbartVec) = 1 := trace_pureState_breidbartVec
  have h1 : bb84Effect θ 1 = 1 - bb84Effect θ 0 := by
    rw [← bd_bb84Effect_add θ]
    abel
  cases b
  · simp only [bdBreid, Bool.false_eq_true, ↓reduceIte, strictBit, effectScore]
    rw [trace_mul_comm]
    exact hβ
  · simp only [bdBreid, ↓reduceIte, strictBit, effectScore, h1, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, trace_sub, trace_one, Complex.sub_re]
    rw [trace_mul_comm (pureState breidbartVec), htr, trace_bb84Effect]
    simp only [Complex.one_re, Fintype.card_fin, Nat.cast_ofNat, Complex.re_ofNat]
    linarith

theorem bd_self_score (θ : Bool) (z : Fin 2) :
    effectScore (bb84Effect θ z) (bb84Effect θ z) = 1 :=
  re_trace_bb84Effect_mul_self θ z

theorem bd_pair_score (g θ : Bool) (z : Fin 2) :
    effectScore (bb84Effect g 0) (bb84Effect θ z) + effectScore (bb84Effect g 1) (bb84Effect θ z)
      = 1 := by
  simp only [effectScore, ← Complex.add_re, ← trace_add, ← Matrix.add_mul, bd_bb84Effect_add,
    Matrix.one_mul, trace_bb84Effect, Complex.one_re]

theorem bd_gram_breid (p : ℝ) (hp0 : 0 ≤ p) (b : Bool) :
    (bdMk p [.meas 0 false, .meas 2 b])ᴴ * bdMk p [.meas 0 false, .meas 2 b] =
      (p : ℂ) • bdBreid b := by
  rw [bdMk_breid, bd_gram_smul _ (bdBreid_proj b), Real.sq_sqrt hp0]

theorem bd_gram_comp (p : ℝ) (hp1 : p ≤ 1) (g b : Bool) :
    (bdMk p [.meas 0 true, .meas 1 g, .meas 3 b])ᴴ * bdMk p [.meas 0 true, .meas 1 g, .meas 3 b]
      = (((1 - p) / 2 : ℝ) : ℂ) • bb84Effect false (strictBit b) := by
  rw [bdMk_guess p g b 3 (Or.inl rfl), bd_gram_smul _ (bd_bb84Effect_proj _ _), mul_pow, inv_pow,
    Real.sq_sqrt (sub_nonneg.mpr hp1), Real.sq_sqrt (by norm_num)]
  rfl

theorem bd_gram_had (p : ℝ) (hp1 : p ≤ 1) (g b : Bool) :
    (bdMk p [.meas 0 true, .meas 1 g, .meas 4 b])ᴴ * bdMk p [.meas 0 true, .meas 1 g, .meas 4 b]
      = (((1 - p) / 2 : ℝ) : ℂ) • bb84Effect true (strictBit b) := by
  rw [bdMk_guess p g b 4 (Or.inr rfl), bd_gram_smul _ (bd_bb84Effect_proj _ _), mul_pow, inv_pow,
    Real.sq_sqrt (sub_nonneg.mpr hp1), Real.sq_sqrt (by norm_num)]
  rfl

theorem bd_breid_score' (θ : Bool) :
    effectScore (bdBreid false) (bb84Effect θ 0) = beta ∧
      effectScore (bdBreid true) (bb84Effect θ 1) = beta :=
  ⟨bd_breid_score θ false, bd_breid_score θ true⟩

/-- **Correct** for the boundary attack on every input pair: `C = pβ + (1 - p)/2`. -/
theorem bdStrategy_prepCorrect {X Y : Type} (f : X → Y → Bool) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (x : X) (y : Y) :
    (bdStrategy f hp0 hp1).prepCorrect bdPrep bb84Effect f x y = p * beta + (1 - p) / 2 := by
  simp only [Strategy.prepCorrect, bd_opProb, bdProg, Program.paths, Finset.sum_disjUnion,
    Finset.sum_map, Finset.sum_singleton, consEmb, Function.Embedding.coeFn_mk,
    Bool.false_eq_true, ↓reduceIte]
  simp only [bdAnswer, List.getLast?_cons_cons, List.getLast?_singleton, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, bd_gram_breid p hp0, bd_gram_comp p hp1, bd_gram_had p hp1,
    effectScore_smul, Fin.sum_univ_two]
  cases f x y
  · simp [strictBit, (bd_breid_score' false).1, (bd_breid_score' false).2, bd_self_score]
  · simp [strictBit, (bd_breid_score' true).1, (bd_breid_score' true).2, bd_self_score]

/-- **Loss** for the boundary attack on every input pair: `L = (1 - p)/2`. -/
theorem bdStrategy_prepBoth {X Y : Type} (f : X → Y → Bool) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (x : X) (y : Y) :
    (bdStrategy f hp0 hp1).prepBoth bdPrep bb84Effect f x y = (1 - p) / 2 := by
  simp only [Strategy.prepBoth, bd_opProb, bdProg, Program.paths, Finset.sum_disjUnion,
    Finset.sum_map, Finset.sum_singleton, consEmb, Function.Embedding.coeFn_mk,
    Bool.false_eq_true, ↓reduceIte]
  simp only [bdAnswer, List.getLast?_cons_cons, List.getLast?_singleton, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, bd_gram_breid p hp0, bd_gram_comp p hp1, bd_gram_had p hp1,
    effectScore_smul, Fin.sum_univ_two]
  cases f x y
  · simp only [strictBit, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, and_self, Fin.isValue]
    linear_combination ((1 - p) / 4) * (bd_pair_score true false 0 + bd_pair_score true false 1)
  · simp only [strictBit, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, and_self, Fin.isValue]
    linear_combination ((1 - p) / 4) * (bd_pair_score false true 0 + bd_pair_score false true 1)

theorem bdProg_bounded : bdProg.Bounded 0 3 := by
  unfold Program.Bounded
  decide

theorem bdHalt_bounded : (Program.halt : Program 5).Bounded 0 0 := by
  unfold Program.Bounded
  decide

theorem transcriptBits_bdProg : transcriptBits 5 0 3 = 15 := by
  decide

theorem bd_uniformMean_const {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (c : ℝ) : uniformMean (fun (_ : X) (_ : Y) => c) = c := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  simp only [uniformMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **The ideal-input boundary attack at the gate level** (end of Section 4). For every
`f : X → Y → Bool` and `p ∈ [0, 1]`, the strategy `bdStrategy f p` on the ideal BB84 input
(no shared resource) uses **no gates and at most three measurements** (Alice) and nothing (Bob),
so its transcripts fit in `15` bits independently of the input length; on every input pair it
has `C = pβ + (1 - p)/2`, `L = (1 - p)/2` (hence `E = ps`), and with the conditional error
`ε = E/(1 - L)` the region value `ε(1 - L)/s + 2L + 0/s` is exactly `1`. Corollary 11
therefore cannot hold on any larger region at
`ζ = 0`: at `e = 1` a constant-size attack exists for every `n`. -/
theorem boundaryAttack_gate {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bdPrepᴴ * bdPrep = 1 ∧
      (∀ x, ((bdStrategy f hp0 hp1).progA x).Bounded 0 3) ∧
      (∀ y, ((bdStrategy f hp0 hp1).progB y).Bounded 0 0) ∧
      transcriptBits 5 0 3 + transcriptBits 5 0 0 = 15 ∧
      uniformMean ((bdStrategy f hp0 hp1).prepCorrect bdPrep bb84Effect f) =
        p * beta + (1 - p) / 2 ∧
      uniformMean ((bdStrategy f hp0 hp1).prepBoth bdPrep bb84Effect f) = (1 - p) / 2 ∧
      ipRegionValue
        ((1 - uniformMean ((bdStrategy f hp0 hp1).prepCorrect bdPrep bb84Effect f) -
            uniformMean ((bdStrategy f hp0 hp1).prepBoth bdPrep bb84Effect f)) /
          (1 - uniformMean ((bdStrategy f hp0 hp1).prepBoth bdPrep bb84Effect f)))
        (uniformMean ((bdStrategy f hp0 hp1).prepBoth bdPrep bb84Effect f)) 0 = 1 := by
  have hC : uniformMean ((bdStrategy f hp0 hp1).prepCorrect bdPrep bb84Effect f) =
      p * beta + (1 - p) / 2 := by
    have : (bdStrategy f hp0 hp1).prepCorrect bdPrep bb84Effect f =
        fun _ _ => p * beta + (1 - p) / 2 := by
      funext x y
      exact bdStrategy_prepCorrect f hp0 hp1 x y
    rw [this, bd_uniformMean_const]
  have hL : uniformMean ((bdStrategy f hp0 hp1).prepBoth bdPrep bb84Effect f) = (1 - p) / 2 := by
    have : (bdStrategy f hp0 hp1).prepBoth bdPrep bb84Effect f = fun _ _ => (1 - p) / 2 := by
      funext x y
      exact bdStrategy_prepBoth f hp0 hp1 x y
    rw [this, bd_uniformMean_const]
  refine ⟨bdPrep_isometry, fun _ => bdProg_bounded, fun _ => bdHalt_bounded, by decide, hC, hL, ?_⟩
  have hs := ipRegion_s_pos
  rw [hC, hL, ipRegionValue_div _ _ (by linarith)]
  field_simp
  ring

end NLQC.Papers.MayVerduynLunel
