module

public import NLQC.Core.Protocols.GentleMeasurement
public import NLQC.Core.Games.QPVBounds
public import NLQC.Core.Games.LossBB84Game
public import NLQC.Core.Protocols.CommitmentSoundness

@[expose] public section

/-!
# One round of a commitment attack: transfer from the original protocol
-/

namespace NLQC.Core.Commitment

open Matrix NLQC NLQC.Math NLQC.Core.DecoderScore
open scoped ComplexOrder Kronecker

/-! ### Classical-quantum matrices -/

section CQ

variable {X Y H : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype H]
  [DecidableEq H]

/-- **A classical-quantum matrix** on `(Y × H) × X`, block diagonal in the classical inputs
`(y, x)` with blocks `f y x`. -/
def cqMat (f : Y → X → Matrix H H ℂ) : Matrix ((Y × H) × X) ((Y × H) × X) ℂ :=
  Matrix.of fun i j => if i.1.1 = j.1.1 ∧ i.2 = j.2 then f i.1.1 i.2 i.1.2 j.1.2 else 0

omit [Fintype H] [DecidableEq H] in
theorem cqMat_eq_sum (f : Y → X → Matrix H H ℂ) :
    cqMat f = ∑ y, ∑ x, (Matrix.single y y (1 : ℂ) ⊗ₖ f y x) ⊗ₖ Matrix.single x x (1 : ℂ) := by
  ext ⟨⟨y, h⟩, x⟩ ⟨⟨y', h'⟩, x'⟩
  simp only [cqMat, Matrix.of_apply, Matrix.sum_apply, kroneckerMap_apply]
  rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun c _ => by
    simp [Matrix.single_apply, hb]) (by simp)]
  rw [Finset.sum_eq_single x (fun c _ hc => by simp [Matrix.single_apply, hc])
    (by simp)]
  by_cases hy : y = y' <;> by_cases hx : x = x' <;> simp [hy, hx]

omit [DecidableEq H] in
theorem cqMat_mul (f g : Y → X → Matrix H H ℂ) :
    cqMat f * cqMat g = cqMat fun y x => f y x * g y x := by
  ext ⟨⟨y, h⟩, x⟩ ⟨⟨y', h'⟩, x'⟩
  simp only [cqMat, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun c _ =>
    Finset.sum_eq_zero fun d _ => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_comm, Finset.sum_eq_single x (fun d _ hd => Finset.sum_eq_zero fun c _ => by
    simp [Ne.symm hd]) (by simp)]
  by_cases hy : y = y' <;> by_cases hx : x = x' <;> simp [hy, hx]

omit [Fintype X] [Fintype Y] [Fintype H] in
theorem cqMat_one : cqMat (fun (_ : Y) (_ : X) => (1 : Matrix H H ℂ)) = 1 := by
  ext ⟨⟨y, h⟩, x⟩ ⟨⟨y', h'⟩, x'⟩
  simp only [cqMat, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hy : y = y' <;> by_cases hx : x = x' <;> by_cases hh : h = h' <;> simp [*]

omit [Fintype X] [Fintype Y] [Fintype H] [DecidableEq H] in
theorem cqMat_sub (f g : Y → X → Matrix H H ℂ) :
    cqMat f - cqMat g = cqMat fun y x => f y x - g y x := by
  ext i j
  simp only [cqMat, Matrix.sub_apply, Matrix.of_apply]
  split_ifs <;> simp

omit [Fintype X] [Fintype Y] [Fintype H] [DecidableEq H] in
theorem cqMat_smul (c : ℂ) (f : Y → X → Matrix H H ℂ) :
    c • cqMat f = cqMat fun y x => c • f y x := by
  ext i j
  simp only [cqMat, Matrix.smul_apply, Matrix.of_apply]
  split_ifs <;> simp

omit [DecidableEq H] in
theorem trace_cqMat (f : Y → X → Matrix H H ℂ) :
    trace (cqMat f) = ∑ y, ∑ x, trace (f y x) := by
  simp only [trace, diag, cqMat, Matrix.of_apply, and_self, ↓reduceIte, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm]

omit [DecidableEq H] in
theorem effectScore_cqMat (g f : Y → X → Matrix H H ℂ) :
    effectScore (cqMat g) (cqMat f) = ∑ y, ∑ x, effectScore (g y x) (f y x) := by
  rw [effectScore, cqMat_mul, trace_cqMat, Complex.re_sum]
  simp only [Complex.re_sum, effectScore]

omit [Fintype H] [DecidableEq H] in
theorem posSemidef_cqMat {f : Y → X → Matrix H H ℂ} (hf : ∀ y x, (f y x).PosSemidef) :
    (cqMat f).PosSemidef := by
  rw [cqMat_eq_sum]
  exact posSemidef_sum _ fun y _ => posSemidef_sum _ fun x _ =>
    ((LossBB84.posSemidef_single_self y).kronecker (hf y x)).kronecker
      (LossBB84.posSemidef_single_self x)

omit [Fintype H] in
theorem isEffect_cqMat {f : Y → X → Matrix H H ℂ} (hf : ∀ y x, IsEffect (f y x)) :
    IsEffect (cqMat f) := by
  refine ⟨posSemidef_cqMat fun y x => (hf y x).1, ?_⟩
  rw [← cqMat_one, cqMat_sub]
  exact posSemidef_cqMat fun y x => (hf y x).2

/-- A matrix on `Y × H`, block diagonal in `y`. -/
def cqY (g : Y → Matrix H H ℂ) : Matrix (Y × H) (Y × H) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then g i.1 i.2 j.2 else 0

omit [Fintype Y] [Fintype H] [DecidableEq H] in
theorem ptraceB_cqMat (f : Y → X → Matrix H H ℂ) :
    ptraceB (Y × H) X (cqMat f) = cqY fun y => ∑ x, f y x := by
  ext ⟨y, h⟩ ⟨y', h'⟩
  simp only [ptraceB_apply, cqMat, cqY, Matrix.of_apply, and_true, Matrix.sum_apply]
  split_ifs <;> simp

omit [Fintype X] [Fintype Y] [Fintype H] [DecidableEq H] in
theorem cqY_kronecker_smul_one (g : Y → Matrix H H ℂ) (c : ℂ) :
    cqY g ⊗ₖ (c • (1 : Matrix X X ℂ)) = cqMat fun y _ => c • g y := by
  ext ⟨⟨y, h⟩, x⟩ ⟨⟨y', h'⟩, x'⟩
  simp only [kroneckerMap_apply, cqY, cqMat, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hy : y = y' <;> by_cases hx : x = x' <;> simp [*, mul_comm]

/-- **Re-randomizing Alice's input**: `R_X(ζ) = Tr_X ζ ⊗ U_X`, `U_X = 1/|X|`. -/
noncomputable def rerandX (ζ : Matrix ((Y × H) × X) ((Y × H) × X) ℂ) :
    Matrix ((Y × H) × X) ((Y × H) × X) ℂ :=
  ptraceB (Y × H) X ζ ⊗ₖ (((Fintype.card X : ℂ)⁻¹) • (1 : Matrix X X ℂ))

omit [Fintype Y] [Fintype H] [DecidableEq H] in
theorem rerandX_cqMat (f : Y → X → Matrix H H ℂ) :
    rerandX (cqMat f) = cqMat fun y _ => ((Fintype.card X : ℂ)⁻¹) • ∑ x, f y x := by
  rw [rerandX, ptraceB_cqMat, cqY_kronecker_smul_one]

omit [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H] in
theorem rerandX_sub (ζ ξ : Matrix ((Y × H) × X) ((Y × H) × X) ℂ) :
    rerandX (ζ - ξ) = rerandX ζ - rerandX ξ := by
  ext i j
  simp [rerandX, kroneckerMap_apply, sub_mul]

/-- `R_X` is trace-norm contractive. -/
theorem traceNorm_rerandX_le [Nonempty X] (ζ : Matrix ((Y × H) × X) ((Y × H) × X) ℂ) :
    traceNorm (rerandX ζ) ≤ traceNorm ζ := by
  have hU : (((Fintype.card X : ℂ)⁻¹) • (1 : Matrix X X ℂ)).PosSemidef :=
    PosSemidef.one.smul (by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (by positivity))
  have htr : (trace (((Fintype.card X : ℂ)⁻¹) • (1 : Matrix X X ℂ))).re = 1 := by
    rw [trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀ (by
      exact_mod_cast Fintype.card_ne_zero)]
    simp
  refine (Broadcast.traceNorm_kronecker_le _ hU).trans ?_
  rw [htr, mul_one]
  exact traceNorm_ptraceB_le _

end CQ

/-! ### One round of a commitment attack -/

/-- **One round of a commitment attack** after a fixed history, in the Heisenberg picture: the
state, the commitment effects `K_x = √(M_A^x)`, `L_y = √(M_B^y)` (commuting) and the correctness
effects `G^{xy}` of the channels, exchange and answers that follow a conclusive commitment. -/
structure CommitRound (X Y H : Type) [Fintype H] [DecidableEq H] where
  /-- The state before the round's inputs arrive. -/
  state : Matrix H H ℂ
  state_psd : state.PosSemidef
  state_trace : trace state = 1
  /-- Alice's commitment effect `K_x = √(M_A^x)`. -/
  commitA : X → Matrix H H ℂ
  /-- Bob's commitment effect `L_y = √(M_B^y)`. -/
  commitB : Y → Matrix H H ℂ
  commitA_effect : ∀ x, IsEffect (commitA x)
  commitB_effect : ∀ y, IsEffect (commitB y)
  /-- The commitments act on different laboratories. -/
  commute : ∀ x y, commitA x * commitB y = commitB y * commitA x
  /-- The correctness effect `G^{xy}` (Heisenberg picture of the subsequent channels). -/
  correct : X → Y → Matrix H H ℂ
  correct_effect : ∀ x y, IsEffect (correct x y)

namespace CommitRound

variable {X Y H : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype H]
  [DecidableEq H] (S : CommitRound X Y H)

/-- The unnormalized state after both commitments: `K_x L_y ρ L_y K_x`. -/
def bothState (x : X) (y : Y) : Matrix H H ℂ :=
  S.commitA x * S.commitB y * S.state * S.commitB y * S.commitA x

/-- Alice commits (average over her input). -/
noncomputable def probA : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x, effectScore (S.commitA x * S.commitA x) S.state

/-- Bob commits (average over his input). -/
noncomputable def probB : ℝ :=
  (Fintype.card Y : ℝ)⁻¹ * ∑ y, effectScore (S.commitB y * S.commitB y) S.state

/-- Both commit (average over the inputs). -/
noncomputable def probBoth : ℝ :=
  ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ * ∑ x, ∑ y, (trace (S.bothState x y)).re

/-- Both commit and both answers are correct (average over the inputs). -/
noncomputable def correctBoth : ℝ :=
  ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ *
    ∑ x, ∑ y, effectScore (S.correct x y) (S.bothState x y)

/-- **The original-protocol bound** `p*` (`eq:seq-reference-security`): the same channels and
answers, applied to every input-independent state `σ`, succeed on average with probability at
most `p*`. -/
def OriginalBound (pstar : ℝ) : Prop :=
  ∀ σ : Matrix H H ℂ, σ.PosSemidef → trace σ = 1 →
    ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ * ∑ x, ∑ y, effectScore (S.correct x y) σ ≤ pstar

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem herm_commitA (x : X) : (S.commitA x)ᴴ = S.commitA x :=
  (S.commitA_effect x).1.isHermitian.eq

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem herm_commitB (y : Y) : (S.commitB y)ᴴ = S.commitB y :=
  (S.commitB_effect y).1.isHermitian.eq

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [DecidableEq H] in
/-- `K ρ K ≥ 0` for Hermitian `K`. -/
theorem posSemidef_sandwich {K M : Matrix H H ℂ} (hK : Kᴴ = K) (hM : M.PosSemidef) :
    (K * M * K).PosSemidef := by
  have := hM.mul_mul_conjTranspose_same K
  rwa [hK] at this

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem posSemidef_bothState (x : X) (y : Y) : (S.bothState x y).PosSemidef := by
  have h := posSemidef_sandwich (S.herm_commitA x)
    (posSemidef_sandwich (S.herm_commitB y) S.state_psd)
  unfold bothState
  simpa only [Matrix.mul_assoc] using h

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- `Tr(K_x L_y ρ L_y K_x) = Tr(K_x² (L_y ρ L_y))` (cyclicity). -/
theorem trace_bothState_eq_A (x : X) (y : Y) :
    trace (S.bothState x y) =
      trace (S.commitA x * S.commitA x * (S.commitB y * S.state * S.commitB y)) := by
  unfold bothState
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [DecidableEq H] in
/-- `Tr(A B ρ B A) = Tr(B² (A ρ A))` for commuting `A`, `B`. -/
theorem trace_sandwich_comm {A B ρ : Matrix H H ℂ} (hc : A * B = B * A) :
    trace (A * B * ρ * B * A) = trace (B * B * (A * ρ * A)) := by
  have e1 : trace (A * B * ρ * B * A) = trace (B * A * (A * B) * ρ) := by
    rw [show A * B * ρ * B * A = (A * B * ρ) * (B * A) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : trace (B * B * (A * ρ * A)) = trace (A * B * (B * A) * ρ) := by
    rw [show B * B * (A * ρ * A) = (B * B * A * ρ) * A by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e1, e2, hc]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- `Tr(K_x L_y ρ L_y K_x) = Tr(L_y² (K_x ρ K_x))` (cyclicity and commutation). -/
theorem trace_bothState_eq_B (x : X) (y : Y) :
    trace (S.bothState x y) =
      trace (S.commitB y * S.commitB y * (S.commitA x * S.state * S.commitA x)) :=
  trace_sandwich_comm (S.commute x y)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- `Re Tr(A² M) ≤ Re Tr(M)` for an effect `A` and `M ≥ 0`. -/
theorem re_trace_mul_self_mul_le {A M : Matrix H H ℂ} (hA : IsEffect A) (hM : M.PosSemidef) :
    (trace (A * A * M)).re ≤ (trace M).re := by
  have h1 : (1 - A * A).PosSemidef := by
    have := hA.2.add hA.sub_mul_self
    rwa [sub_add_sub_cancel] at this
  have := effectScore_nonneg h1 hM
  rw [effectScore, Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at this
  linarith

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem trace_sandwich_eq {K : Matrix H H ℂ} (hK : Kᴴ = K) :
    trace (K * S.state * K) = ((effectScore (K * K) S.state : ℝ) : ℂ) := by
  rw [Gentle.trace_eq_ofReal_re (posSemidef_sandwich hK S.state_psd), effectScore]
  congr 2
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem trace_bothState_real (x : X) (y : Y) :
    trace (S.bothState x y) = ((trace (S.bothState x y)).re : ℂ) :=
  Gentle.trace_eq_ofReal_re (S.posSemidef_bothState x y)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [DecidableEq H] in
theorem posSemidef_mul_self_of_herm {K : Matrix H H ℂ} (hK : Kᴴ = K) : (K * K).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self K
  rwa [hK] at this

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem probA_nonneg : 0 ≤ S.probA :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
    effectScore_nonneg (posSemidef_mul_self_of_herm (S.herm_commitA x)) S.state_psd)

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem probB_nonneg : 0 ≤ S.probB :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ =>
    effectScore_nonneg (posSemidef_mul_self_of_herm (S.herm_commitB y)) S.state_psd)

omit [DecidableEq X] [DecidableEq Y] in
theorem probBoth_nonneg : 0 ≤ S.probBoth :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    (Complex.nonneg_iff.mp (S.posSemidef_bothState x y).trace_nonneg).1)

omit [DecidableEq X] [DecidableEq Y] in
theorem probBoth_le_probA : S.probBoth ≤ S.probA := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · have h0 : S.probBoth = 0 := by simp [probBoth]
    rw [h0]
    exact S.probA_nonneg
  unfold probBoth probA
  have h : ∀ x y, (trace (S.bothState x y)).re ≤ effectScore (S.commitA x * S.commitA x) S.state :=
    fun x y => by
      rw [S.trace_bothState_eq_B, ← Complex.ofReal_re (effectScore _ _),
        ← S.trace_sandwich_eq (S.herm_commitA x)]
      exact re_trace_mul_self_mul_le (S.commitB_effect y)
        (posSemidef_sandwich (S.herm_commitA x) S.state_psd)
  calc ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ * ∑ x, ∑ y, (trace (S.bothState x y)).re
      ≤ ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ *
          ∑ x, ∑ _y : Y, effectScore (S.commitA x * S.commitA x) S.state :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y)
          (by positivity)
    _ = (Fintype.card X : ℝ)⁻¹ * ∑ x, effectScore (S.commitA x * S.commitA x) S.state := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        field_simp

omit [DecidableEq X] [DecidableEq Y] in
theorem probBoth_le_probB : S.probBoth ≤ S.probB := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have h0 : S.probBoth = 0 := by simp [probBoth]
    rw [h0]
    exact S.probB_nonneg
  unfold probBoth probB
  have h : ∀ x y, (trace (S.bothState x y)).re ≤ effectScore (S.commitB y * S.commitB y) S.state :=
    fun x y => by
      rw [S.trace_bothState_eq_A, ← Complex.ofReal_re (effectScore _ _),
        ← S.trace_sandwich_eq (S.herm_commitB y)]
      exact re_trace_mul_self_mul_le (S.commitA_effect x)
        (posSemidef_sandwich (S.herm_commitB y) S.state_psd)
  calc ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ * ∑ x, ∑ y, (trace (S.bothState x y)).re
      ≤ ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ *
          ∑ _x : X, ∑ y, effectScore (S.commitB y * S.commitB y) S.state :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y)
          (by positivity)
    _ = (Fintype.card Y : ℝ)⁻¹ * ∑ y, effectScore (S.commitB y * S.commitB y) S.state := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem effectScore_smul_right (E M : Matrix H H ℂ) (c : ℝ) :
    effectScore E ((c : ℂ) • M) = c * effectScore E M := by
  simp [effectScore, trace_smul]

theorem traceNorm_sub_le_add (A B C : Matrix ((Y × H) × X) ((Y × H) × X) ℂ) :
    traceNorm (A - C) ≤ traceNorm (A - B) + traceNorm (B - C) := by
  have := traceNorm_add_le (A - B) (B - C)
  rwa [sub_add_sub_cancel] at this

theorem traceNorm_sub_comm' (A B : Matrix ((Y × H) × X) ((Y × H) × X) ℂ) :
    traceNorm (A - B) = traceNorm (B - A) := by
  rw [← traceNorm_neg, neg_sub]

/-- **The one-round transfer lemma** (`lem:seq-one-round`, sharp form). If the original-protocol
bound `p*` holds and both attackers commit with probability `t > 0`, then
`correctBoth ≤ (p* + 2√(1 - t/b) + √(1 - t/a)) · t`, where `a`, `b` are the commitment
probabilities of Alice and Bob: conditional on a conclusive commitment, both answers are correct
with probability at most `p* + 2√ε_A + √ε_B`. -/
theorem correctBoth_le {pstar : ℝ} (hS : S.OriginalBound pstar) (ht : 0 < S.probBoth) :
    S.correctBoth ≤ (pstar + 2 * Real.sqrt (1 - S.probBoth / S.probB) +
      Real.sqrt (1 - S.probBoth / S.probA)) * S.probBoth := by
  classical
  set a := S.probA with ha_def
  set b := S.probB with hb_def
  set t := S.probBoth with ht_def
  have hta : t ≤ a := S.probBoth_le_probA
  have htb : t ≤ b := S.probBoth_le_probB
  have ha : 0 < a := ht.trans_le hta
  have hb : 0 < b := ht.trans_le htb
  have hXne : Nonempty X := by
    rcases isEmpty_or_nonempty X with hX | hX
    · exfalso
      have : t = 0 := by simp [ht_def, probBoth]
      linarith
    · exact hX
  have hYne : Nonempty Y := by
    rcases isEmpty_or_nonempty Y with hY | hY
    · exfalso
      have : t = 0 := by simp [ht_def, probBoth]
      linarith
    · exact hY
  set nX : ℝ := (Fintype.card X : ℝ) with hnX_def
  set nY : ℝ := (Fintype.card Y : ℝ) with hnY_def
  have hnX : 0 < nX := by rw [hnX_def]; exact_mod_cast Fintype.card_pos
  have hnY : 0 < nY := by rw [hnY_def]; exact_mod_cast Fintype.card_pos
  set w : ℝ := (nX * nY)⁻¹ with hw_def
  have hw : 0 < w := by positivity
  set KA := S.commitA
  set KB := S.commitB
  set ρ := S.state
  -- the real traces
  set eA : X → ℝ := fun x => effectScore (KA x * KA x) ρ with heA
  set eB : Y → ℝ := fun y => effectScore (KB y * KB y) ρ with heB
  set eAB : X → Y → ℝ := fun x y => (trace (S.bothState x y)).re with heAB
  have hsumA : ∑ x, eA x = nX * a := by
    rw [ha_def, probA, ← mul_assoc, mul_inv_cancel₀ hnX.ne', one_mul]
  have hsumB : ∑ y, eB y = nY * b := by
    rw [hb_def, probB, ← mul_assoc, mul_inv_cancel₀ hnY.ne', one_mul]
  have hsumAB : ∑ x, ∑ y, eAB x y = t / w := by
    rw [ht_def, probBoth, hw_def]
    field_simp
    rfl
  -- the blocks
  let fA : Y → X → Matrix H H ℂ := fun _ x => ((w / a : ℝ) : ℂ) • (KA x * ρ * KA x)
  let fB : Y → X → Matrix H H ℂ := fun y _ => ((w / b : ℝ) : ℂ) • (KB y * ρ * KB y)
  let fAB : Y → X → Matrix H H ℂ := fun y x => ((w / t : ℝ) : ℂ) • S.bothState x y
  let σA : Matrix H H ℂ := (((nX * a)⁻¹ : ℝ) : ℂ) • ∑ x, KA x * ρ * KA x
  let ωA := cqMat fA
  let ωB := cqMat fB
  let ωAB := cqMat fAB
  let KAg := cqMat fun (_ : Y) x => KA x
  let KBg := cqMat fun y (_ : X) => KB y
  let Gg := cqMat fun y x => S.correct x y
  have hKAh : ∀ x, (KA x)ᴴ = KA x := S.herm_commitA
  have hKBh : ∀ y, (KB y)ᴴ = KB y := S.herm_commitB
  have hreA : ∀ x, (trace (KA x * ρ * KA x)).re = eA x := fun x => by
    rw [S.trace_sandwich_eq (hKAh x), Complex.ofReal_re]
  have hreB : ∀ y, (trace (KB y * ρ * KB y)).re = eB y := fun y => by
    rw [S.trace_sandwich_eq (hKBh y), Complex.ofReal_re]
  have hsm : ∀ (c : ℝ), 0 ≤ c → ∀ M : Matrix H H ℂ, M.PosSemidef → ((c : ℂ) • M).PosSemidef :=
    fun c hc M hM => hM.smul (Complex.zero_le_real.mpr hc)
  -- positivity and traces of the three states
  have hωA : ωA.PosSemidef := posSemidef_cqMat fun y x =>
    hsm _ (by positivity) _ (posSemidef_sandwich (hKAh x) S.state_psd)
  have hωB : ωB.PosSemidef := posSemidef_cqMat fun y x =>
    hsm _ (by positivity) _ (posSemidef_sandwich (hKBh y) S.state_psd)
  have hωAB : ωAB.PosSemidef := posSemidef_cqMat fun y x =>
    hsm _ (by positivity) _ (S.posSemidef_bothState x y)
  have hretr : ∀ (f : Y → X → Matrix H H ℂ), (trace (cqMat f)).re =
      ∑ y, ∑ x, (trace (f y x)).re := fun f => by
    rw [trace_cqMat, Complex.re_sum]
    simp only [Complex.re_sum]
  have hresmul : ∀ (c : ℝ) (M : Matrix H H ℂ), (trace ((c : ℂ) • M)).re = c * (trace M).re :=
    fun c M => by simp [trace_smul]
  have htrA : trace ωA = 1 := by
    have h : (trace ωA).re = 1 := by
      rw [hretr]
      simp only [fA, hresmul, hreA, ← Finset.mul_sum, hsumA, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rw [← hnY_def, hw_def]
      field_simp
    rw [Gentle.trace_eq_ofReal_re hωA, h, Complex.ofReal_one]
  have htrB : trace ωB = 1 := by
    have h : (trace ωB).re = 1 := by
      rw [hretr]
      simp only [fB, hresmul, hreB, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, hsumB]
      rw [← hnX_def, hw_def]
      field_simp
    rw [Gentle.trace_eq_ofReal_re hωB, h, Complex.ofReal_one]
  have htrAB : trace ωAB = 1 := by
    have h : (trace ωAB).re = 1 := by
      rw [hretr]
      simp only [fAB, hresmul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      change w / t * ∑ x, ∑ y, eAB x y = 1
      rw [hsumAB]
      field_simp
    rw [Gentle.trace_eq_ofReal_re hωAB, h, Complex.ofReal_one]
  -- the commitment probabilities on the three states
  have hpA : effectScore (KBg * KBg) ωA = t / a := by
    rw [cqMat_mul, effectScore_cqMat]
    simp only [fA, effectScore_smul_right, ← Finset.mul_sum]
    have h : ∀ x y, effectScore (KB y * KB y) (KA x * ρ * KA x) = eAB x y := fun x y => by
      simp only [effectScore, heAB, S.trace_bothState_eq_B]
      rfl
    simp only [h]
    rw [Finset.sum_comm, hsumAB]
    field_simp
  have hpB : effectScore (KAg * KAg) ωB = t / b := by
    rw [cqMat_mul, effectScore_cqMat]
    simp only [fB, effectScore_smul_right, ← Finset.mul_sum]
    have h : ∀ x y, effectScore (KA x * KA x) (KB y * ρ * KB y) = eAB x y := fun x y => by
      simp only [effectScore, heAB, S.trace_bothState_eq_A]
      rfl
    simp only [h]
    rw [Finset.sum_comm, hsumAB]
    field_simp
  have hsandA : (((t / a : ℝ) : ℂ))⁻¹ • (KBg * ωA * KBg) = ωAB := by
    rw [cqMat_mul, cqMat_mul, cqMat_smul]
    congr 1
    funext y x
    have hc : KB y * KA x = KA x * KB y := (S.commute x y).symm
    have e : KB y * (KA x * ρ * KA x) * KB y = S.bothState x y := by
      unfold bothState
      rw [show KB y * (KA x * ρ * KA x) * KB y = (KB y * KA x) * ρ * (KA x * KB y) by
          simp only [Matrix.mul_assoc],
        show S.commitA x * S.commitB y * S.state * S.commitB y * S.commitA x =
          (KA x * KB y) * ρ * (KB y * KA x) by simp only [Matrix.mul_assoc]; rfl, hc]
    simp only [fA, fAB, Matrix.mul_smul, Matrix.smul_mul, smul_smul, e]
    congr 1
    push_cast
    field_simp
  have hsandB : (((t / b : ℝ) : ℂ))⁻¹ • (KAg * ωB * KAg) = ωAB := by
    rw [cqMat_mul, cqMat_mul, cqMat_smul]
    congr 1
    funext y x
    have e : KA x * (KB y * ρ * KB y) * KA x = S.bothState x y := by
      unfold bothState
      simp only [Matrix.mul_assoc]
      rfl
    simp only [fB, fAB, Matrix.mul_smul, Matrix.smul_mul, smul_smul, e]
    congr 1
    push_cast
    field_simp
  -- the gentle measurement lemma, twice
  have hg1 : traceNorm (ωA - ωAB) ≤ 2 * Real.sqrt (1 - t / a) := by
    have h := Gentle.traceNorm_sub_gentle_le hωA htrA
      (isEffect_cqMat fun y (_ : X) => S.commitB_effect y) (by rw [hpA]; positivity)
    rw [hpA] at h
    rwa [hsandA] at h
  have hg2 : traceNorm (ωB - ωAB) ≤ 2 * Real.sqrt (1 - t / b) := by
    have h := Gentle.traceNorm_sub_gentle_le hωB htrB
      (isEffect_cqMat fun (_ : Y) x => S.commitA_effect x) (by rw [hpB]; positivity)
    rw [hpB] at h
    rwa [hsandB] at h
  -- re-randomizing Alice's input
  have hRB : rerandX ωB = ωB := by
    rw [rerandX_cqMat]
    congr 1
    funext y x
    simp only [fB, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  have hRA : rerandX ωA = cqMat fun (_ : Y) (_ : X) => ((w : ℝ) : ℂ) • σA := by
    rw [rerandX_cqMat]
    congr 1
    funext y x
    simp only [fA, σA, ← Finset.smul_sum, smul_smul]
    congr 1
    rw [hw_def, hnX_def]
    push_cast
    field_simp
  have hσA : σA.PosSemidef := hsm _ (by positivity) _
    (posSemidef_sum _ fun x _ => posSemidef_sandwich (hKAh x) S.state_psd)
  have hσA1 : trace σA = 1 := by
    have h : (trace σA).re = 1 := by
      simp only [σA, hresmul, trace_sum, Complex.re_sum, hreA, hsumA]
      field_simp
    rw [Gentle.trace_eq_ofReal_re hσA, h, Complex.ofReal_one]
  have htrR : trace (rerandX ωA) = 1 := by
    rw [hRA, trace_cqMat]
    simp only [trace_smul, hσA1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul,
      mul_one]
    rw [hw_def, hnX_def, hnY_def]
    push_cast
    field_simp
  -- the correctness test
  have hGAB : effectScore Gg ωAB = S.correctBoth / t := by
    rw [effectScore_cqMat]
    simp only [fAB, effectScore_smul_right, ← Finset.mul_sum]
    rw [Finset.sum_comm, correctBoth, hw_def, hnX_def, hnY_def]
    field_simp
  have hGR : effectScore Gg (rerandX ωA) ≤ pstar := by
    rw [hRA, effectScore_cqMat]
    simp only [effectScore_smul_right, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have := hS σA hσA hσA1
    rw [hw_def, hnX_def, hnY_def]
    exact this
  have hdist := abs_effectScore_sub_le_traceDist
    (isEffect_cqMat fun y x => S.correct_effect x y) (htrAB.trans htrR.symm) (E := Gg)
  have hchain : traceNorm (ωAB - rerandX ωA) ≤
      2 * (2 * Real.sqrt (1 - t / b)) + 2 * Real.sqrt (1 - t / a) := by
    have h1 := traceNorm_sub_le_add ωAB ωB (rerandX ωA)
    have h2 : traceNorm (ωB - rerandX ωA) ≤ traceNorm (ωB - ωA) := by
      conv_lhs => rw [← hRB]
      rw [← rerandX_sub]
      exact traceNorm_rerandX_le _
    have h3 := traceNorm_sub_le_add ωB ωAB ωA
    rw [traceNorm_sub_comm' ωAB ωB] at h1
    rw [traceNorm_sub_comm' ωAB ωA] at h3
    linarith
  rw [Broadcast.traceDist, hGAB] at hdist
  have hle : S.correctBoth / t ≤ pstar + 2 * Real.sqrt (1 - t / b) + Real.sqrt (1 - t / a) := by
    have := (abs_le.mp hdist).2
    linarith
  rwa [div_le_iff₀ ht] at hle

/-- **`lem:seq-one-round`**: conditional on a conclusive commitment, both answers are correct with
probability at most `p* + 3√ε`, `ε = commitInconsistency t (a - t) (b - t)
= max(Pr[c_A = 0 | c_B = 1], Pr[c_B = 0 | c_A = 1])`. -/
theorem correctBoth_le_commitInconsistency {pstar : ℝ} (hS : S.OriginalBound pstar)
    (ht : 0 < S.probBoth) :
    S.correctBoth ≤ (pstar + 3 * Real.sqrt (commitInconsistency S.probBoth
      (S.probA - S.probBoth) (S.probB - S.probBoth))) * S.probBoth := by
  have h := S.correctBoth_le hS ht
  have ha : 0 < S.probA := ht.trans_le S.probBoth_le_probA
  have hb : 0 < S.probB := ht.trans_le S.probBoth_le_probB
  set ε := commitInconsistency S.probBoth (S.probA - S.probBoth) (S.probB - S.probBoth)
  have hεb : 1 - S.probBoth / S.probB ≤ ε := by
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    rw [add_sub_cancel]
    field_simp
  have hεa : 1 - S.probBoth / S.probA ≤ ε := by
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    rw [add_sub_cancel]
    field_simp
  have h1 := Real.sqrt_le_sqrt hεb
  have h2 := Real.sqrt_le_sqrt hεa
  have := S.probBoth_nonneg
  nlinarith

/-- **The verifiers' outcome law** of one commitment round: inconclusive, Alice only, Bob only,
both commit and both correct, both commit and not both correct. -/
noncomputable def outcomeLaw : CommitOutcome → ℝ
  | .inconclusive => 1 - S.probA - S.probB + S.probBoth
  | .aliceOnly => S.probA - S.probBoth
  | .bobOnly => S.probB - S.probBoth
  | .correct => S.correctBoth
  | .incorrect => S.probBoth - S.correctBoth

end CommitRound

/-- **An adaptive commitment attack realized by quantum rounds**: after every mismatch-free
history the round's outcome law is that of some commitment round (any finite registers, any
state depending on the history) whose channels obey the original-protocol bound `p*`. -/
def RealizedByCommitRounds (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (pstar : ℝ) (L : NLQC.Math.AdaptiveLaw CommitOutcome) : Prop :=
  ∀ h, MismatchFree h → ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H)
    (S : CommitRound X Y H), S.OriginalBound pstar ∧ L.law h = S.outcomeLaw

/-- **Quantum rounds satisfy the one-round hypothesis.** -/
theorem RealizedByCommitRounds.roundCorrectnessBound {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {pstar : ℝ} {L : NLQC.Math.AdaptiveLaw CommitOutcome}
    (hL : RealizedByCommitRounds X Y pstar L) : RoundCorrectnessBound pstar L := by
  intro h hfree ht
  obtain ⟨H, _, _, S, hS, hlaw⟩ := hL h hfree
  simp only [hlaw, CommitRound.outcomeLaw] at ht ⊢
  have ht' : 0 < S.probBoth := by linarith
  have e : S.correctBoth + (S.probBoth - S.correctBoth) = S.probBoth := by ring
  rw [e]
  exact S.correctBoth_le_commitInconsistency hS ht'

/-- **Operational adaptive soundness** (`thm:seq-soundness` from `lem:seq-one-round`). If every
round of an adaptive attack is a quantum commitment round obeying the original-protocol bound
`p*` (the same `p*` after every history), then for `Δ = 1 - γ - p* > 0` the attack is accepted with
probability at most `exp(-2kΔ²/19)`, for every number of rounds. -/
theorem prob_accepts_le_of_realized {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {pstar γ : ℝ} {L : NLQC.Math.AdaptiveLaw CommitOutcome}
    (hL : RealizedByCommitRounds X Y pstar L) (hΔ : 0 < 1 - γ - pstar) (k m : ℕ) :
    L.prob m (Accepts k γ) [] ≤ Real.exp (-(2 * k * (1 - γ - pstar) ^ 2 / 19)) :=
  prob_accepts_le hL.roundCorrectnessBound hΔ k m

end NLQC.Core.Commitment
