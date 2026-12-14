module

public import NLQC.Core.Workspace.MVLGatePreparation
public import NLQC.Math.CeilLog

@[expose] public section

/-!
# May–Verduyn Lunel: gate lower bounds by reduction to entanglement-assisted SMP
-/

namespace NLQC.Papers.MayVerduynLunel

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core NLQC.Core.LossBB84
  NLQC.Core.BB84Game NLQC.Core.DecoderScore NLQC.Core.MVLGate NLQC.Core.Broadcast
open scoped Kronecker ComplexOrder

section Means

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem uniformMean_affine (g h : X → Y → ℝ) (k : ℝ) :
    uniformMean (fun x y => 1 - g x y - h x y + k * h x y) =
      1 - uniformMean g - uniformMean h + k * uniformMean h := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  simp only [uniformMean, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **Theorem 8** (`thm:reduction`, `eq:fRgatelowerbound`; non-strict, see
`reduction_strict_false`). A lossy `f`-BB84 strategy whose first-round branches use at most
`G_A, M_A` (Alice) and `G_B, M_B` (Bob) gates and measurements, on any initial state `Ψ` fixed
before the inputs, gives an entanglement-assisted SMP protocol with uniform error at most
`(E + 2sL)/(2s)` and `(⌈log₂ q⌉ + 2)(2C_G + C_M)` bits, `C_G = G_A + G_B`, `C_M = M_A + M_B`. -/
theorem reduction {q : ℕ} (S : Strategy X Y q) (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ)
    (hΨ : star Ψ ⬝ᵥ Ψ = 1) {GA MA GB MB : ℕ} (hA : ∀ x, (S.progA x).Bounded GA MA)
    (hB : ∀ y, (S.progB y).Bounded GB MB) (f : X → Y → Bool) :
    HasMVLSMPProtocol f (transcriptBits q GA MA) (transcriptBits q GB MB)
        ((1 - uniformMean (fun x y => S.correctProb Ψ (f x y) x y) - uniformMean (S.bothProb Ψ) +
            2 * Real.sin (Real.pi / 8) ^ 2 * uniformMean (S.bothProb Ψ)) /
          (2 * Real.sin (Real.pi / 8) ^ 2)) ∧
      transcriptBits q GA MA + transcriptBits q GB MB =
        (Nat.clog 2 q + 2) * (2 * (GA + GB) + (MA + MB)) := by
  refine ⟨?_, transcriptBits_add q GA MA GB MB⟩
  have h := exists_hasMVLSMPProtocol_uniform S Ψ hΨ hA hB f
  have hz : uniformMean (S.zScore Ψ f) =
      1 - uniformMean (fun x y => S.correctProb Ψ (f x y) x y) - uniformMean (S.bothProb Ψ) +
        2 * lossWeight * uniformMean (S.bothProb Ψ) :=
    uniformMean_affine (fun x y => S.correctProb Ψ (f x y) x y) (S.bothProb Ψ) (2 * lossWeight)
  rwa [hz, lossWeight_eq_sin_sq] at h

/-- **The gate lower bound** (`eq:fRgatelowerbound`): if every `SMP*` protocol for `f` with
uniform error at most `ε' ≥ (E + 2sL)/(2s)` uses at least `k` bits, then
`(⌈log₂ q⌉ + 2)(2C_G + C_M) ≥ k`. -/
theorem gate_lower_bound {q : ℕ} (S : Strategy X Y q) (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ)
    (hΨ : star Ψ ⬝ᵥ Ψ = 1) {GA MA GB MB : ℕ} (hA : ∀ x, (S.progA x).Bounded GA MA)
    (hB : ∀ y, (S.progB y).Bounded GB MB) (f : X → Y → Bool) {k : ℕ} {ε' : ℝ}
    (hLB : MVLSMPLowerBound f k ε')
    (hε : (1 - uniformMean (fun x y => S.correctProb Ψ (f x y) x y) - uniformMean (S.bothProb Ψ) +
        2 * Real.sin (Real.pi / 8) ^ 2 * uniformMean (S.bothProb Ψ)) /
          (2 * Real.sin (Real.pi / 8) ^ 2) ≤ ε') :
    k ≤ (Nat.clog 2 q + 2) * (2 * (GA + GB) + (MA + MB)) := by
  obtain ⟨h, hbits⟩ := reduction S Ψ hΨ hA hB f
  rw [← hbits]
  exact hLB _ _ (h.mono hε)

/-- **Remark 9** (slow quantum information). The reduction holds for the operational game with
ideal BB84 inputs and an **arbitrary fixed preparation isometry** `V` of the input qubit into the
players' registers (early processing before `x, y` arrive; `standardPrep` is the standard model,
`standardPrep_isometry`). -/
theorem remark_slow_quantum_information {q : ℕ} (S : Strategy X Y q)
    {V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ} (hV : Vᴴ * V = 1) {GA MA GB MB : ℕ}
    (hA : ∀ x, (S.progA x).Bounded GA MA) (hB : ∀ y, (S.progB y).Bounded GB MB)
    (f : X → Y → Bool) :
    HasMVLSMPProtocol f (transcriptBits q GA MA) (transcriptBits q GB MB)
      ((1 - uniformMean (S.prepCorrect V bb84Effect f) - uniformMean (S.prepBoth V bb84Effect f) +
          2 * Real.sin (Real.pi / 8) ^ 2 * uniformMean (S.prepBoth V bb84Effect f)) /
        (2 * Real.sin (Real.pi / 8) ^ 2)) := by
  have h := exists_hasMVLSMPProtocol_uniform S (prepVec V) (star_prepVec_dotProduct hV) hA hB f
  have hz : uniformMean (S.zScore (prepVec V) f) = uniformMean (S.prepZ V bb84Effect f) := by
    congr 1
    funext x y
    exact S.zScore_prepVec V f x y
  rw [hz] at h
  have hz' : uniformMean (S.prepZ V bb84Effect f) =
      1 - uniformMean (S.prepCorrect V bb84Effect f) - uniformMean (S.prepBoth V bb84Effect f) +
        2 * lossWeight * uniformMean (S.prepBoth V bb84Effect f) :=
    uniformMean_affine (S.prepCorrect V bb84Effect f) (S.prepBoth V bb84Effect f) _
  rwa [hz', lossWeight_eq_sin_sq] at h

/-- **Lemma 7** (`lemma:imperfectpreparation`). Prepared states `ρ^θ_z` of trace one within
half-trace distance `ζ` of the BB84 states: on every input, and on average,
`|(E_ζ + 2sL_ζ) - (E + 2sL)| ≤ ζ`, where `E_ζ, L_ζ` belong to the prepared and `E, L` to the
ideal inputs. -/
theorem imperfect_preparation {q : ℕ} (S : Strategy X Y q)
    {V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    {ρin : Bool → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hρ1 : ∀ θ z, trace (ρin θ z) = 1) {ζ : ℝ}
    (hζ : ∀ θ z, traceDist (ρin θ z) (bb84Effect θ z) ≤ ζ) (f : X → Y → Bool) :
    (∀ x y, |(1 - S.prepCorrect V ρin f x y - S.prepBoth V ρin f x y +
          2 * Real.sin (Real.pi / 8) ^ 2 * S.prepBoth V ρin f x y) -
        (1 - S.prepCorrect V bb84Effect f x y - S.prepBoth V bb84Effect f x y +
          2 * Real.sin (Real.pi / 8) ^ 2 * S.prepBoth V bb84Effect f x y)| ≤ ζ) ∧
      |uniformMean (S.prepZ V ρin f) - uniformMean (S.prepZ V bb84Effect f)| ≤ ζ := by
  have hx := S.abs_prepZ_sub_le hV hρ1 hζ f
  refine ⟨fun x y => ?_, ?_⟩
  · have := hx x y
    rwa [Strategy.prepZ, Strategy.prepZ, lossWeight_eq_sin_sq] at this
  · rw [abs_le] at *
    have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
    have hc : (0 : ℝ) < Fintype.card X * Fintype.card Y := mul_pos hX hY
    have hsum : ∀ g : X → Y → ℝ, (∀ x y, g x y ≤ ζ) → uniformMean g ≤ ζ := fun g hg => by
      rw [uniformMean, div_le_iff₀ hc]
      calc ∑ x, ∑ y, g x y ≤ ∑ _x : X, ∑ _y : Y, ζ :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hg x y
        _ = ζ * (Fintype.card X * Fintype.card Y) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    have hsub : ∀ g h : X → Y → ℝ, uniformMean g - uniformMean h =
        uniformMean (fun x y => g x y - h x y) := fun g h => by
      simp only [uniformMean, Finset.sum_sub_distrib, sub_div]
    constructor
    · have := hsum (fun x y => S.prepZ V bb84Effect f x y - S.prepZ V ρin f x y)
        (fun x y => by have := (abs_le.mp (hx x y)).1; linarith)
      rw [← hsub] at this
      linarith
    · have := hsum (fun x y => S.prepZ V ρin f x y - S.prepZ V bb84Effect f x y)
        (fun x y => (abs_le.mp (hx x y)).2)
      rwa [← hsub] at this

/-- **Theorem 10** (`thm:reduction_imperfect`; non-strict). Prepared states of trace one within
half-trace distance `ζ` of the BB84 states, mean joint loss `L < 1` and conditional error
`ε = E/(1 - L)` (`E = 1 - C - L`): an `SMP*` protocol with the transcript budgets and uniform
error at most `(ε(1 - L)/s + 2L + ζ/s)/2`. -/
theorem reduction_imperfect {q : ℕ} (S : Strategy X Y q)
    {V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    {ρin : Bool → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hρ1 : ∀ θ z, trace (ρin θ z) = 1) {ζ : ℝ}
    (hζ : ∀ θ z, traceDist (ρin θ z) (bb84Effect θ z) ≤ ζ) {GA MA GB MB : ℕ}
    (hA : ∀ x, (S.progA x).Bounded GA MA) (hB : ∀ y, (S.progB y).Bounded GB MB)
    (f : X → Y → Bool) (hL : uniformMean (S.prepBoth V ρin f) < 1) :
    HasMVLSMPProtocol f (transcriptBits q GA MA) (transcriptBits q GB MB)
      ((((1 - uniformMean (S.prepCorrect V ρin f) - uniformMean (S.prepBoth V ρin f)) /
            (1 - uniformMean (S.prepBoth V ρin f))) * (1 - uniformMean (S.prepBoth V ρin f)) /
            Real.sin (Real.pi / 8) ^ 2 +
          2 * uniformMean (S.prepBoth V ρin f) + ζ / Real.sin (Real.pi / 8) ^ 2) / 2) := by
  have h := exists_hasMVLSMPProtocol_uniform_prep S hV hρ1 hζ hA hB f
  have hz : uniformMean (S.prepZ V ρin f) =
      1 - uniformMean (S.prepCorrect V ρin f) - uniformMean (S.prepBoth V ρin f) +
        2 * lossWeight * uniformMean (S.prepBoth V ρin f) :=
    uniformMean_affine (S.prepCorrect V ρin f) (S.prepBoth V ρin f) _
  rw [hz, lossWeight_eq_sin_sq] at h
  convert h using 1
  have hs : 0 < Real.sin (Real.pi / 8) ^ 2 := by
    have := lossWeight_pos
    rwa [lossWeight_eq_sin_sq] at this
  have hL' : 1 - uniformMean (S.prepBoth V ρin f) ≠ 0 := by linarith
  set s := Real.sin (Real.pi / 8) ^ 2
  field_simp

end Means

/-! ### The strict inequality is false: an attack with `E = L = 0` for `f ≡ 0` -/

/-- The bit of a Boolean. -/
def strictBit (b : Bool) : Fin 2 := if b then 1 else 0

/-- One qubit (with a trivial factor) measured in the computational basis; trivial gates. -/
noncomputable abbrev strictSemA : Semantics 1 (Fin 2 × Unit) where
  gate _ _ _ := 1
  gate_unitary _ _ _ := by simp
  meas _ b := diagonal fun r => if r.1 = strictBit b then 1 else 0
  meas_complete _ := by
    ext ⟨i, u⟩ ⟨j, v⟩
    fin_cases i <;> fin_cases j <;> simp [strictBit, diagonal, Matrix.mul_apply]

/-- Bob's trivial register. -/
noncomputable abbrev strictSemB : Semantics 1 Unit where
  gate _ _ _ := 1
  gate_unitary _ _ _ := by simp
  meas _ b := if b then 0 else 1
  meas_complete _ := by simp

/-- The answer read from Alice's transcript: the outcome of her single measurement. -/
def strictAnswer : List (Step 1) → Answer
  | [Step.meas _ b] => some (strictBit b)
  | _ => none

/-- The deterministic POVM answering `o₀`. -/
noncomputable def strictConstPOVM (A : Type) [Fintype A] [DecidableEq A] (o₀ : Answer) :
    FinitePOVM A Answer where
  effect o := if o = o₀ then 1 else 0
  positive o := by
    split_ifs
    · exact PosSemidef.one
    · exact PosSemidef.zero
  normalized := by simp [Finset.sum_ite_eq']

/-- **The attack for `f ≡ 0`**: Alice measures the input qubit in the computational basis
(`C_G = 0`, `C_M = 1`), the outcome is broadcast in the classical transcript, and both players
answer it. No shared entanglement. -/
noncomputable abbrev strictStrategy : Strategy Unit Unit 1 where
  RegA := Fin 2 × Unit
  RegB := Unit
  MemA := Fin 2 × Unit
  MemB := Unit
  semA := strictSemA
  semB := strictSemB
  progA _ := .meas 0 fun _ => .halt
  progB _ := .halt
  exchange _ _ := 1
  exchange_isometry _ _ := by simp
  decA _ _ tA _ := strictConstPOVM _ (strictAnswer tA)
  decB _ _ tA _ := strictConstPOVM _ (strictAnswer tA)

/-- The ideal input: the standard preparation without a shared resource. -/
noncomputable def strictPrep : Matrix (strictStrategy.RegA × strictStrategy.RegB) (Fin 2) ℂ :=
  standardPrep (fun _ : Unit × Unit => (1 : ℂ))

theorem strictConstPOVM_kron {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (o₀ o o' : Answer) :
    (strictConstPOVM A o₀).effect o ⊗ₖ (strictConstPOVM B o₀).effect o' =
      if o = o₀ ∧ o' = o₀ then 1 else 0 := by
  simp only [strictConstPOVM]
  by_cases h : o = o₀ <;> by_cases h' : o' = o₀ <;> simp [h, h']

theorem strict_gram (b : Bool) :
    (strictStrategy.branchOp [Step.meas 0 b] [] * strictPrep)ᴴ *
        (strictStrategy.branchOp [Step.meas 0 b] [] * strictPrep) =
      bb84Effect false (strictBit b) := by
  ext i j
  simp only [Strategy.branchOp, Semantics.kraus, Semantics.stepOp, strictPrep, bb84Effect,
    pureState, qubitBasis]
  fin_cases i <;> fin_cases j <;> cases b <;>
    simp [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, diagonal, strictBit,
      vecMulVec_apply, standardPrep, compVec, Fintype.sum_prod_type]

theorem strict_opEffect (o o' : Answer) :
    strictStrategy.opEffect strictPrep () () o o' =
      ∑ b : Bool, if o = some (strictBit b) ∧ o' = some (strictBit b) then
        bb84Effect false (strictBit b) else 0 := by
  simp only [Strategy.opEffect, Program.paths, Finset.sum_disjUnion, Finset.sum_map,
    Finset.sum_singleton, consEmb, Function.Embedding.coeFn_mk, Fintype.sum_bool]
  rw [strictConstPOVM_kron, strictConstPOVM_kron, add_comm]
  simp only [strictAnswer]
  congr 1
  · by_cases h : o = some (strictBit true) ∧ o' = some (strictBit true)
    · simp only [h, and_self, ↓reduceIte, Matrix.mul_one]
      exact strict_gram _
    · simp only [h, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul]
  · by_cases h : o = some (strictBit false) ∧ o' = some (strictBit false)
    · simp only [h, and_self, ↓reduceIte, Matrix.mul_one]
      exact strict_gram _
    · simp only [h, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul]

theorem strict_prepCorrect :
    strictStrategy.prepCorrect strictPrep bb84Effect (fun _ _ => false) () () = 1 := by
  simp only [Strategy.prepCorrect, Strategy.opProb_eq, strict_opEffect, Fin.sum_univ_two,
    Fintype.sum_bool, strictBit]
  simp [effectScore, re_trace_bb84Effect_mul_self]

theorem strict_prepBoth :
    strictStrategy.prepBoth strictPrep bb84Effect (fun _ _ => false) () () = 0 := by
  simp [Strategy.prepBoth, Strategy.opProb_eq, strict_opEffect, effectScore]

theorem strict_bounded :
    (∀ x, (strictStrategy.progA x).Bounded 0 1) ∧ ∀ y, (strictStrategy.progB y).Bounded 0 0 := by
  refine ⟨fun x t ht => ?_, fun y t ht => ?_⟩
  · simp only [Program.paths, Finset.disjUnion_eq_union, Finset.mem_union, Finset.mem_map,
      Finset.mem_singleton, consEmb, Function.Embedding.coeFn_mk] at ht
    rcases ht with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp [gateCount, measCount]
  · simp only [Program.paths, Finset.mem_singleton] at ht
    subst ht
    simp [gateCount, measCount]

/-- **The printed strict inequality of Theorems 8 and 10 is false.** For `f ≡ 0` and the ideal
BB84 input (`standardPrep`, no resource), the one-measurement attack `strictStrategy` has
`C = 1`, `L = 0`, hence `E + 2sL = 0` (and `ε = 0`, `ζ = 0`), while every `SMP*` protocol has
error `≥ 0`: no protocol satisfies the printed `ε' < (E + 2sL)/(2s)`. -/
theorem reduction_strict_false :
    strictPrepᴴ * strictPrep = 1 ∧
      (∀ x, (strictStrategy.progA x).Bounded 0 1) ∧
      (∀ y, (strictStrategy.progB y).Bounded 0 0) ∧
      uniformMean (strictStrategy.prepCorrect strictPrep bb84Effect fun _ _ => false) = 1 ∧
      uniformMean (strictStrategy.prepBoth strictPrep bb84Effect fun _ _ => false) = 0 ∧
      uniformMean (strictStrategy.zScore (prepVec strictPrep) fun _ _ => false) = 0 ∧
      ∀ (mA mB : ℕ) (P : MVLSMPProtocol Unit Unit mA mB),
        ¬ P.uniformError (fun _ _ => false) <
          uniformMean (strictStrategy.zScore (prepVec strictPrep) fun _ _ => false) /
            (2 * lossWeight) := by
  have hz : uniformMean (strictStrategy.zScore (prepVec strictPrep) fun _ _ => false) = 0 := by
    simp only [uniformMean, Finset.univ_unique, Finset.sum_singleton]
    rw [Strategy.zScore_prepVec, Strategy.prepZ, strict_prepCorrect, strict_prepBoth]
    norm_num
  refine ⟨standardPrep_isometry (by simp [dotProduct]), strict_bounded.1, strict_bounded.2,
    ?_, ?_, hz, fun mA mB P => ?_⟩
  · simp [uniformMean, strict_prepCorrect]
  · simp [uniformMean, strict_prepBoth]
  · rw [hz, zero_div, not_lt]
    exact P.uniformError_nonneg _

/-! ### Bit counting -/

/-- **The printed bit budget is too small** for variable-length adaptive transcripts: with one
wire and one measurement, `(log₂ 1 + 1)(2 · 0 + 1) = 1` bit, but three transcripts. -/
theorem printed_bit_budget_too_small :
    2 ^ ((Nat.clog 2 1 + 1) * (2 * 0 + 1)) < (boundedTranscripts 1 0 1).card := by
  rw [card_boundedTranscripts_one_zero_one]
  norm_num

/-- **Our budget in terms of the real logarithm**:
`(⌈log₂ q⌉ + 2)(2G + M) < (log₂ q + 3)(2G + M)` for `q ≥ 1` and `2G + M > 0`. -/
theorem transcriptBits_lt_logb {q G M : ℕ} (hq : 1 ≤ q) (hGM : 0 < 2 * G + M) :
    (transcriptBits q G M : ℝ) < (Real.logb 2 q + 3) * (2 * G + M) := by
  have h := NLQC.Math.clog_lt_logb_add_one 2 hq
  simp only [Nat.cast_ofNat] at h
  have hpos : (0 : ℝ) < 2 * G + M := by exact_mod_cast hGM
  rw [transcriptBits]
  push_cast
  nlinarith

end NLQC.Papers.MayVerduynLunel
