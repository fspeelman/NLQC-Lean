module

public import NLQC.Core.Games.DecoderScore

@[expose] public section

/-!
# Entanglement-assisted classical SMP protocols
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core.DecoderScore
open scoped Kronecker ComplexOrder

/-- **An entanglement-assisted classical SMP protocol** for inputs `X × Y` with `mA`-bit
messages from Alice and `mB`-bit messages from Bob: shared randomness, a shared pure state on
finite registers, local POVMs producing the messages, and a randomized referee. -/
structure MVLSMPProtocol (X Y : Type) (mA mB : ℕ) where
  /-- The shared randomness. -/
  Rand : Type
  [randFintype : Fintype Rand]
  /-- Its distribution. -/
  randDist : Rand → ℝ
  randDist_nonneg : ∀ r, 0 ≤ randDist r
  sum_randDist : ∑ r, randDist r = 1
  /-- Alice's share of the entangled state. -/
  RegA : Type
  [regAFintype : Fintype RegA]
  [regADecEq : DecidableEq RegA]
  /-- Bob's share of the entangled state. -/
  RegB : Type
  [regBFintype : Fintype RegB]
  [regBDecEq : DecidableEq RegB]
  /-- The shared pure state (a unit vector). -/
  state : RegA × RegB → ℂ
  state_norm : star state ⬝ᵥ state = 1
  /-- Alice's message measurement. -/
  alice : Rand → X → FinitePOVM RegA (Fin (2 ^ mA))
  /-- Bob's message measurement. -/
  bob : Rand → Y → FinitePOVM RegB (Fin (2 ^ mB))
  /-- The probability that the referee outputs `true`. -/
  referee : Rand → Fin (2 ^ mA) → Fin (2 ^ mB) → ℝ
  referee_nonneg : ∀ r a b, 0 ≤ referee r a b
  referee_le_one : ∀ r a b, referee r a b ≤ 1

namespace MVLSMPProtocol

attribute [instance] randFintype regAFintype regADecEq regBFintype regBDecEq

variable {X Y : Type} {mA mB : ℕ} (P : MVLSMPProtocol X Y mA mB)

/-- The probability of the messages `(a, b)` for shared randomness `r` and inputs `(x, y)`. -/
noncomputable def msgProb (r : P.Rand) (x : X) (y : Y) (a : Fin (2 ^ mA)) (b : Fin (2 ^ mB)) :
    ℝ :=
  effectScore ((P.alice r x).effect a ⊗ₖ (P.bob r y).effect b) (pureState P.state)

/-- The probability that the referee outputs `true` on inputs `(x, y)`. -/
noncomputable def acceptProb (x : X) (y : Y) : ℝ :=
  ∑ r, P.randDist r * ∑ a, ∑ b, P.msgProb r x y a b * P.referee r a b

/-- The error probability on inputs `(x, y)` for the target `f`. -/
noncomputable def errorProb (f : X → Y → Bool) (x : X) (y : Y) : ℝ :=
  if f x y then 1 - P.acceptProb x y else P.acceptProb x y

/-- The error under the uniform input distribution. -/
noncomputable def uniformError [Fintype X] [Fintype Y] (f : X → Y → Bool) : ℝ :=
  (∑ x, ∑ y, P.errorProb f x y) / (Fintype.card X * Fintype.card Y)

theorem posSemidef_pureState_state : (pureState P.state).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem trace_pureState_state : trace (pureState P.state) = 1 := by
  rw [pureState, trace_vecMulVec, dotProduct_comm, P.state_norm]

theorem msgProb_nonneg (r : P.Rand) (x : X) (y : Y) (a : Fin (2 ^ mA)) (b : Fin (2 ^ mB)) :
    0 ≤ P.msgProb r x y a b :=
  effectScore_nonneg (((P.alice r x).positive a).kronecker ((P.bob r y).positive b))
    P.posSemidef_pureState_state

/-- The message probabilities sum to one. -/
theorem sum_msgProb (r : P.Rand) (x : X) (y : Y) : ∑ a, ∑ b, P.msgProb r x y a b = 1 := by
  have h : ∑ a, ∑ b, (P.alice r x).effect a ⊗ₖ (P.bob r y).effect b = 1 := by
    simp only [← kronecker_sum, ← sum_kronecker, (P.alice r x).normalized,
      (P.bob r y).normalized, one_kronecker_one]
  have h2 : ∑ a, ∑ b, P.msgProb r x y a b = effectScore
      (∑ a, ∑ b, (P.alice r x).effect a ⊗ₖ (P.bob r y).effect b) (pureState P.state) := by
    simp [msgProb, effectScore, Finset.sum_mul, trace_sum, Complex.re_sum]
  rw [h2, h]
  simp [effectScore, P.trace_pureState_state]

theorem acceptProb_nonneg (x : X) (y : Y) : 0 ≤ P.acceptProb x y :=
  Finset.sum_nonneg fun r _ => mul_nonneg (P.randDist_nonneg r) (Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => mul_nonneg (P.msgProb_nonneg r x y a b)
      (P.referee_nonneg r a b))

theorem acceptProb_le_one (x : X) (y : Y) : P.acceptProb x y ≤ 1 := by
  have h : ∀ r, ∑ a, ∑ b, P.msgProb r x y a b * P.referee r a b ≤ 1 := fun r => by
    calc ∑ a, ∑ b, P.msgProb r x y a b * P.referee r a b ≤
          ∑ a, ∑ b, P.msgProb r x y a b :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_of_le_one_right (P.msgProb_nonneg r x y a b) (P.referee_le_one r a b)
      _ = 1 := P.sum_msgProb r x y
  calc P.acceptProb x y ≤ ∑ r, P.randDist r * 1 :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h r) (P.randDist_nonneg r)
    _ = 1 := by simp [P.sum_randDist]

theorem errorProb_nonneg (f : X → Y → Bool) (x : X) (y : Y) : 0 ≤ P.errorProb f x y := by
  unfold errorProb
  split_ifs
  · linarith [P.acceptProb_le_one x y]
  · exact P.acceptProb_nonneg x y

theorem errorProb_le_one (f : X → Y → Bool) (x : X) (y : Y) : P.errorProb f x y ≤ 1 := by
  unfold errorProb
  split_ifs
  · linarith [P.acceptProb_nonneg x y]
  · exact P.acceptProb_le_one x y

theorem uniformError_nonneg [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    0 ≤ P.uniformError f :=
  div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => P.errorProb_nonneg f x y)
    (by positivity)

end MVLSMPProtocol

/-- **Existence of an `SMP*` protocol** for `f` with `mA`-bit and `mB`-bit messages and uniform
error at most `ε`. -/
def HasMVLSMPProtocol {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool) (mA mB : ℕ)
    (ε : ℝ) : Prop :=
  ∃ P : MVLSMPProtocol X Y mA mB, P.uniformError f ≤ ε

theorem HasMVLSMPProtocol.mono {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {mA mB : ℕ} {ε ε' : ℝ} (h : HasMVLSMPProtocol f mA mB ε) (hε : ε ≤ ε') :
    HasMVLSMPProtocol f mA mB ε' :=
  let ⟨P, hP⟩ := h
  ⟨P, hP.trans hε⟩

/-- **An `SMP*` lower bound**: every protocol with uniform error at most `ε` uses at least `k`
bits in total (`SMP*_{u,ε}(f) ≥ k`). -/
def MVLSMPLowerBound {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool) (k : ℕ) (ε : ℝ) :
    Prop :=
  ∀ mA mB : ℕ, HasMVLSMPProtocol f mA mB ε → k ≤ mA + mB

end NLQC.Core
