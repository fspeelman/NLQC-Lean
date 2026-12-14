module

public import NLQC.Core.Games.QuantumCloningGame

@[expose] public section

/-!
# Routing without pre-shared entanglement: the cloning bound in the LOSQC model
-/

namespace NLQC.Core.CloningGame

open Matrix NLQC NLQC.Math NLQC.Core.DecoderScore
open scoped ComplexOrder MatrixOrder Kronecker

variable {X Y Q : Type} [Fintype Q] [DecidableEq Q]

/-- **No pre-shared entanglement**: the resource is a product of unit vectors `a ⊗ b`. -/
def NoPE (P : ControlledNLQC X Y Q Unit Q Q) : Prop :=
  ∃ (a : P.RA → ℂ) (b : P.RB → ℂ), IsUnitVector a ∧ IsUnitVector b ∧
    ∀ r, P.resource r = a r.1 * b r.2

section Factor

variable (P : ControlledNLQC X Y Q Unit Q Q)

/-- Appending a fixed local ancilla `a`: `|q⟩ ↦ |q⟩ ⊗ |a⟩`. -/
def ancillaIso {ι ρ : Type} [DecidableEq ι] (a : ρ → ℂ) : Matrix (ι × ρ) ι ℂ :=
  of fun p q => if p.1 = q then a p.2 else 0

theorem isIsometry_ancillaIso {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ]
    {a : ρ → ℂ} (ha : IsUnitVector a) : IsIsometry (ancillaIso (ι := ι) a) := by
  have h1 : ∑ r, star (a r) * a r = 1 := by
    have h := sum_mul_star_eq_normSq a
    rw [ha, Complex.ofReal_one] at h
    rw [← h]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  ext q q'
  simp only [ancillaIso, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
    apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero, Matrix.one_apply]
  by_cases h : q = q'
  · subst h
    rw [Finset.sum_eq_single q (fun i _ hi => by simp [hi]) (by simp)]
    simp only [↓reduceIte]
    exact h1
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
    split_ifs with h2 h3 <;> simp_all

/-- **Alice's first-stage isometry** `W_x = E_A^x (· ⊗ a) : Q → K_A × M_A`. -/
def aliceIso (a : P.RA → ℂ) (x : X) : Matrix (P.KA × P.MA) Q ℂ :=
  P.encA x * ancillaIso a

/-- **Bob's prepared state** `E_B^y |b⟩` on `K_B × M_B`, as a column. -/
def bobCol (b : P.RB → ℂ) (y : Y) : Matrix (P.KB × P.MB) Unit ℂ :=
  P.encB y * ancillaIso b

theorem isIsometry_aliceIso {a : P.RA → ℂ} (ha : IsUnitVector a) (x : X) :
    IsIsometry (aliceIso P a x) :=
  (P.encA_isometry x).mul (isIsometry_ancillaIso ha)

theorem isIsometry_bobCol {b : P.RB → ℂ} (hb : IsUnitVector b) (y : Y) :
    IsIsometry (bobCol P b y) :=
  (P.encB_isometry y).mul (isIsometry_ancillaIso hb)

/-- Under `NoPE`, the state after the first round is `W_x |q⟩ ⊗ E_B^y |b⟩`. -/
theorem firstRound_noPE {a : P.RA → ℂ} {b : P.RB → ℂ} (hab : ∀ r, P.resource r = a r.1 * b r.2)
    (x : X) (y : Y) (kA : P.KA) (mA : P.MA) (kB : P.KB) (mB : P.MB) (q : Q) :
    P.firstRound x y ((kA, mA), (kB, mB)) q =
      aliceIso P a x (kA, mA) q * bobCol P b y (kB, mB) () := by
  simp only [ControlledNLQC.firstRound, aliceIso, bobCol, ancillaIso, Matrix.submatrix_apply,
    Matrix.mul_apply, kroneckerMap_apply, insertResource_apply, hab, of_apply, id_eq,
    Equiv.prodUnique_symm_apply, Fintype.sum_prod_type, Finset.sum_mul_sum, ↓reduceIte]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> ring

/-- Alice's side after the exchange: append Bob's prepared state, keep its message `M_B` and
discard `K_B`. -/
def appendBob (b : P.RB → ℂ) (y : Y) : Matrix ((P.KA × P.MB) × P.KB) P.KA ℂ :=
  of fun p k => if p.1.1 = k then bobCol P b y (p.2, p.1.2) () else 0

/-- Bob's side after the exchange: prepend his kept register `K_B`, discard `M_B`. -/
def prependBob (b : P.RB → ℂ) (y : Y) : Matrix ((P.KB × P.MA) × P.MB) P.MA ℂ :=
  of fun p m => if p.1.2 = m then bobCol P b y (p.1.1, p.2) () else 0

/-- **Alice's systems after the exchange, without pre-shared entanglement**: her first-stage
channel `Tr_{M_A} ∘ Ad_{W_x}` followed by appending Bob's message. -/
theorem aliceMid_noPE {a : P.RA → ℂ} {b : P.RB → ℂ} (hab : ∀ r, P.resource r = a r.1 * b r.2)
    (x : X) (y : Y) :
    channelOf (P.aliceMid x y) = channelOf (appendBob P b y) ∘ₗ channelOf (aliceIso P a x) := by
  ext Z ⟨kA, mB⟩ ⟨kA', mB'⟩
  simp only [LinearMap.comp_apply, channelOf_apply, ptraceB_apply, Matrix.mul_apply,
    conjTranspose_apply, ControlledNLQC.aliceMid, Matrix.submatrix_apply, exchangeEquiv_apply,
    firstRound_noPE P hab, appendBob, of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    mul_ite, mul_zero, apply_ite star, star_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, star_mul', id_eq]
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Bob's systems after the exchange, without pre-shared entanglement**: the marginal
`Tr_{K_A} ∘ Ad_{W_x}` of Alice's first stage, with Bob's kept register prepended. -/
theorem bobMid_noPE {a : P.RA → ℂ} {b : P.RB → ℂ} (hab : ∀ r, P.resource r = a r.1 * b r.2)
    (x : X) (y : Y) :
    channelOf (P.bobMid x y) =
      channelOf (prependBob P b y) ∘ₗ (ptraceA P.KA P.MA ∘ₗ adConj (aliceIso P a x)) := by
  ext Z ⟨kB, mA⟩ ⟨kB', mA'⟩
  simp only [LinearMap.comp_apply, channelOf_apply, ptraceB_apply, ptraceA_apply,
    adConj_apply, Matrix.mul_apply, conjTranspose_apply, ControlledNLQC.bobMid_apply,
    firstRound_noPE P hab, prependBob, of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    mul_ite, mul_zero, apply_ite star, star_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, star_mul']
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sum_star_mul_bobCol {b : P.RB → ℂ} (hb : IsUnitVector b) (y : Y) :
    ∑ kB, ∑ mB, star (bobCol P b y (kB, mB) ()) * bobCol P b y (kB, mB) () = 1 := by
  have h := congrFun (congrFun (isIsometry_bobCol P hb y) ()) ()
  simpa [Matrix.mul_apply, Fintype.sum_prod_type] using h

theorem isIsometry_appendBob {b : P.RB → ℂ} (hb : IsUnitVector b) (y : Y) :
    IsIsometry (appendBob P b y) := by
  have h1 := sum_star_mul_bobCol P hb y
  ext k k'
  simp only [appendBob, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
    apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero, Matrix.one_apply]
  by_cases h : k = k'
  · subst h
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
    simp only [↓reduceIte]
    rw [Finset.sum_comm]
    exact h1
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero
      fun _ _ => ?_
    split_ifs with h2 h3 <;> simp_all

theorem isIsometry_prependBob {b : P.RB → ℂ} (hb : IsUnitVector b) (y : Y) :
    IsIsometry (prependBob P b y) := by
  have h1 := sum_star_mul_bobCol P hb y
  ext m m'
  simp only [prependBob, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
    apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero, Matrix.one_apply]
  by_cases h : m = m'
  · subst h
    simp only [↓reduceIte]
    rw [← h1]
    refine Finset.sum_congr rfl fun kB _ => ?_
    rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi]) (by simp)]
    simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero
      fun _ _ => ?_
    split_ifs with h2 h3 <;> simp_all

end Factor

/-! ### The bound -/

/-- **Routing without pre-shared entanglement** (`thm:routing_3/4`, upper bound, Bell-test
version): in every No-PE protocol, for Alice's classical input `x` and any two inputs `y, y'`
of Bob, Alice's entanglement fidelity on `(x, y)` and Bob's on `(x, y')` sum to at most
`1 + 1/d`. All registers, local ancillas, messages and decoders are arbitrary. -/
theorem NoPE.scoreU_routeOutput_add_le [Nonempty Q] {P : ControlledNLQC X Y Q Unit Q Q}
    (hP : NoPE P) (x : X) (y y' : Y) :
    scoreU 1 (P.routeOutput false x y) + scoreU 1 (P.routeOutput true x y') ≤
      1 + (Fintype.card Q : ℝ)⁻¹ := by
  obtain ⟨a, b, ha, hb, hab⟩ := hP
  have hA : P.routeOutput false x y =
      (channelOf (P.decA x y) ∘ₗ channelOf (appendBob P b y)) ∘ₗ
        ptraceB P.KA P.MA ∘ₗ adConj (aliceIso P a x) := by
    rw [ControlledNLQC.routeOutput_false, aliceMid_noPE P hab, channelOf_eq_comp (aliceIso P a x)]
    simp only [LinearMap.comp_assoc]
  have hB : P.routeOutput true x y' =
      (channelOf (P.decB x y') ∘ₗ channelOf (prependBob P b y')) ∘ₗ
        ptraceA P.KA P.MA ∘ₗ adConj (aliceIso P a x) := by
    rw [ControlledNLQC.routeOutput_true, bobMid_noPE P hab]
    simp only [LinearMap.comp_assoc]
  rw [hA, hB]
  exact scoreU_add_scoreU_le (isChannel_adConj (isIsometry_aliceIso P ha x))
    ((isChannel_channelOf (P.decA_isometry x y)).comp
      (isChannel_channelOf (isIsometry_appendBob P hb y)))
    ((isChannel_channelOf (P.decB_isometry x y')).comp
      (isChannel_channelOf (isIsometry_prependBob P hb y')))

/-- **The routing value** of a protocol with no classical input for Alice and a uniform bit
`y` for Bob: Alice must return the input when `y = false`, Bob when `y = true`. Each round is
scored by the entanglement fidelity with the referee's purification. -/
noncomputable def routingValue (P : ControlledNLQC Unit Bool Q Unit Q Q) : ℝ :=
  (scoreU 1 (P.routeOutput false () false) + scoreU 1 (P.routeOutput true () true)) / 2

/-- **`thm:routing_3/4`, soundness**: every No-PE routing attack has value at most
`(1 + 1/d)/2` (`3/4` for a qubit). -/
theorem NoPE.routingValue_le [Nonempty Q] {P : ControlledNLQC Unit Bool Q Unit Q Q}
    (hP : NoPE P) : routingValue P ≤ (1 + (Fintype.card Q : ℝ)⁻¹) / 2 := by
  have := hP.scoreU_routeOutput_add_le () false true
  rw [routingValue]
  linarith

/-! ### The matching attack -/

section Attack

variable (Q) in
/-- Regroup `((a, s), b) ↦ ((a, b), s)`: Alice keeps clone `a` and the cloner's environment
`s`, and sends clone `b`. -/
def clonerRegroup : (Q × Q) × Q ≃ (Q × Q) × Q where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (Q) in
/-- **The cloning attack without pre-shared entanglement** (`thm:routing_3/4`, optimality):
Alice applies the symmetric cloner to the intercepted input, keeps one clone and the cloner's
environment, and sends the other clone to Bob; Bob prepares nothing. After the exchange the
designated party returns its clone (Alice discards the environment). -/
noncomputable def clonerProtocol : ControlledNLQC Unit Bool Q Unit Q Q where
  RA := Unit
  RB := Unit
  KA := Q × Q
  KB := Unit
  MA := Q
  MB := Unit
  EA := Q
  EB := Unit
  resource _ := 1
  resource_unit := by simp [IsUnitVector]
  encA _ := (cloner Q).submatrix (clonerRegroup Q) (Equiv.prodPUnit Q)
  encB _ := 1
  decA _ _ := (1 : Matrix (Q × Q) (Q × Q) ℂ).submatrix (Equiv.refl _) (Equiv.prodPUnit (Q × Q))
  decB _ _ := (1 : Matrix Q Q ℂ).submatrix (Equiv.prodPUnit Q) (Equiv.punitProd Q)
  encA_isometry _ := isIsometry_cloner.submatrix_equiv _ _
  encB_isometry _ := isIsometry_one
  decA_isometry _ _ := isIsometry_one.submatrix_equiv _ _
  decB_isometry _ _ := isIsometry_one.submatrix_equiv _ _

theorem clonerProtocol_noPE : NoPE (clonerProtocol Q) :=
  ⟨fun _ => 1, fun _ => 1, show ∑ _ : Unit, Complex.normSq 1 = 1 by simp,
    show ∑ _ : Unit, Complex.normSq 1 = 1 by simp, fun _ => by simp [clonerProtocol]⟩

theorem clonerProtocol_routeOutput_false (y : Bool) :
    (clonerProtocol Q).routeOutput false () y = ptraceB Q Q ∘ₗ channelOf (cloner Q) := by
  rw [ControlledNLQC.routeOutput_false]
  show channelOf ((1 : Matrix (Q × Q) (Q × Q) ℂ).submatrix (Equiv.refl _)
      (Equiv.prodPUnit (Q × Q))) ∘ₗ channelOf
      (((((cloner Q).submatrix (clonerRegroup Q) (Equiv.prodPUnit Q) ⊗ₖ
        (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ)) *
          insertResource Q Unit (fun _ : Unit × Unit => (1 : ℂ))).submatrix id
            (Equiv.prodUnique Q Unit).symm).submatrix (exchangeEquiv (Q × Q) Q Unit Unit) id) = _
  ext Z i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, clonerRegroup,
    Matrix.one_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']
  exact Finset.sum_comm

theorem clonerProtocol_routeOutput_true (y : Bool) :
    (clonerProtocol Q).routeOutput true () y = ptraceA Q Q ∘ₗ channelOf (cloner Q) := by
  rw [ControlledNLQC.routeOutput_true]
  show channelOf ((1 : Matrix Q Q ℂ).submatrix (Equiv.prodPUnit Q) (Equiv.punitProd Q)) ∘ₗ
    channelOf ((((((cloner Q).submatrix (clonerRegroup Q) (Equiv.prodPUnit Q) ⊗ₖ
        (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ)) *
          insertResource Q Unit (fun _ : Unit × Unit => (1 : ℂ))).submatrix id
            (Equiv.prodUnique Q Unit).symm).submatrix (exchangeEquiv (Q × Q) Q Unit Unit)
              id).submatrix (Equiv.prodComm _ _) id) = _
  ext Z i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, clonerRegroup,
    Matrix.one_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **Both outputs of the cloning attack have entanglement fidelity `(1 + 1/d)/2`.** -/
theorem clonerProtocol_scoreU [Nonempty Q] (b y : Bool) :
    scoreU 1 ((clonerProtocol Q).routeOutput b () y) = (1 + (Fintype.card Q : ℝ)⁻¹) / 2 := by
  cases b
  · rw [clonerProtocol_routeOutput_false, scoreU_cloner_left]
  · rw [clonerProtocol_routeOutput_true, scoreU_cloner_right]

theorem clonerProtocol_routingValue [Nonempty Q] :
    routingValue (clonerProtocol Q) = (1 + (Fintype.card Q : ℝ)⁻¹) / 2 := by
  rw [routingValue, clonerProtocol_scoreU, clonerProtocol_scoreU]
  ring

/-- **`thm:routing_3/4`, Bell-test version**: the optimal value of routing without pre-shared
entanglement is exactly `(1 + 1/d)/2` (`3/4` for a qubit), attained by the cloning attack. -/
theorem isGreatest_routingValue_noPE [Nonempty Q] :
    IsGreatest {v | ∃ P : ControlledNLQC Unit Bool Q Unit Q Q, NoPE P ∧ routingValue P = v}
      ((1 + (Fintype.card Q : ℝ)⁻¹) / 2) :=
  ⟨⟨clonerProtocol Q, clonerProtocol_noPE, clonerProtocol_routingValue⟩, by
    rintro _ ⟨P, hP, rfl⟩
    exact hP.routingValue_le⟩

end Attack

end NLQC.Core.CloningGame
