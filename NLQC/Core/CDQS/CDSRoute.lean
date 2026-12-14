module

public import NLQC.Core.CDQS.CDSToCDQS
public import NLQC.Core.CDQS.CDQSPad
public import NLQC.Core.CDQS.CDQSRoute
public import NLQC.Core.Unitaries.TwoQubitCore

@[expose] public section

/-!
# CDS ⇒ CDQS ⇒ `f`-routing, and the routing lower bounds for CDS
-/

namespace NLQC.Core

open Matrix NLQC

namespace CDS

variable {X Y S Q : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype Q] [DecidableEq Q]

/-- **CDS ⇒ CDQS** (Allerstorfer et al.): the quantum one-time pad of `Q` whose key, ranging over
a unitary error basis `E`, is the classical CDS secret. -/
noncomputable def toCDQS (C : CDS X Y S) (E : UnitaryErrorBasis Q S) : CDQS X Y Q :=
  CDQS.otp C.toCDQSC E

/-- `ε`-correct CDS gives `ε`-correct CDQS (half-norm diamond error). -/
theorem Correct.toCDQS {C : CDS X Y S} {f : X → Y → Bool} {ε : ℝ} (h : C.Correct f ε)
    (E : UnitaryErrorBasis Q S) : (C.toCDQS E).Correct f ε :=
  CDQS.otp_correct C.toCDQSC E h.toCDQSC

/-- `δ`-private CDS (full `ℓ₁` norm) gives `δ/2`-secure CDQS (half-norm diamond error). -/
theorem Private.toCDQS [Nonempty Q] {C : CDS X Y S} {f : X → Y → Bool} {δ : ℝ}
    (h : C.Private f δ) (E : UnitaryErrorBasis Q S) : (C.toCDQS E).Secure f (δ / 2) :=
  CDQS.otp_secure C.toCDQSC E h.toCDQSC

/-- The CDQS resource is the purified shared randomness. -/
theorem toCDQS_resource (C : CDS X Y S) (E : UnitaryErrorBasis Q S) :
    (C.toCDQS E).resource = C.sharedState := rfl

theorem schmidtRank_toCDQS_le (C : CDS X Y S) (E : UnitaryErrorBasis Q S) :
    schmidtRank (C.toCDQS E).resource ≤ Fintype.card C.R :=
  C.schmidtRank_sharedState_le

/-- Relabelling both halves of a resource does not change its Schmidt rank. -/
theorem schmidtRank_congr {RA RB RA' RB' : Type} [Fintype RA] [Fintype RB] [Fintype RA']
    [Fintype RB'] {η : RA × RB → ℂ} {η' : RA' × RB' → ℂ} (eA : RA' ≃ RA) (eB : RB' ≃ RB)
    (h : ∀ r, η' r = η (eA r.1, eB r.2)) : schmidtRank η' = schmidtRank η := by
  have : resourceMatrix η' = (resourceMatrix η).submatrix eA eB := by
    ext a b; exact h (a, b)
  rw [schmidtRank, schmidtRank, this, Matrix.rank_submatrix]

/-- **CDS ⇒ CDQS ⇒ `f`-routing**: an `ε`-correct, `δ`-private CDS protocol whose secret indexes
a unitary error basis of `Q` gives `f`-routing of `Q` with diamond error `d √δ` on the
`0`-inputs and `ε` on the `1`-inputs (`d = |Q|`, half-norm), with a resource of Schmidt rank
`≤ |R|`. -/
theorem exists_route [Fintype X] [Fintype Y] [Nonempty Q] {C : CDS X Y S}
    {f : X → Y → Bool} {ε δ : ℝ} (E : UnitaryErrorBasis Q S) (hc : C.Correct f ε)
    (hp : C.Private f δ) :
    ∃ P : ControlledNLQC X Y Q Unit Q Q, schmidtRank P.resource ≤ Fintype.card C.R ∧
      ControlledNLQC.IsRouteErr P f (Fintype.card Q * √δ) ε := by
  obtain ⟨P, eA, eB, hr, hP⟩ := CDQS.exists_isRouteErr (hc.toCDQS E) (hp.toCDQS E)
  refine ⟨P, ?_, ?_⟩
  · rw [schmidtRank_congr eA eB hr]
    exact schmidtRank_toCDQS_le C E
  · have e : 2 * (δ / 2) = δ := by ring
    rwa [e] at hP

/-! ### One-bit secrets -/

/-- **One-bit CDS ⇒ qubit routing**: two parallel copies of an `ε`-correct, `δ`-private one-bit
CDS protocol pad a qubit with the Pauli basis; the routing errors are `2 √(2δ)` on the
`0`-inputs and `2ε` on the `1`-inputs, the Schmidt rank `≤ |R|²`. -/
theorem exists_route_bit [Fintype X] [Fintype Y] {C : CDS X Y (Fin 2)} {f : X → Y → Bool}
    {ε δ : ℝ} (hc : C.Correct f ε) (hp : C.Private f δ) :
    ∃ P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2),
      schmidtRank P.resource ≤ Fintype.card C.R ^ 2 ∧
      ControlledNLQC.IsRouteErr P f (2 * √(2 * δ)) (2 * ε) := by
  have hc2 : (C.par C).Correct f (ε + ε) := hc.par hc
  have hp2 : (C.par C).Private f (δ + δ) := hp.par hp
  obtain ⟨P, hr, hP⟩ := exists_route pauliBasis hc2 hp2
  refine ⟨P, ?_, ?_⟩
  · refine hr.trans (le_of_eq ?_)
    change Fintype.card (C.R × C.R) = _
    rw [Fintype.card_prod, sq]
  · have e1 : (Fintype.card (Fin 2) : ℝ) * √(δ + δ) = 2 * √(2 * δ) := by
      rw [Fintype.card_fin]; push_cast; ring_nf
    have e2 : ε + ε = 2 * ε := by ring
    rwa [e1, e2] at hP

/-! ### Rank lower bounds for one-bit CDS -/

/-- **Perfectly private, `ε`-correct CDS** (`ε < 1/4`): `signrank(S_f) ≤ |R|⁸ + 1`. -/
theorem signRank_le_of_private_zero [Fintype X] [Fintype Y] {C : CDS X Y (Fin 2)}
    {f : X → Y → Bool} {ε : ℝ} (hc : C.Correct f ε) (hp : C.Private f 0) (hε : ε < 1 / 4) :
    NLQC.Math.signRank f ≤ Fintype.card C.R ^ 8 + 1 := by
  obtain ⟨P, hr, hP⟩ := exists_route_bit hc hp
  simp only [mul_zero, Real.sqrt_zero] at hP
  refine (ControlledNLQC.signRank_le_of_isRouteErr hP ?_).trans ?_
  · rw [Fintype.card_fin]
    have e : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [e]; linarith
  · have h1 := Nat.pow_le_pow_left hr 4
    have h8 : (Fintype.card C.R ^ 2) ^ 4 = Fintype.card C.R ^ 8 := by rw [← pow_mul]
    omega

/-- **Perfectly correct, `δ`-private CDS** (`δ < 1/32`): `signrank(S_f) ≤ |R|⁸ + 1`. -/
theorem signRank_le_of_correct_zero [Fintype X] [Fintype Y] {C : CDS X Y (Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hc : C.Correct f 0) (hp : C.Private f δ) (hδ : δ < 1 / 32) :
    NLQC.Math.signRank f ≤ Fintype.card C.R ^ 8 + 1 := by
  obtain ⟨P, hr, hP⟩ := exists_route_bit hc hp
  simp only [mul_zero] at hP
  refine (ControlledNLQC.signRank_le_of_isRouteErr' hP ?_).trans ?_
  · have : √(2 * δ) < 1 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; nlinarith
    rw [Fintype.card_fin]
    have e : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [e]; linarith
  · have h1 := Nat.pow_le_pow_left hr 4
    have h8 : (Fintype.card C.R ^ 2) ^ 4 = Fintype.card C.R ^ 8 := by rw [← pow_mul]
    omega

/-- **Perfectly private, `ε`-correct CDS** (`ε < 1/4`): `nrank(f) ≤ |R|⁸` (Asadi–Culf–May,
Section 4, through `eq:rankbound` and `eq:gfandnrank`). -/
theorem nondetRank_le_of_private_zero [Fintype X] [Fintype Y] {C : CDS X Y (Fin 2)}
    {f : X → Y → Bool} {ε : ℝ} (hc : C.Correct f ε) (hp : C.Private f 0) (hε : ε < 1 / 4) :
    NLQC.Math.nondetRank f ≤ Fintype.card C.R ^ 8 := by
  obtain ⟨P, hr, hP⟩ := exists_route_bit hc hp
  simp only [mul_zero, Real.sqrt_zero] at hP
  refine (ControlledNLQC.nondetRank_le_of_isRouteFidelity hP.isRouteFidelity ?_).trans ?_
  · rw [Fintype.card_fin]
    have e : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [e]; linarith
  · have h1 := Nat.pow_le_pow_left hr 4
    have h8 : (Fintype.card C.R ^ 2) ^ 4 = Fintype.card C.R ^ 8 := by rw [← pow_mul]
    omega

/-- **Perfectly correct, `δ`-private CDS** (`δ < 1/32`): `nrank(¬f) ≤ |R|⁸` (Asadi–Culf–May,
Section 4, through `eq:rankboundnegation`). -/
theorem nondetRank_not_le_of_correct_zero [Fintype X] [Fintype Y] {C : CDS X Y (Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hc : C.Correct f 0) (hp : C.Private f δ) (hδ : δ < 1 / 32) :
    NLQC.Math.nondetRank (fun x y => !f x y) ≤ Fintype.card C.R ^ 8 := by
  obtain ⟨P, hr, hP⟩ := exists_route_bit hc hp
  simp only [mul_zero] at hP
  refine (ControlledNLQC.nondetRank_le_of_isRouteFidelity (P := P.swapRoles)
    hP.isRouteFidelity.swapRoles ?_).trans ?_
  · have : √(2 * δ) < 1 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; nlinarith
    rw [Fintype.card_fin]
    have e : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [e]; linarith
  · have h1 := Nat.pow_le_pow_left hr 4
    have h8 : (Fintype.card C.R ^ 2) ^ 4 = Fintype.card C.R ^ 8 := by rw [← pow_mul]
    exact h1.trans (le_of_eq h8)

/-- `n ≤ q⁸ + 1` gives `⅛ log₂ max(1, n - 1) ≤ log₂ q`. -/
theorem logb_max_le_of_le_pow_eight {n q : ℕ} (hq : 1 ≤ q) (h : n ≤ q ^ 8 + 1) :
    Real.logb 2 (max 1 ((n : ℝ) - 1)) / 8 ≤ Real.logb 2 q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h' : (n : ℝ) ≤ (q : ℝ) ^ 8 + 1 := by exact_mod_cast h
  have hmax : max 1 ((n : ℝ) - 1) ≤ (q : ℝ) ^ 8 := max_le (one_le_pow₀ hq') (by linarith)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  rw [Real.logb_pow] at hlog
  push_cast at hlog
  linarith

/-- `n ≤ q⁸` gives `⅛ log₂ n ≤ log₂ q` (for `q ≥ 1`; `log₂ 0 = 0`). -/
theorem logb_le_of_le_pow_eight {n q : ℕ} (hq : 1 ≤ q) (h : n ≤ q ^ 8) :
    Real.logb 2 n / 8 ≤ Real.logb 2 q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [Nat.cast_zero, Real.logb_zero, zero_div]
    exact Real.logb_nonneg (by norm_num) hq'
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h' : (n : ℝ) ≤ (q : ℝ) ^ 8 := by exact_mod_cast h
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) h'
  rw [Real.logb_pow] at hlog
  push_cast at hlog
  linarith

/-- Perfect one-bit CDS with at most `k` bits of shared randomness gives perfect
qubit routing with Schmidt rank at most `2^(2k)`. Private coins are unrestricted. -/
theorem perfect_route_of_cds [Fintype X] [Fintype Y] {C : CDS X Y (Fin 2)}
    {f : X → Y → Bool} {k : ℕ} (hc : C.Correct f 0) (hp : C.Private f 0)
    (hk : Fintype.card C.R ≤ 2 ^ k) :
    ∃ P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2),
      schmidtRank P.resource ≤ 2 ^ (2 * k) ∧ IsRoute P f 0 := by
  obtain ⟨P, hr, hP⟩ := exists_route_bit hc hp
  refine ⟨P, hr.trans ?_, ControlledNLQC.isRouteErr_self_iff.mp ?_⟩
  · rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hk 2
  · simpa using hP

end CDS

end NLQC.Core
