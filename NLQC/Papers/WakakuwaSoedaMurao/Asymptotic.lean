module

public import NLQC.Papers.WakakuwaSoedaMurao.ChoiCost
public import NLQC.Core.Channels.ChoiParallelPi
public import NLQC.Core.Protocols.LabStage
public import NLQC.Core.Protocols.FiniteGroupDiagonal
public import NLQC.Core.Protocols.LOSCCDefs
public import NLQC.Core.Protocols.MixedTail
public import Mathlib.Data.EReal.Basic

@[expose] public section

/-!
# Wakakuwa–Soeda–Murao: asymptotic entanglement cost of one-round LOSCC
-/

namespace NLQC.Papers.WakakuwaSoedaMurao

open Matrix NLQC NLQC.Core

section Power

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

instance instNonemptyLabIterTypeWSM (B X : Type) [Nonempty B] [Nonempty X] :
    (r : ℕ) → Nonempty (labIterType B X r)
  | 0 => inferInstanceAs (Nonempty B)
  | r + 1 => @instNonemptyProd _ _ (instNonemptyLabIterTypeWSM B X r) inferInstance

/-- `A^n` (nested to the left, starting from `Unit`). -/
abbrev WSMPowType (A : Type) (n : ℕ) : Type := labIterType Unit A n

/-- **The parallel power `U^{⊗n}`**: Alice holds `A^n`, Bob `B^n`, and `U` acts on each pair
of copies. -/
def wsmPow (U : Matrix (A × B) (A × B) ℂ) :
    (n : ℕ) → Matrix (WSMPowType A n × WSMPowType B n) (WSMPowType A n × WSMPowType B n) ℂ
  | 0 => 1
  | n + 1 => tensorGate (wsmPow U n) U

theorem wsmPow_mem_unitaryGroup {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) (n : ℕ) :
    wsmPow U n ∈ unitaryGroup (WSMPowType A n × WSMPowType B n) ℂ := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact tensorGate_mem_unitaryGroup ih hU

/-- **Additivity**: `K(U^{⊗n}) = n K(U)`. -/
theorem choiEntropy_wsmPow [Nonempty A] [Nonempty B] {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) (n : ℕ) : choiEntropy (wsmPow U n) = n * choiEntropy U := by
  induction n with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_mul]
    exact choiEntropy_one
  | succ n ih =>
    change choiEntropy (tensorGate (wsmPow U n) U) = _
    rw [choiEntropy_tensorGate (wsmPow_mem_unitaryGroup hU n) hU, ih]
    push_cast
    ring

theorem card_wsmPowType (A : Type) [Fintype A] (n : ℕ) :
    Fintype.card (WSMPowType A n) = Fintype.card A ^ n := by
  rw [card_labIterType, Fintype.card_unit, one_mul]

/-- The trivial unitary error basis of `Unit`. -/
def wsmUnitBasis : UnitaryErrorBasis Unit Unit where
  W _ := 1
  mem _ := one_mem _
  trace_orth _ _ := by simp
  complete _ _ _ _ := by simp

/-- The product error basis on `A^n`. -/
def wsmPowBasis {S : Type} [Fintype S] [DecidableEq S] (E : UnitaryErrorBasis A S) :
    (n : ℕ) → UnitaryErrorBasis (WSMPowType A n) (WSMPowType S n)
  | 0 => wsmUnitBasis
  | n + 1 => (wsmPowBasis E n).prod E

/-- Generalized Clifford gates are closed under parallel powers. -/
theorem isCliffordForm_wsmPow {SA SB : Type} [Fintype SA] [DecidableEq SA] [Fintype SB]
    [DecidableEq SB] {EA : UnitaryErrorBasis A SA} {EB : UnitaryErrorBasis B SB}
    {U : Matrix (A × B) (A × B) ℂ} (h : IsCliffordForm EA EB U) (n : ℕ) :
    IsCliffordForm (wsmPowBasis EA n) (wsmPowBasis EB n) (wsmPow U n) := by
  induction n with
  | zero =>
    intro s t
    refine ⟨1, 1, 1, one_mem _, one_mem _, ?_⟩
    have hA : Subsingleton (WSMPowType A 0) := inferInstanceAs (Subsingleton Unit)
    have hB : Subsingleton (WSMPowType B 0) := inferInstanceAs (Subsingleton Unit)
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [wsmPow, wsmPowBasis, wsmUnitBasis, Matrix.one_mul, Matrix.mul_one, one_smul,
      Subsingleton.elim a c, Subsingleton.elim b d, kronecker_apply]
    rfl
  | succ n ih => exact isCliffordForm_tensorGate ih h

end Power

section Rates

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- **Achievable rates** ([WSM], tex lines 129–135, for one-round LOSCC protocols with pure
resources costed by their entanglement entropy): for every `δ, ε > 0`, for all large `n`,
`U^{⊗n}` has an LOSCC protocol with (normalized) diamond error at most `ε` and resource
entropy at most `n (E + δ)`. -/
def IsAchievableRateLOSCC (U : Matrix (A × B) (A × B) ℂ) (E : ℝ) : Prop :=
  ∀ δ > 0, ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ R : ℕ,
    HasApproxLOSCCS (wsmPow U n) R ε (n * (E + δ))

/-- **The asymptotic LOSCC entanglement cost** `E_LOSCC(U)`: the infimum of the achievable
rates ([WSM]'s `E_r(U)` for one simultaneous round), in the extended reals. It is `⊤` when no
rate is achievable (`asymptoticCostLOSCC_eq_top_iff`); finiteness for every `U` is open. -/
noncomputable def asymptoticCostLOSCC (U : Matrix (A × B) (A × B) ℂ) : EReal :=
  ⨅ (E : ℝ) (_ : IsAchievableRateLOSCC U E), (E : EReal)

theorem IsAchievableRateLOSCC.mono {U : Matrix (A × B) (A × B) ℂ} {E E' : ℝ}
    (h : IsAchievableRateLOSCC U E) (hE : E ≤ E') : IsAchievableRateLOSCC U E' := by
  intro δ hδ ε hε
  obtain ⟨n₀, hn₀⟩ := h δ hδ ε hε
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨R, hR⟩ := hn₀ n hn
  exact ⟨R, hR.mono le_rfl le_rfl (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))⟩

/-- **Achievability for generalized Clifford gates** ([WSM], tex lines 271–289): the rate
`K(U) = S(Choi(U))` is achievable; in fact `U^{⊗n}` is implemented exactly at every `n`
with resource entropy `n K(U)` (its Choi state). -/
theorem isAchievableRateLOSCC_choiEntropy [Nonempty A] [Nonempty B] {SA SB : Type}
    [Fintype SA] [DecidableEq SA] [Fintype SB] [DecidableEq SB] (EA : UnitaryErrorBasis A SA)
    (EB : UnitaryErrorBasis B SB) {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) (h : IsCliffordForm EA EB U) :
    IsAchievableRateLOSCC U (choiEntropy U) := by
  intro δ hδ ε hε
  refine ⟨0, fun n _ => ⟨_, (hasApproxLOSCCS_choi (wsmPowBasis EA n) (wsmPowBasis EB n)
    (wsmPow_mem_unitaryGroup hU n) (isCliffordForm_wsmPow h n)).mono le_rfl hε.le ?_⟩⟩
  rw [choiEntropy_wsmPow hU]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)

/-- **[WSM]'s converse, asymptotic form** (one-round LOSCC, pure resources): every
achievable rate of every unitary is at least `K(U) = S(Choi(U))`. Proved in
`NLQC.Papers.WakakuwaSoedaMurao.ChoiAsymptotic` (`NLQC.Entropy.asymptoticChoiLowerBound`). -/
def AsymptoticChoiLowerBound : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
    [Nonempty B] (U : Matrix (A × B) (A × B) ℂ), U ∈ unitaryGroup (A × B) ℂ →
    ∀ E : ℝ, IsAchievableRateLOSCC U E → choiEntropy U ≤ E

theorem asymptoticCostLOSCC_le {U : Matrix (A × B) (A × B) ℂ} {E : ℝ}
    (h : IsAchievableRateLOSCC U E) : asymptoticCostLOSCC U ≤ E :=
  iInf₂_le E h

/-- **The achievable rates are exactly `[E_LOSCC(U), ∞)`**: a rate is achievable iff it is at
least the extended-real cost. In particular the infimum is attained when it is finite. -/
theorem isAchievableRateLOSCC_iff_asymptoticCostLOSCC_le {U : Matrix (A × B) (A × B) ℂ}
    {E : ℝ} : IsAchievableRateLOSCC U E ↔ asymptoticCostLOSCC U ≤ E := by
  refine ⟨asymptoticCostLOSCC_le, fun h δ hδ ε hε => ?_⟩
  have hlt : asymptoticCostLOSCC U < ((E + δ / 2 : ℝ) : EReal) :=
    h.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  obtain ⟨E', hlt'⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hE', hE'lt⟩ := iInf_lt_iff.mp hlt'
  have hE'' : E' < E + δ / 2 := EReal.coe_lt_coe_iff.mp hE'lt
  obtain ⟨n₀, hn₀⟩ := hE' (δ / 2) (by linarith) ε hε
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨R, hR⟩ := hn₀ n hn
  exact ⟨R, hR.mono le_rfl le_rfl (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))⟩

/-- Every achievable rate is nonnegative (resource entropies are). -/
theorem IsAchievableRateLOSCC.nonneg {U : Matrix (A × B) (A × B) ℂ} {E : ℝ}
    (h : IsAchievableRateLOSCC U E) : 0 ≤ E := by
  by_contra hneg
  push Not at hneg
  obtain ⟨n₀, hn₀⟩ := h (-E / 2) (by linarith) 1 one_pos
  obtain ⟨R, ρA, ρB, σA, σB, _, _, _, _, _, _, P, _, _, hS⟩ := hn₀ (n₀ + 1) (Nat.le_succ n₀)
  have h0 := resourceEntropy_nonneg P.resource_unit
  have hpos : (0 : ℝ) < (n₀ + 1 : ℕ) := by positivity
  nlinarith

/-- The extended-real cost is nonnegative. -/
theorem asymptoticCostLOSCC_nonneg (U : Matrix (A × B) (A × B) ℂ) :
    0 ≤ asymptoticCostLOSCC U :=
  le_iInf₂ fun _ hE => EReal.coe_nonneg.mpr hE.nonneg

/-- The cost is `⊤` iff no rate is achievable. -/
theorem asymptoticCostLOSCC_eq_top_iff {U : Matrix (A × B) (A × B) ℂ} :
    asymptoticCostLOSCC U = ⊤ ↔ ∀ E, ¬ IsAchievableRateLOSCC U E := by
  refine ⟨fun h E hE => ?_, fun h => ?_⟩
  · have := asymptoticCostLOSCC_le hE
    rw [h] at this
    exact EReal.coe_ne_top E (top_le_iff.mp this)
  · exact iInf₂_eq_top.mpr fun E hE => absurd hE (h E)

/-- The cost is finite iff some rate is achievable. -/
theorem asymptoticCostLOSCC_lt_top_iff {U : Matrix (A × B) (A × B) ℂ} :
    asymptoticCostLOSCC U < ⊤ ↔ ∃ E, IsAchievableRateLOSCC U E := by
  rw [lt_top_iff_ne_top, Ne, asymptoticCostLOSCC_eq_top_iff]
  push Not
  rfl

/-- **Least achievable rate**: `E` is the least achievable rate iff it equals the cost. -/
theorem isLeast_iff_asymptoticCostLOSCC_eq {U : Matrix (A × B) (A × B) ℂ} {E : ℝ} :
    IsLeast {E | IsAchievableRateLOSCC U E} E ↔ asymptoticCostLOSCC U = E := by
  refine ⟨fun h => le_antisymm (asymptoticCostLOSCC_le h.1)
      (le_iInf₂ fun E' hE' => EReal.coe_le_coe_iff.mpr (h.2 hE')), fun h => ?_⟩
  refine ⟨isAchievableRateLOSCC_iff_asymptoticCostLOSCC_le.mpr h.le, fun E' hE' => ?_⟩
  have := asymptoticCostLOSCC_le hE'
  rw [h] at this
  exact EReal.coe_le_coe_iff.mp this

/-- When some rate is achievable, the cost is a real number, and it is achievable. -/
theorem exists_asymptoticCostLOSCC_eq_coe {U : Matrix (A × B) (A × B) ℂ}
    (h : ∃ E, IsAchievableRateLOSCC U E) :
    ∃ E : ℝ, asymptoticCostLOSCC U = E ∧ IsAchievableRateLOSCC U E := by
  have hlt := asymptoticCostLOSCC_lt_top_iff.mpr h
  have hne : asymptoticCostLOSCC U ≠ ⊥ :=
    ne_bot_of_le_ne_bot (by simp) (asymptoticCostLOSCC_nonneg U)
  refine ⟨(asymptoticCostLOSCC U).toReal, (EReal.coe_toReal hlt.ne hne).symm, ?_⟩
  rw [isAchievableRateLOSCC_iff_asymptoticCostLOSCC_le, EReal.coe_toReal hlt.ne hne]

/-- **Compatibility with the real infimum**: `toReal` of the cost is the real `sInf` of the
achievable rates. Both are `0` when no rate is achievable, which is why the real-valued
infimum must not be used for universal statements. -/
theorem toReal_asymptoticCostLOSCC (U : Matrix (A × B) (A × B) ℂ) :
    (asymptoticCostLOSCC U).toReal = sInf {E | IsAchievableRateLOSCC U E} := by
  by_cases h : ∃ E, IsAchievableRateLOSCC U E
  · obtain ⟨E, hE, hach⟩ := exists_asymptoticCostLOSCC_eq_coe h
    rw [hE, EReal.toReal_coe, (isLeast_iff_asymptoticCostLOSCC_eq.mpr hE).csInf_eq]
  · push Not at h
    have hempty : {E | IsAchievableRateLOSCC U E} = ∅ := Set.eq_empty_of_forall_notMem h
    rw [asymptoticCostLOSCC_eq_top_iff.mpr h, hempty, Real.sInf_empty, EReal.toReal_top]

/-- **Finiteness for generalized Clifford gates** (no converse needed): `E_LOSCC(U) ≤ K(U)`. -/
theorem asymptoticCostLOSCC_le_choiEntropy [Nonempty A] [Nonempty B] {SA SB : Type}
    [Fintype SA] [DecidableEq SA] [Fintype SB] [DecidableEq SB] (EA : UnitaryErrorBasis A SA)
    (EB : UnitaryErrorBasis B SB) {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) (h : IsCliffordForm EA EB U) :
    asymptoticCostLOSCC U ≤ choiEntropy U :=
  asymptoticCostLOSCC_le (isAchievableRateLOSCC_choiEntropy EA EB hU h)

/-- **The converse as a statement about the cost**, for every unitary and without assuming
that any rate is achievable: `K(U) ≤ E_LOSCC(U)` in `EReal`. -/
theorem choiEntropy_le_asymptoticCostLOSCC (hconv : AsymptoticChoiLowerBound) [Nonempty A]
    [Nonempty B] {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ) :
    (choiEntropy U : EReal) ≤ asymptoticCostLOSCC U :=
  le_iInf₂ fun E hE => EReal.coe_le_coe_iff.mpr (hconv A B U hU E hE)

/-- **[WSM], "Unitaries with No Trade-off", one-round version**: for generalized Clifford
gates the asymptotic LOSCC cost equals `K(U)`, given the converse. -/
theorem asymptoticCostLOSCC_eq_choiEntropy (hconv : AsymptoticChoiLowerBound) [Nonempty A]
    [Nonempty B] {SA SB : Type} [Fintype SA] [DecidableEq SA] [Fintype SB] [DecidableEq SB]
    (EA : UnitaryErrorBasis A SA) (EB : UnitaryErrorBasis B SB) {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) (h : IsCliffordForm EA EB U) :
    asymptoticCostLOSCC U = choiEntropy U :=
  isLeast_iff_asymptoticCostLOSCC_eq.mp ⟨isAchievableRateLOSCC_choiEntropy EA EB hU h,
    fun _ hE => hconv A B U hU _ hE⟩

end Rates

end NLQC.Papers.WakakuwaSoedaMurao
