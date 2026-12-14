module

public import NLQC.Core.Games.ParallelPMRoutingExtend
public import NLQC.Core.Games.ParallelPMBridge

@[expose] public section

/-!
# The flag attack is an operational No-PE attack
-/

set_option synthInstance.maxSize 512

namespace NLQC.Core.CloningGame.PMOperational

open Matrix NLQC NLQC.Math NLQC.Core.DecoderScore NLQC.Core.BoundedWorkspace
  NLQC.Core.CloningGame.PMExtend Complex
open scoped ComplexOrder Kronecker

/-! ### Pure states with a maximally mixed reference are Choi states -/

section Choi

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The Stinespring isometry of a pure state with maximally mixed reference:
`F((l, 0), r) = √|ι| ψ(l, r)`. -/
noncomputable def choiIso (ψ : κ × ι → ℂ) : Matrix (κ × Fin 1) ι ℂ :=
  fun p r => ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) * ψ (p.1, r)

omit [DecidableEq ι] [Nonempty ι] in
theorem sqrt_card_mul_star :
    ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) * star ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) =
      Fintype.card ι := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast
  rfl

omit [DecidableEq κ] in
theorem isIsometry_choiIso {ψ : κ × ι → ℂ}
    (hm : ∀ r r', ∑ l, star (ψ (l, r)) * ψ (l, r') =
      if r = r' then ((Fintype.card ι : ℂ))⁻¹ else 0) :
    IsIsometry (choiIso ψ) := by
  have hc := sqrt_card_mul_star (ι := ι)
  have hd : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change (choiIso ψ)ᴴ * choiIso ψ = 1
  ext r r'
  simp only [Matrix.mul_apply, conjTranspose_apply, choiIso, Fintype.sum_prod_type,
    Fin.sum_univ_one, star_mul', Matrix.one_apply]
  have h : ∑ l, star ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) * star (ψ (l, r)) *
      (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) * ψ (l, r')) =
      ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) * star ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) *
        ∑ l, star (ψ (l, r)) * ψ (l, r') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [h, hc, hm]
  split_ifs
  · field_simp
  · simp

omit [Fintype κ] [DecidableEq κ] in
/-- **A pure state with maximally mixed reference is the Choi state of its isometry.** -/
theorem choiMatrix_channelOf_choiIso (ψ : κ × ι → ℂ) :
    choiMatrix (channelOf (choiIso ψ)) = pureState ψ := by
  have hc := sqrt_card_mul_star (ι := ι)
  have hd : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [choiMatrix_channelOf_eq_gram]
  ext p q
  simp only [Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, of_apply, choiIso,
    Fin.sum_univ_one, star_mul', smul_eq_mul, pureState_apply]
  rw [show ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) * ψ (p.1, p.2) *
      (star ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) * star (ψ (q.1, q.2))) =
      (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ) * star ((Real.sqrt (Fintype.card ι) : ℝ) : ℂ)) *
        (ψ (p.1, p.2) * star (ψ (q.1, q.2))) by ring, hc]
  field_simp

end Choi

/-! ### The Choi state of the phase-covariant cloner -/

/-- **The Choi state of the phase-covariant cloner** on `((O_A, O_B), R)`:
`(1/√2) Σ_r pcCloner|r⟩ ⊗ |r⟩`. -/
noncomputable def pcChoiVec : TestIndex → ℂ := fun p => (pmCoeff : ℂ) * pcCloner p.1 p.2

theorem pcChoiVec_marginal (r r' : Fin 2) :
    ∑ ab : Fin 2 × Fin 2, star (pcChoiVec (ab, r)) * pcChoiVec (ab, r') =
      if r = r' then 1 / 2 else 0 := by
  have hI := isIsometry_pcCloner
  have hc : star (pmCoeff : ℂ) * (pmCoeff : ℂ) = 1 / 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, pmCoeff_mul_self]
    push_cast
    ring
  have hrr : (pcClonerᴴ * pcCloner) r r' = if r = r' then 1 else 0 := by
    rw [show pcClonerᴴ * pcCloner = 1 from hI, Matrix.one_apply]
  rw [Matrix.mul_apply] at hrr
  simp only [conjTranspose_apply] at hrr
  have h : ∑ ab : Fin 2 × Fin 2, star (pcChoiVec (ab, r)) * pcChoiVec (ab, r') =
      star (pmCoeff : ℂ) * (pmCoeff : ℂ) * ∑ ab, star (pcCloner ab r) * pcCloner ab r' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    simp only [pcChoiVec, star_mul']
    ring
  rw [h, hrr, hc]
  split_ifs <;> simp

theorem pcChoiVec_norm : star pcChoiVec ⬝ᵥ pcChoiVec = 1 := by
  rw [dotProduct, Fintype.sum_prod_type_right]
  simp only [Pi.star_apply, pcChoiVec_marginal, ↓reduceIte, Fin.sum_univ_two]
  norm_num

/-- **The phase-covariant Choi state passes the prepare-and-measure test with probability `β`**
for either target. -/
theorem pcChoiVec_routePMTest (b : Bool) :
    star pcChoiVec ⬝ᵥ (routePMTest b *ᵥ pcChoiVec) = ((BB84Game.beta : ℝ) : ℂ) := by
  have hc' : (starRingEnd ℂ) (pmCoeff : ℂ) = pmCoeff := conj_ofReal _
  have h2 : (pmCoeff : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, pmCoeff_mul_self]
    push_cast
    ring
  have hβ : ((BB84Game.beta : ℝ) : ℂ) = (1 + (pmCoeff : ℂ)) / 2 := by
    simp [BB84Game.beta, pmCoeff]
  have h3 : (pmCoeff : ℂ) ^ 3 = pmCoeff / 2 := by rw [pow_succ, h2]; ring
  have h4 : (pmCoeff : ℂ) ^ 4 = 1 / 4 := by
    rw [show (pmCoeff : ℂ) ^ 4 = ((pmCoeff : ℂ) ^ 2) ^ 2 by ring, h2]
    norm_num
  rw [hβ]
  cases b <;>
  · simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, pcChoiVec, pcCloner,
      routePMTest_false_apply, routePMTest_true_apply, hc', map_ofNat]
    ring_nf
    simp only [I_sq, h2]
    ring_nf
    rw [h3, h4]
    ring

/-! ### Strategies whose state is a Choi state -/

section Strategies

variable {m : ℕ}

/-- **`S.state` is the pure state `ψ` with maximally mixed referee marginal**
(`Σ_l ψ(l, r)* ψ(l, r') = 2^{-m} δ_{r r'}`). -/
def IsRefMixedPure (S : ParallelStrategy (Fin 2) m) (ψ : Lab (Fin 2) m S.EA S.EB → ℂ) : Prop :=
  S.state = pureState ψ ∧ ∀ r r' : Fin m → Fin 2, ∑ l, star (ψ (l, r)) * ψ (l, r') =
    if r = r' then ((2 : ℂ) ^ m)⁻¹ else 0

/-- **The operational acceptance of the Choi isometry** equals the value of the strategy. -/
theorem pmOperationalAccept_choiIso {S : ParallelStrategy (Fin 2) m}
    {ψ : Lab (Fin 2) m S.EA S.EB → ℂ} (h : IsRefMixedPure S ψ) :
    IsIsometry (choiIso ψ) ∧
      pmOperationalAccept m 0 (channelOf (choiIso ψ)) S.encA S.encB = S.pmValue := by
  have hcard : (Fintype.card (Fin m → Fin 2) : ℂ) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  have hF : IsIsometry (choiIso ψ) := isIsometry_choiIso fun r r' => by rw [h.2, hcard]
  refine ⟨hF, ?_⟩
  rw [pmOperationalAccept_eq_pmRobustValue (choiIso ψ) hF S.encA S.encA_unitary S.encB
    S.encB_unitary 0, ParallelStrategy.pmRobustValue_zero]
  change (∑ z, effectScore (liftE (pmCore z)) (S.firstStage z *
    choiMatrix (channelOf (choiIso ψ)) * (S.firstStage z)ᴴ)) / 2 ^ m = S.pmValue
  rw [choiMatrix_channelOf_choiIso, ← h.1]
  rfl

/-- The laboratories of `m + 1` rounds without the referee, round `0` split off. -/
def labsSplit (EA EB : Type) :
    ((Fin (m + 1) → Fin 2) × EA) × ((Fin (m + 1) → Fin 2) × EB) ≃
      (((Fin m → Fin 2) × EA) × ((Fin m → Fin 2) × EB)) × (Fin 2 × Fin 2) where
  toFun l := (((Fin.tail l.1.1, l.1.2), (Fin.tail l.2.1, l.2.2)), (l.1.1 0, l.2.1 0))
  invFun p := ((Fin.cons p.2.1 p.1.1.1, p.1.1.2), (Fin.cons p.2.2 p.1.2.1, p.1.2.2))
  left_inv l := by
    obtain ⟨⟨a, ea⟩, ⟨b, eb⟩⟩ := l
    simp only [Fin.cons_self_tail]
  right_inv p := by
    obtain ⟨⟨⟨a, ea⟩, ⟨b, eb⟩⟩, ⟨a0, b0⟩⟩ := p
    simp only [Fin.tail_cons, Fin.cons_zero]

/-- The state of `extendWith`: `ψ` on the rounds `1, …, m` and `w` on round `0`. -/
noncomputable def extVec {EA EB : Type} (ψ : Lab (Fin 2) m EA EB → ℂ) (w : TestIndex → ℂ) :
    Lab (Fin 2) (m + 1) EA EB → ℂ :=
  fun g => ψ (labSplit m EA EB g).1 * w (labSplit m EA EB g).2

/-- **Adding a round with a maximally mixed reference keeps the state a Choi state.** -/
theorem isRefMixedPure_extendWith {w : TestIndex → ℂ} (hw : star w ⬝ᵥ w = 1)
    (hwm : ∀ r r' : Fin 2, ∑ ab : Fin 2 × Fin 2, star (w (ab, r)) * w (ab, r') =
      if r = r' then 1 / 2 else 0)
    {S : ParallelStrategy (Fin 2) m} {ψ : Lab (Fin 2) m S.EA S.EB → ℂ}
    (h : IsRefMixedPure S ψ) : IsRefMixedPure (extendWith w hw S) (extVec ψ w) := by
  refine ⟨?_, fun r r' => ?_⟩
  · change (S.state ⊗ₖ pureState w).submatrix (labSplit m S.EA S.EB) (labSplit m S.EA S.EB) =
      pureState (extVec ψ w)
    rw [h.1]
    ext g g'
    simp only [submatrix_apply, kroneckerMap_apply, pureState_apply, extVec, star_mul']
    ring
  · change ∑ l : ((Fin (m + 1) → Fin 2) × S.EA) × ((Fin (m + 1) → Fin 2) × S.EB),
      star (extVec ψ w (l, r)) * extVec ψ w (l, r') = _
    rw [← Equiv.sum_comp (labsSplit S.EA S.EB).symm, Fintype.sum_prod_type]
    have hfac : ∀ (l : ((Fin m → Fin 2) × S.EA) × ((Fin m → Fin 2) × S.EB)) (ab : Fin 2 × Fin 2),
        star (extVec ψ w ((labsSplit S.EA S.EB).symm (l, ab), r)) *
          extVec ψ w ((labsSplit S.EA S.EB).symm (l, ab), r') =
        (star (ψ (l, Fin.tail r)) * ψ (l, Fin.tail r')) *
          (star (w (ab, r 0)) * w (ab, r' 0)) := fun l ab => by
      obtain ⟨⟨a, ea⟩, ⟨b, eb⟩⟩ := l
      simp only [extVec, labsSplit, labSplit_apply, Equiv.coe_fn_symm_mk, Fin.tail_cons,
        Fin.cons_zero, star_mul']
      ring
    simp only [hfac, ← Finset.sum_mul_sum, h.2, hwm, fin_succ_fun_eq_iff r r']
    by_cases h0 : r 0 = r' 0 <;> by_cases ht : Fin.tail r = Fin.tail r' <;> simp [h0, ht]
    ring

end Strategies

/-! ### The flag attack and its extensions are operational -/

section Flag

/-- The two laboratories of two rounds regrouped by rounds: `((a, e_A), (b, e_B)) ↦
(((a₀, e_A), b₀), ((b₁, e_B), a₁))`. -/
def labsTwoEquiv : ((Fin 2 → Fin 2) × Fin 2) × ((Fin 2 → Fin 2) × Fin 2) ≃
    ((Fin 2 × Fin 2) × Fin 2) × ((Fin 2 × Fin 2) × Fin 2) where
  toFun l := (((l.1.1 0, l.1.2), l.2.1 0), ((l.2.1 1, l.2.2), l.1.1 1))
  invFun t := ((![t.1.1.1, t.2.2], t.1.1.2), (![t.1.2, t.2.1.1], t.2.1.2))
  left_inv l := by
    obtain ⟨⟨a, ea⟩, ⟨b, eb⟩⟩ := l
    have h : ∀ c : Fin 2 → Fin 2, ![c 0, c 1] = c := fun c => by
      funext i
      fin_cases i <;> rfl
    show ((![a 0, a 1], ea), (![b 0, b 1], eb)) = ((a, ea), (b, eb))
    rw [h a, h b]
  right_inv _ := rfl

theorem labsTwoEquiv_symm_apply (t : ((Fin 2 × Fin 2) × Fin 2) × ((Fin 2 × Fin 2) × Fin 2)) :
    labsTwoEquiv.symm t = ((![t.1.1.1, t.2.2], t.1.1.2), (![t.1.2, t.2.1.1], t.2.1.2)) := rfl

/-- The normalized flag state `u ⊗ u / 396`. -/
noncomputable def flagChoi : Lab (Fin 2) 2 (Fin 2) (Fin 2) → ℂ :=
  fun g => (1 / 396 : ℂ) * PMFlag.flagState g

theorem flagVec_refMarginal' (r r' : Fin 2) :
    ∑ t : (Fin 2 × Fin 2) × Fin 2, star (PMFlag.flagVec (t.1, (t.2, r))) *
      PMFlag.flagVec (t.1, (t.2, r')) = if r = r' then 198 else 0 := by
  rw [Fintype.sum_prod_type]
  exact PMFlag.flagVec_refMarginal r r'

/-- **The flag state is a Choi state**: pure, with maximally mixed referee qubits. -/
theorem isRefMixedPure_flag : IsRefMixedPure PMFlag.flagStrategy flagChoi := by
  refine ⟨?_, fun r r' => ?_⟩
  · change (((1 / 156816 : ℝ)) : ℂ) • pureState PMFlag.flagState = pureState flagChoi
    ext g g'
    simp only [Matrix.smul_apply, pureState_apply, flagChoi, star_mul', smul_eq_mul]
    norm_num
    ring
  · change ∑ l : ((Fin 2 → Fin 2) × Fin 2) × ((Fin 2 → Fin 2) × Fin 2),
      star (flagChoi (l, r)) * flagChoi (l, r') = _
    rw [← Equiv.sum_comp labsTwoEquiv.symm, Fintype.sum_prod_type]
    have hfac : ∀ t₁ t₂ : (Fin 2 × Fin 2) × Fin 2,
        star (flagChoi (labsTwoEquiv.symm (t₁, t₂), r)) *
          flagChoi (labsTwoEquiv.symm (t₁, t₂), r') =
        (1 / 156816 : ℂ) * ((star (PMFlag.flagVec (t₁.1, (t₁.2, r 0))) *
          PMFlag.flagVec (t₁.1, (t₁.2, r' 0))) * (star (PMFlag.flagVec (t₂.1, (t₂.2, r 1))) *
          PMFlag.flagVec (t₂.1, (t₂.2, r' 1)))) := fun t₁ t₂ => by
      obtain ⟨⟨a0, ea⟩, b0⟩ := t₁
      obtain ⟨⟨b1, eb⟩, a1⟩ := t₂
      simp only [flagChoi, PMFlag.flagState, PMFlag.prodS, PMFlag.labSiteEquiv_apply,
        labsTwoEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul']
      norm_num
      ring
    simp only [hfac, ← Finset.mul_sum]
    rw [← Finset.sum_mul, flagVec_refMarginal', flagVec_refMarginal']
    by_cases h0 : r 0 = r' 0 <;> by_cases h1 : r 1 = r' 1 <;>
      simp [h0, h1, funext_iff, Fin.forall_fin_two]
    norm_num

/-- **The flag attack is operational (two rounds)**: Alice applies the isometry
`choiIso flagChoi` to the two intercepted BB84 qubits (keeping her three qubits and sending Bob
his three), and with the flag decoders the printed prepare-and-measure protocol accepts with
probability `457057/627264 > β²`. -/
theorem flag_operational :
    IsIsometry (choiIso flagChoi) ∧
      pmOperationalAccept 2 0 (channelOf (choiIso flagChoi)) PMFlag.flagStrategy.encA
        PMFlag.flagStrategy.encB = 457057 / 627264 := by
  obtain ⟨hF, h⟩ := pmOperationalAccept_choiIso isRefMixedPure_flag
  exact ⟨hF, h.trans PMFlag.flagStrategy_pmValue⟩

/-- `β² < 457057/627264`: the operational flag attack beats `β²`. -/
theorem beta_sq_lt_flag_operational :
    BB84Game.beta ^ 2 < pmOperationalAccept 2 0 (channelOf (choiIso flagChoi))
      PMFlag.flagStrategy.encA PMFlag.flagStrategy.encB := by
  rw [flag_operational.2]
  exact PMFlag.beta_sq_lt_flagValue

/-- **Operational attacks for every `n + 2` rounds**: a strategy whose state is a Choi state, with
value `457057/627264 · β^n` (flag attack plus phase-covariant cloners). -/
theorem exists_refMixedPure (n : ℕ) :
    ∃ S : ParallelStrategy (Fin 2) (n + 2), ∃ ψ : Lab (Fin 2) (n + 2) S.EA S.EB → ℂ,
      IsRefMixedPure S ψ ∧ S.pmValue = 457057 / 627264 * BB84Game.beta ^ n := by
  induction n with
  | zero => exact ⟨PMFlag.flagStrategy, flagChoi, isRefMixedPure_flag, by
      rw [PMFlag.flagStrategy_pmValue]; ring⟩
  | succ n ih =>
    obtain ⟨S, ψ, hψ, hS⟩ := ih
    exact ⟨extendWith pcChoiVec pcChoiVec_norm S, extVec ψ pcChoiVec,
      isRefMixedPure_extendWith pcChoiVec_norm pcChoiVec_marginal hψ, by
        rw [extendWith_pmValue pcChoiVec_norm pcChoiVec_routePMTest, hS]; ring⟩

/-- **The printed prepare-and-measure protocol of `m ≥ 2` parallel rounds is not
`β^m`-sound against operational No-PE attacks**: there are a strategy, an isometry `F` (Alice's
operation on the `m` intercepted BB84 qubits, outputs to both laboratories) and the strategy's
decoders with operational acceptance probability `> β^m`. -/
theorem exists_operational_beta_pow_lt {m : ℕ} (hm : 2 ≤ m) :
    ∃ S : ParallelStrategy (Fin 2) m,
      ∃ F : Matrix ((((Fin m → Fin 2) × S.EA) × ((Fin m → Fin 2) × S.EB)) × Fin 1)
        (Fin m → Fin 2) ℂ, IsIsometry F ∧
        BB84Game.beta ^ m < pmOperationalAccept m 0 (channelOf F) S.encA S.encB := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨S, ψ, hψ, hS⟩ := exists_refMixedPure n
  obtain ⟨hF, h⟩ := pmOperationalAccept_choiIso hψ
  refine ⟨S, choiIso ψ, hF, ?_⟩
  rw [h, hS, pow_add, mul_comm (BB84Game.beta ^ n)]
  have hb : 0 < BB84Game.beta ^ n := pow_pos (BB84Game.half_lt_beta.trans' (by norm_num)) n
  exact mul_lt_mul_of_pos_right PMFlag.beta_sq_lt_flagValue hb

end Flag

end NLQC.Core.CloningGame.PMOperational
