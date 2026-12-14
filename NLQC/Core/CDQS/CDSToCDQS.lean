module

public import NLQC.Core.CDQS.ClassicalCDS
public import NLQC.Core.CDQS.CDQS
public import NLQC.Core.Localization.MeasureCopy
public import NLQC.Core.Games.BroadcastUncertainty
public import NLQC.Core.Protocols.StateTests

@[expose] public section

/-!
# A classical CDS protocol as a CDQS' protocol
-/

namespace NLQC.Core

open Matrix NLQC
open scoped ComplexOrder

namespace CDS

variable {X Y S : Type} [Fintype S] [DecidableEq S]

/-- The resource `Σ_r √π_r |r⟩|r⟩` purifying the shared randomness. -/
noncomputable def sharedState (C : CDS X Y S) : C.R × C.R → ℂ :=
  fun r => if r.1 = r.2 then ((√(C.shared r.1) : ℝ) : ℂ) else 0

/-- The isometry `|p⟩ ↦ Σ_m √w_p(m) |m⟩ ⊗ |m, p⟩` of a stochastic map `w` (output first,
the record `(m, p)` in the discarded register). -/
noncomputable def recordStine {M P : Type} [DecidableEq M] [DecidableEq P] (w : P → M → ℝ) :
    Matrix (M × (M × P)) P ℂ :=
  Matrix.of fun m p => if m.2 = (m.1, p) then ((√(w p m.1) : ℝ) : ℂ) else 0

theorem ofReal_sqrt_mul_self {t : ℝ} (ht : 0 ≤ t) : ((√t : ℝ) : ℂ) * ((√t : ℝ) : ℂ) = t := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht]

theorem isIsometry_recordStine {M P : Type} [Fintype M] [Fintype P] [DecidableEq M]
    [DecidableEq P] {w : P → M → ℝ} (hw0 : ∀ p m, 0 ≤ w p m) (hw1 : ∀ p, ∑ m, w p m = 1) :
    IsIsometry (recordStine w) := by
  unfold IsIsometry
  ext p p'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, recordStine, Matrix.of_apply, Matrix.one_apply]
  have e : ∀ m : M, ∀ e : M × P, star (if e = (m, p) then ((√(w p m) : ℝ) : ℂ) else 0) *
      (if e = (m, p') then ((√(w p' m) : ℝ) : ℂ) else 0) =
        if e = (m, p) then (if p = p' then (w p m : ℂ) else 0) else 0 := by
    intro m e
    by_cases h : e = (m, p)
    · subst h
      by_cases hp : p = p'
      · subst hp
        simp [Complex.conj_ofReal, ofReal_sqrt_mul_self (hw0 p m)]
      · have : ¬ (m, p) = (m, p') := fun h => hp (Prod.ext_iff.mp h).2
        simp [this, hp]
    · simp [h]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hp : p = p'
  · subst hp
    simp only [↓reduceIte]
    exact_mod_cast hw1 p
  · simp [hp]

/-- Alice's isometry `|s⟩|r⟩ ↦ Σ_a √P^x_{s,r}(a) |a⟩ ⊗ |a, s, r⟩`. -/
noncomputable def cdqsEncA (C : CDS X Y S) (x : X) :
    Matrix (C.MA × (C.MA × (S × C.R))) (S × C.R) ℂ :=
  recordStine fun p a => C.encA x p.1 p.2 a

/-- Bob's isometry `|r⟩ ↦ Σ_b √Q^y_r(b) |b⟩ ⊗ |b, r⟩`. -/
noncomputable def cdqsEncB (C : CDS X Y S) (y : Y) : Matrix (C.MB × (C.MB × C.R)) C.R ℂ :=
  recordStine fun r b => C.encB y r b

theorem isIsometry_cdqsEncA (C : CDS X Y S) (x : X) : IsIsometry (C.cdqsEncA x) :=
  isIsometry_recordStine (fun _ _ => C.encA_nonneg _ _ _ _) (fun _ => C.encA_sum _ _ _)

omit [Fintype S] [DecidableEq S] in
theorem isIsometry_cdqsEncB (C : CDS X Y S) (y : Y) : IsIsometry (C.cdqsEncB y) :=
  isIsometry_recordStine (fun _ _ => C.encB_nonneg _ _ _) (fun _ => C.encB_sum _ _)

omit [Fintype S] [DecidableEq S] in
theorem isUnitVector_sharedState (C : CDS X Y S) : IsUnitVector C.sharedState := by
  unfold IsUnitVector sharedState
  rw [Fintype.sum_prod_type]
  have e : ∀ r r' : C.R, Complex.normSq (if r = r' then ((√(C.shared r) : ℝ) : ℂ) else 0) =
      if r = r' then C.shared r else 0 := by
    intro r r'
    split_ifs
    · rw [Complex.normSq_ofReal, Real.mul_self_sqrt (C.shared_nonneg r)]
    · simp
  simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact C.shared_sum

omit [Fintype S] [DecidableEq S] in
/-- The resource matrix of `sharedState` is diagonal. -/
theorem resourceMatrix_sharedState (C : CDS X Y S) :
    resourceMatrix C.sharedState = Matrix.diagonal fun r => ((√(C.shared r) : ℝ) : ℂ) := by
  ext r r'
  simp [resourceMatrix, sharedState, Matrix.diagonal_apply]

omit [Fintype S] [DecidableEq S] in
/-- **The shared-randomness resource has Schmidt rank at most `|R|`.** -/
theorem schmidtRank_sharedState_le (C : CDS X Y S) :
    schmidtRank C.sharedState ≤ Fintype.card C.R := by
  rw [schmidtRank, resourceMatrix_sharedState]
  exact Matrix.rank_le_card_width _

/-- **The CDQS' protocol of a classical CDS protocol** (secret register `S` fed in the
computational basis). -/
@[reducible] noncomputable def toCDQSC (C : CDS X Y S) : CDQS X Y S where
  RA := C.R
  RB := C.R
  MA := C.MA
  MB := C.MB
  EA := C.MA × (S × C.R)
  EB := C.MB × C.R
  resource := C.sharedState
  resource_unit := C.isUnitVector_sharedState
  encA := C.cdqsEncA
  encB := C.cdqsEncB
  encA_isometry := C.isIsometry_cdqsEncA
  encB_isometry := C.isIsometry_cdqsEncB

/-- The Stinespring isometry of `toCDQSC` on a classical secret. -/
theorem toCDQSC_stine_apply (C : CDS X Y S) (x : X) (y : Y) (a : C.MA) (b : C.MB)
    (ea : C.MA × (S × C.R)) (eb : C.MB × C.R) (s : S) :
    C.toCDQSC.stine x y ((a, b), (ea, eb)) s =
      if ea = (a, (s, eb.2)) ∧ eb.1 = b then
        ((√(C.encA x s eb.2 a) : ℝ) : ℂ) * ((√(C.encB y eb.2 b) : ℝ) : ℂ) *
          ((√(C.shared eb.2) : ℝ) : ℂ) else 0 := by
  rw [CDQS.stine_apply]
  change ∑ ra, ∑ rb, C.cdqsEncA x (a, ea) (s, ra) * C.cdqsEncB y (b, eb) rb * C.sharedState
    (ra, rb) = _
  obtain ⟨a1, s1, r1⟩ := ea
  obtain ⟨b1, r2⟩ := eb
  simp only [cdqsEncA, cdqsEncB, recordStine, sharedState, Matrix.of_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single r1 (fun ra _ h => by simp [Ne.symm h]) (by simp)]
  rw [Finset.sum_eq_single r2 (fun rb _ h => by simp [Ne.symm h]) (by simp)]
  by_cases h1 : a1 = a
  · by_cases h2 : s1 = s
    · by_cases h3 : r1 = r2
      · by_cases h4 : b1 = b
        · subst h1 h2 h3 h4; simp
        · simp [h4]
      · simp [h3]
    · simp [h2]
  · simp [h1]

/-- **For a classical secret the referee sees the transcript distribution**:
`ρ_M(s, x, y) = diag(T_s^{x,y})`. -/
theorem secretState_toCDQSC (C : CDS X Y S) (x : X) (y : Y) (s : S) :
    C.toCDQSC.secretState x y s = Matrix.diagonal fun p => (C.transcript x y s p : ℂ) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  have hV : ∀ m m' : C.MA × C.MB, C.toCDQSC.secretState x y s m m' =
      ∑ e, C.toCDQSC.stine x y (m, e) s * star (C.toCDQSC.stine x y (m', e) s) := by
    intro m m'
    simp only [CDQS.secretState, CDQS.channel, channelOf_apply, ptraceB_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.single_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, ite_mul, zero_mul]
  rw [hV, Fintype.sum_prod_type, Matrix.diagonal_apply]
  have hS : ∀ (ea : C.MA × (S × C.R)) (eb : C.MB × C.R) (a a' : C.MA) (b b' : C.MB),
      C.toCDQSC.stine x y ((a, b), (ea, eb)) s * star (C.toCDQSC.stine x y ((a', b'), (ea, eb)) s)
        = if ea = (a, (s, eb.2)) ∧ eb.1 = b ∧ a = a' ∧ b = b' then
          ((C.encA x s eb.2 a * C.encB y eb.2 b * C.shared eb.2 : ℝ) : ℂ) else 0 := by
    intro ea eb a a' b b'
    rw [toCDQSC_stine_apply, toCDQSC_stine_apply]
    by_cases h1 : ea = (a, (s, eb.2)) ∧ eb.1 = b
    · by_cases h2 : a = a' ∧ b = b'
      · obtain ⟨rfl, rfl⟩ := h2
        simp only [h1, and_self, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
        have e := fun t (ht : 0 ≤ t) => ofReal_sqrt_mul_self (t := t) ht
        calc ((√(C.encA x s eb.2 a) : ℝ) : ℂ) * ((√(C.encB y eb.2 b) : ℝ) : ℂ) *
              ((√(C.shared eb.2) : ℝ) : ℂ) * (((√(C.encA x s eb.2 a) : ℝ) : ℂ) *
              ((√(C.encB y eb.2 b) : ℝ) : ℂ) * ((√(C.shared eb.2) : ℝ) : ℂ))
            = (((√(C.encA x s eb.2 a) : ℝ) : ℂ) * ((√(C.encA x s eb.2 a) : ℝ) : ℂ)) *
              (((√(C.encB y eb.2 b) : ℝ) : ℂ) * ((√(C.encB y eb.2 b) : ℝ) : ℂ)) *
              (((√(C.shared eb.2) : ℝ) : ℂ) * ((√(C.shared eb.2) : ℝ) : ℂ)) := by ring
          _ = _ := by
            rw [e _ (C.encA_nonneg _ _ _ _), e _ (C.encB_nonneg _ _ _), e _ (C.shared_nonneg _)]
            push_cast; ring
      · have h3 : ¬ (ea = (a', (s, eb.2)) ∧ eb.1 = b') := by
          rintro ⟨h3, h4⟩
          refine h2 ⟨?_, h1.2.symm.trans h4⟩
          have := h1.1.symm.trans h3
          exact (Prod.ext_iff.mp this).1
        have h4 : ¬ (ea = (a, (s, eb.2)) ∧ eb.1 = b ∧ a = a' ∧ b = b') :=
          fun h => h2 ⟨h.2.2.1, h.2.2.2⟩
        simp only [h3, h4, ↓reduceIte, star_zero, mul_zero]
    · have h4 : ¬ (ea = (a, (s, eb.2)) ∧ eb.1 = b ∧ a = a' ∧ b = b') :=
        fun h => h1 ⟨h.1, h.2.1⟩
      simp only [h1, h4, ↓reduceIte, zero_mul]
  simp only [hS]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  by_cases h : (a, b) = (a', b')
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
    simp only [and_true, h, ↓reduceIte, ite_and]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    simp only [transcript, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun r _ => by push_cast; ring
  · have h' : ¬ (a = a' ∧ b = b') := fun h2 => h (Prod.ext h2.1 h2.2)
    simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun r _ =>
      Finset.sum_eq_zero fun ea _ => ?_
    simp only [ite_eq_right_iff]
    exact fun h2 => absurd ⟨h2.2.2.1, h2.2.2.2⟩ h'

/-- The computational-basis quadratic form reads a diagonal entry. -/
theorem qform_single_one {M : Type} [Fintype M] [DecidableEq M] (m : M) (Z : Matrix M M ℂ) :
    qform (Pi.single m 1) Z = Z m m := by
  simp [qform, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem sum_single_mul_star {M : Type} [Fintype M] [DecidableEq M] (q q' : M) :
    ∑ l : M, (Pi.single l (1 : ℂ) : M → ℂ) q * star ((Pi.single l (1 : ℂ) : M → ℂ) q') =
      if q = q' then 1 else 0 := by
  simp only [Pi.single_apply]
  rw [Finset.sum_eq_single q (fun l _ h => by simp [Ne.symm h]) (by simp)]
  by_cases h : q = q' <;> simp [h, eq_comm]

/-- **Correctness transfers**: an `ε`-correct CDS protocol is an `ε`-correct CDQS' protocol;
the referee measures the messages and applies the classical decoder. -/
theorem Correct.toCDQSC {C : CDS X Y S} {f : X → Y → Bool} {ε : ℝ} (h : C.Correct f ε) :
    C.toCDQSC.CorrectC f ε := by
  intro x y hf
  obtain ⟨dec, hdec⟩ := h x y hf
  refine ⟨measureMap (fun p : C.MA × C.MB => Pi.single p 1) dec,
    isChannel_measureMap dec sum_single_mul_star, fun s => ?_⟩
  rw [measureMap_apply, secretState_toCDQSC]
  simp only [↓reduceIte, qform_single_one, Matrix.diagonal_apply_eq]
  have e : (∑ l : C.MA × C.MB, if dec l = s then (C.transcript x y s l : ℂ) else 0) =
      ((C.successProb x y dec s : ℝ) : ℂ) := by
    simp only [successProb, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
  rw [e, Complex.ofReal_re]
  exact hdec s

/-- **Privacy transfers**: a `δ`-private CDS protocol (full `ℓ₁` norm) is a `δ/2`-secure
CDQS' protocol (trace distance), with the diagonal simulator. -/
theorem Private.toCDQSC {C : CDS X Y S} {f : X → Y → Bool} {δ : ℝ} (h : C.Private f δ) :
    C.toCDQSC.SecureC f (δ / 2) := by
  intro x y hf
  obtain ⟨sim, hsim0, hsim1, hsim⟩ := h x y hf
  refine ⟨Matrix.diagonal fun p => (sim p : ℂ), ?_, ?_, fun s => ?_⟩
  · exact Matrix.PosSemidef.diagonal fun p => by
      simp only [Pi.zero_apply]; exact_mod_cast hsim0 p
  · rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hsim1, Complex.ofReal_one]
  · rw [secretState_toCDQSC, Broadcast.traceDist, Matrix.diagonal_sub]
    have e : (fun p => (sim p : ℂ) - (C.transcript x y s p : ℂ)) =
        fun p => ((sim p - C.transcript x y s p : ℝ) : ℂ) := by
      ext p; push_cast; ring
    rw [e, traceNorm_diagonal_real]
    have := hsim s
    simp only [abs_sub_comm (sim _)]
    linarith

end CDS

end NLQC.Core
