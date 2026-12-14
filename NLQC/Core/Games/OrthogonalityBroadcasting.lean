module

public import NLQC.Core.Models.ClassicalCommunication.FiniteLocalization
public import NLQC.Core.Models.ClassicalCommunication.FiniteInstruments

@[expose] public section

/-!
# Orthogonality broadcasting
-/


namespace NLQC.Core.Broadcast

open Matrix NLQC NLQC.ClassicalCommunication
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Partial traces in the Heisenberg picture -/

section Trace

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
theorem trace_mul_ptraceB (X : Matrix α α ℂ) (Y : Matrix (α × β) (α × β) ℂ) :
    trace (X * ptraceB α β Y) = trace ((X ⊗ₖ (1 : Matrix β β ℂ)) * Y) := by
  simp [trace, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.mul_sum,
    ite_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq β] in
theorem trace_mul_ptraceA (X : Matrix β β ℂ) (Y : Matrix (α × β) (α × β) ℂ) :
    trace (X * ptraceA α β Y) = trace (((1 : Matrix α α ℂ) ⊗ₖ X) * Y) := by
  simp [trace, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.mul_sum,
    ite_mul]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  exact Finset.sum_comm

omit [DecidableEq α] in
/-- `Tr(A B)` is real for Hermitian `A`, `B`. -/
theorem trace_mul_im_eq_zero {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (trace (A * B)).im = 0 := by
  have h : star (trace (A * B)) = trace (A * B) := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]
  have := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

theorem trace_mul_re_nonneg {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (trace (A * B)).re := by
  obtain ⟨C, hC, -, hCC⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hA.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hA.nonneg)
  have hCH : Cᴴ = C := hC.star_eq
  have hA' : A = Cᴴ * C := by rw [hCH]; exact hCC.symm
  rw [hA', Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have := (hB.mul_mul_conjTranspose_same C).trace_nonneg
  rw [Matrix.mul_assoc] at this
  exact (Complex.nonneg_iff.mp this).1

end Trace

/-! ### Strategies -/

section Strategies

variable {ι Θ I : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ] [Fintype I]

/-- A stochastic decoder `x ↦ q(· | x)`. -/
def IsStochastic {X : Type} [Fintype X] (q : X → I → ℝ) : Prop :=
  (∀ x i, 0 ≤ q x i) ∧ ∀ x, ∑ i, q x i = 1

/-- The prior-averaged score of per-state success probabilities. -/
def score (p : Θ → I → ℝ) (P : Θ → I → ℝ) : ℝ := ∑ θ, ∑ i, p θ i * P θ i

/-- **Post-information discrimination** (`eq:post-information-measure`): a POVM measured
before `θ` is announced, and a stochastic decoder `q(i | x, θ)` afterwards. -/
structure PostInfo (ι X Θ I : Type) [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype I] where
  povm : FinitePOVM ι X
  dec : Θ → X → I → ℝ
  dec_stoch : ∀ θ, IsStochastic (dec θ)

/-- Success probability of a post-information strategy on `ρ_{i|θ}`. -/
noncomputable def PostInfo.prob {X : Type} [Fintype X] (S : PostInfo ι X Θ I)
    (ρ : Θ → I → Matrix ι ι ℂ) (θ : Θ) (i : I) : ℝ :=
  ∑ x, S.dec θ x i * (trace ((S.povm.effect x) * ρ θ i)).re

/-- **Classical (qc) broadcasting**: a finite instrument whose quantum output goes to Alice
and whose classical outcome goes to Bob; Alice measures a POVM chosen after `θ`, Bob decodes
his classical record with a stochastic decoder. -/
structure QCStrategy (ι A X E Θ I : Type) [Fintype ι] [DecidableEq ι] [Fintype A]
    [DecidableEq A] [Fintype X] [Fintype E] [Fintype I] where
  inst : FiniteKrausInstrument ι A X E
  alice : Θ → FinitePOVM A I
  bob : Θ → X → I → ℝ
  bob_stoch : ∀ θ, IsStochastic (bob θ)

section QC

variable {A X E : Type} [Fintype A] [DecidableEq A] [Fintype X] [Fintype E]

/-- Alice's success probability: her POVM on her reduced output. -/
noncomputable def QCStrategy.probA (S : QCStrategy ι A X E Θ I) (ρ : Θ → I → Matrix ι ι ℂ)
    (θ : Θ) (i : I) : ℝ :=
  (trace ((S.alice θ).effect i * S.inst.channel (ρ θ i))).re

/-- Bob's success probability: his decoder on the classical outcome. -/
noncomputable def QCStrategy.probB (S : QCStrategy ι A X E Θ I) (ρ : Θ → I → Matrix ι ι ℂ)
    (θ : Θ) (i : I) : ℝ :=
  ∑ x, S.bob θ x i * (trace (S.inst.branch x (ρ θ i))).re

end QC

/-- **Quantum broadcasting**: a channel `ι → A ⊗ B` given by a Stinespring isometry with a
finite environment; Alice and Bob measure their reduced outputs with POVMs chosen after `θ`. -/
structure QStrategy (ι A B E Θ I : Type) [Fintype ι] [DecidableEq ι] [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [Fintype I] where
  iso : Matrix ((A × B) × E) ι ℂ
  isometry : IsIsometry iso
  alice : Θ → FinitePOVM A I
  bob : Θ → FinitePOVM B I

section Q

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]

/-- Alice's success probability on her reduced output state. -/
noncomputable def QStrategy.probA (S : QStrategy ι A B E Θ I) (ρ : Θ → I → Matrix ι ι ℂ)
    (θ : Θ) (i : I) : ℝ :=
  (trace ((S.alice θ).effect i * ptraceB A B (channelOf S.iso (ρ θ i)))).re

/-- Bob's success probability on his reduced output state. -/
noncomputable def QStrategy.probB (S : QStrategy ι A B E Θ I) (ρ : Θ → I → Matrix ι ι ℂ)
    (θ : Θ) (i : I) : ℝ :=
  (trace ((S.bob θ).effect i * ptraceA A B (channelOf S.iso (ρ θ i)))).re

end Q

end Strategies

/-! ### Classical broadcasting and post-information discrimination -/

section PostInformation

variable {ι Θ I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]

section Instrument

variable {A X E : Type} [Fintype A] [DecidableEq A] [Fintype X] [Fintype E]

/-- The POVM of an instrument's classical outcome: `Π_x = Σ_e K_{x,e}† K_{x,e}`. -/
noncomputable def instPOVM (K : FiniteKrausInstrument ι A X E) : FinitePOVM ι X where
  effect x := ∑ e, (K.operator x e)ᴴ * K.operator x e
  positive _ := posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _
  normalized := K.normalized

omit [DecidableEq A] in
theorem trace_branch (K : FiniteKrausInstrument ι A X E) (x : X) (ρ : Matrix ι ι ℂ) :
    trace (K.branch x ρ) = trace ((instPOVM K).effect x * ρ) := by
  simp only [FiniteKrausInstrument.branch, krausMap_apply, trace_sum, instPOVM, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [trace_mul_comm, ← Matrix.mul_assoc]

/-- **qc broadcasting ⇒ post-information**: Bob's classical record is the outcome of the
instrument's POVM, so his decoder is a post-information strategy with his score. -/
noncomputable def QCStrategy.toPostInfo (S : QCStrategy ι A X E Θ I) : PostInfo ι X Θ I :=
  ⟨instPOVM S.inst, S.bob, S.bob_stoch⟩

theorem QCStrategy.prob_toPostInfo (S : QCStrategy ι A X E Θ I) (ρ : Θ → I → Matrix ι ι ℂ) :
    S.toPostInfo.prob ρ = S.probB ρ := by
  funext θ i
  simp only [PostInfo.prob, QCStrategy.probB, QCStrategy.toPostInfo, trace_branch]

end Instrument

section Classical

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The diagonal POVM of a stochastic decoder on a classical register. -/
noncomputable def diagPOVM (q : X → I → ℝ) (hq : IsStochastic q) : FinitePOVM X I where
  effect i := diagonal fun x => ((q x i : ℝ) : ℂ)
  positive i := posSemidef_diagonal_iff.mpr fun x => by exact_mod_cast hq.1 x i
  normalized := by
    ext x y
    simp only [Matrix.sum_apply, diagonal_apply, Matrix.one_apply]
    split_ifs
    · rw [← Complex.ofReal_sum]; exact_mod_cast hq.2 x
    · simp

/-- Measure-and-prepare Kraus operators `|x⟩⟨e| M_x`. -/
noncomputable def mpOperator (P : FinitePOVM ι X) (x : X) (e : ι) : Matrix X ι ℂ :=
  of fun a i => if a = x then P.measurementOperator x e i else 0

theorem sum_mpOperator (P : FinitePOVM ι X) (x : X) :
    ∑ e, (mpOperator P x e)ᴴ * mpOperator P x e = P.effect x := by
  rw [← P.measurementOperator_gram x]
  ext i j
  simp [mpOperator, Matrix.mul_apply, Matrix.sum_apply, conjTranspose_apply]

/-- The measure-and-prepare instrument of a POVM: the outcome `x` is recorded classically and
also prepared as `|x⟩` for Alice. -/
noncomputable def mpInstrument (P : FinitePOVM ι X) : FiniteKrausInstrument ι X X ι where
  operator := mpOperator P
  normalized := by
    rw [Finset.sum_congr rfl fun x _ => sum_mpOperator P x]
    exact P.normalized

theorem mpInstrument_branch (P : FinitePOVM ι X) (x : X) (ρ : Matrix ι ι ℂ) :
    (mpInstrument P).branch x ρ = trace (P.effect x * ρ) • single x x 1 := by
  rw [← P.measurementOperator_gram x, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  ext a b
  simp [FiniteKrausInstrument.branch, krausMap_apply, mpInstrument, mpOperator,
    Matrix.mul_apply, Matrix.sum_apply, single_apply, conjTranspose_apply, trace]
  rcases eq_or_ne a x with rfl | ha
  · rcases eq_or_ne b a with rfl | hb
    · simp only [↓reduceIte, and_self, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · simp [hb, Ne.symm hb]
  · simp [ha, Ne.symm ha]

/-- **Post-information ⇒ fully classical broadcasting**: measure, copy the outcome to both
recipients, and let both decode it with the same post-information decoder. -/
noncomputable def PostInfo.toQC (S : PostInfo ι X Θ I) : QCStrategy ι X X ι Θ I where
  inst := mpInstrument S.povm
  alice θ := diagPOVM (S.dec θ) (S.dec_stoch θ)
  bob := S.dec
  bob_stoch := S.dec_stoch

theorem PostInfo.probB_toQC (S : PostInfo ι X Θ I) (ρ : Θ → I → Matrix ι ι ℂ) :
    S.toQC.probB ρ = S.prob ρ := by
  funext θ i
  simp only [QCStrategy.probB, PostInfo.toQC, PostInfo.prob, mpInstrument_branch, trace_smul,
    trace_single_eq_same, smul_eq_mul, mul_one]

theorem trace_diagonal_mul_single (d : X → ℂ) (x : X) :
    trace (diagonal d * single x x 1) = d x := by
  rw [trace_mul_comm, trace_single_mul, one_smul, diagonal_apply_eq]

theorem PostInfo.probA_toQC (S : PostInfo ι X Θ I) (ρ : Θ → I → Matrix ι ι ℂ) :
    S.toQC.probA ρ = S.prob ρ := by
  funext θ i
  simp only [QCStrategy.probA, PostInfo.toQC, FiniteKrausInstrument.channel, LinearMap.sum_apply,
    mpInstrument_branch, Matrix.mul_sum, trace_sum, diagPOVM, Matrix.mul_smul, trace_smul,
    trace_diagonal_mul_single, smul_eq_mul, Complex.re_sum, PostInfo.prob]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, Complex.re_ofReal_mul]

end Classical

end PostInformation

/-! ### Values -/

section Values

variable {ι Θ I : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ] [Fintype I]

/-- Mutual domination of two sets of reals gives equal suprema (with Mathlib's conventions for
empty and unbounded sets). -/
theorem sSup_eq_of_dominate {S T : Set ℝ} (h1 : ∀ s ∈ S, ∃ t ∈ T, s ≤ t)
    (h2 : ∀ t ∈ T, ∃ s ∈ S, t ≤ s) : sSup S = sSup T := by
  by_cases hS : BddAbove S
  · have hT : BddAbove T := by
      obtain ⟨b, hb⟩ := hS
      exact ⟨b, fun t ht => by obtain ⟨s, hs, hts⟩ := h2 t ht; exact hts.trans (hb hs)⟩
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · have hTe : T = ∅ := by
        ext t
        simp only [Set.mem_empty_iff_false, iff_false]
        intro ht
        obtain ⟨s, hs, -⟩ := h2 t ht
        rw [hSe] at hs
        exact hs
      rw [hSe, hTe]
    · have hTne : T.Nonempty := by
        obtain ⟨s, hs⟩ := hSne
        obtain ⟨t, ht, -⟩ := h1 s hs
        exact ⟨t, ht⟩
      apply le_antisymm
      · exact csSup_le hSne fun s hs => by
          obtain ⟨t, ht, hst⟩ := h1 s hs; exact hst.trans (le_csSup hT ht)
      · exact csSup_le hTne fun t ht => by
          obtain ⟨s, hs, hts⟩ := h2 t ht; exact hts.trans (le_csSup hS hs)
  · have hT : ¬ BddAbove T := fun ⟨b, hb⟩ =>
      hS ⟨b, fun s hs => by obtain ⟨t, ht, hst⟩ := h1 s hs; exact hst.trans (hb ht)⟩
    rw [Real.sSup_of_not_bddAbove hS, Real.sSup_of_not_bddAbove hT]

/-- Scores of post-information strategies. -/
def piSet (p : Θ → I → ℝ) (ρ : Θ → I → Matrix ι ι ℂ) : Set ℝ :=
  {s | ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (S : PostInfo ι X Θ I),
    s = score p (S.prob ρ)}

/-- Min-scores `min(S_A, S_B)` of classical (qc) broadcasting strategies. -/
def cbcSet (p : Θ → I → ℝ) (ρ : Θ → I → Matrix ι ι ℂ) : Set ℝ :=
  {s | ∃ (A X E : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype X) (_ : DecidableEq X)
    (_ : Fintype E) (S : QCStrategy ι A X E Θ I),
    s = min (score p (S.probA ρ)) (score p (S.probB ρ))}

/-- Min-scores `min(S_A, S_B)` of quantum broadcasting strategies. -/
def bcSet (p : Θ → I → ℝ) (ρ : Θ → I → Matrix ι ι ℂ) : Set ℝ :=
  {s | ∃ (A B E : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype B) (_ : DecidableEq B)
    (_ : Fintype E) (_ : DecidableEq E) (S : QStrategy ι A B E Θ I),
    s = min (score p (S.probA ρ)) (score p (S.probB ρ))}

/-- `P_{p-i}` (`eq:post-information-measure`). -/
noncomputable def piValue (p : Θ → I → ℝ) (ρ : Θ → I → Matrix ι ι ℂ) : ℝ := sSup (piSet p ρ)

/-- `P_{c-bc}`: classical (qc) orthogonality broadcasting. -/
noncomputable def cbcValue (p : Θ → I → ℝ) (ρ : Θ → I → Matrix ι ι ℂ) : ℝ :=
  sSup (cbcSet p ρ)

/-- `P_{bc}` (`Eq:broadcasting-defn`): quantum orthogonality broadcasting. -/
noncomputable def bcValue (p : Θ → I → ℝ) (ρ : Θ → I → Matrix ι ι ℂ) : ℝ := sSup (bcSet p ρ)

/-- **Classical broadcasting equals post-information discrimination**
(`Prop:classical-orthogonal-broadcasting`), for every finite ensemble and every joint prior. -/
theorem cbcValue_eq_piValue (p : Θ → I → ℝ) (ρ : Θ → I → Matrix ι ι ℂ) :
    cbcValue p ρ = piValue p ρ := by
  refine sSup_eq_of_dominate ?_ ?_
  · rintro s ⟨A, X, E, _, _, _, _, _, S, rfl⟩
    exact ⟨_, ⟨X, inferInstance, inferInstance, S.toPostInfo, rfl⟩,
      by rw [S.prob_toPostInfo]; exact min_le_right _ _⟩
  · rintro t ⟨X, _, _, S, rfl⟩
    refine ⟨_, ⟨X, X, ι, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, S.toQC, rfl⟩, ?_⟩
    rw [S.probA_toQC, S.probB_toQC, min_self]

end Values

/-! ### Perfect broadcasting and the exact criterion -/

section Perfect

variable {ι Θ I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]

/-- A density matrix. -/
def IsDensity (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ trace ρ = 1

/-- Both recipients identify every `ρ_{i|θ}` with certainty. -/
def QCStrategy.IsPerfect {A X E : Type} [Fintype A] [DecidableEq A] [Fintype X] [Fintype E]
    (S : QCStrategy ι A X E Θ I) (ρ : Θ → I → Matrix ι ι ℂ) : Prop :=
  ∀ θ i, S.probA ρ θ i = 1 ∧ S.probB ρ θ i = 1

/-- Both recipients identify every `ρ_{i|θ}` with certainty. -/
def QStrategy.IsPerfect {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] (S : QStrategy ι A B E Θ I) (ρ : Θ → I → Matrix ι ι ℂ) : Prop :=
  ∀ θ i, S.probA ρ θ i = 1 ∧ S.probB ρ θ i = 1

/-- **Perfect classical orthogonality broadcasting** of the ensemble. -/
def ClassicallyBroadcastable (ρ : Θ → I → Matrix ι ι ℂ) : Prop :=
  ∃ (A X E : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype X) (_ : Fintype E)
    (S : QCStrategy ι A X E Θ I), S.IsPerfect ρ

/-- **Perfect (quantum) orthogonality broadcasting** of the ensemble. -/
def Broadcastable (ρ : Θ → I → Matrix ι ι ℂ) : Prop :=
  ∃ (A B E : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype B) (_ : DecidableEq B)
    (_ : Fintype E) (_ : DecidableEq E) (S : QStrategy ι A B E Θ I), S.IsPerfect ρ

/-- The POVM condition `Tr[Π_x ρ_{i|θ}] Tr[Π_x ρ_{j|θ}] = 0` for `i ≠ j`
(`Eq:classical-broadcast-condition`). -/
def HasSeparatingPOVM (ρ : Θ → I → Matrix ι ι ℂ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (P : FinitePOVM ι X),
    ∀ θ x i j, i ≠ j → trace (P.effect x * ρ θ i) * trace (P.effect x * ρ θ j) = 0

theorem sum_re_trace_effect {X : Type} [Fintype X] (P : FinitePOVM ι X) (ρ : Matrix ι ι ℂ) :
    ∑ x, (trace (P.effect x * ρ)).re = (trace ρ).re := by
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, P.normalized, Matrix.one_mul]

theorem le_one_of_stochastic {X : Type} [Fintype X] {q : X → I → ℝ} (hq : IsStochastic q)
    (x : X) (i : I) : q x i ≤ 1 := by
  rw [← hq.2 x]
  exact Finset.single_le_sum (fun k _ => hq.1 x k) (Finset.mem_univ i)

/-- **The exact criterion** (`Eq:classical-broadcast-condition`): for an ensemble of density
matrices, perfect classical orthogonality broadcasting is possible iff some POVM gives, for
each `θ`, disjoint supports to the outcome distributions of distinct `ρ_{i|θ}`. The converse
measures this POVM and copies its outcome to both recipients. -/
theorem classicallyBroadcastable_iff [Nonempty I] {ρ : Θ → I → Matrix ι ι ℂ}
    (hρ : ∀ θ i, IsDensity (ρ θ i)) : ClassicallyBroadcastable ρ ↔ HasSeparatingPOVM ρ := by
  classical
  constructor
  · rintro ⟨A, X, E, _, _, _, _, S, hS⟩
    refine ⟨X, inferInstance, instPOVM S.inst, fun θ x i j hij => ?_⟩
    set P := instPOVM S.inst
    have hre : ∀ k, (trace (P.effect x * ρ θ k) : ℂ) = ((trace (P.effect x * ρ θ k)).re : ℂ) :=
      fun k => (Complex.ext rfl (by
        simp [trace_mul_im_eq_zero (P.positive x).isHermitian (hρ θ k).1.isHermitian]))
    -- Bob's decoder is `1` wherever a state has positive weight.
    have hone : ∀ k y, (trace (P.effect y * ρ θ k)).re ≠ 0 → S.bob θ y k = 1 := by
      intro k y hy
      have h1 := (hS θ k).2
      simp only [QCStrategy.probB, trace_branch] at h1
      have h2 := sum_re_trace_effect P (ρ θ k)
      rw [(hρ θ k).2, Complex.one_re] at h2
      have hsum : ∑ z, (1 - S.bob θ z k) * (trace (P.effect z * ρ θ k)).re = 0 := by
        simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
        rw [h2, h1, sub_self]
      have hnn : ∀ z ∈ Finset.univ, 0 ≤ (1 - S.bob θ z k) * (trace (P.effect z * ρ θ k)).re :=
        fun z _ => mul_nonneg (sub_nonneg.mpr (le_one_of_stochastic (S.bob_stoch θ) z k))
          (trace_mul_re_nonneg (P.positive z) (hρ θ k).1)
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum y (Finset.mem_univ y)
      have := (mul_eq_zero.mp this).resolve_right hy
      linarith
    rw [hre i, hre j, ← Complex.ofReal_mul]
    norm_cast
    by_contra hne
    have hi := hone i x (left_ne_zero_of_mul hne)
    have hj := hone j x (right_ne_zero_of_mul hne)
    have hle : S.bob θ x i + S.bob θ x j ≤ ∑ k, S.bob θ x k := by
      rw [← Finset.sum_pair hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ => (S.bob_stoch θ).1 x k
    rw [(S.bob_stoch θ).2 x, hi, hj] at hle
    norm_num at hle
  · rintro ⟨X, _, P, hP⟩
    obtain ⟨i₀⟩ := ‹Nonempty I›
    let g : Θ → X → I := fun θ x =>
      if h : ∃ i, trace (P.effect x * ρ θ i) ≠ 0 then h.choose else i₀
    let dec : Θ → X → I → ℝ := fun θ x i => if g θ x = i then 1 else 0
    have hdec : ∀ θ, IsStochastic (dec θ) := fun θ =>
      ⟨fun x i => by simp only [dec]; split_ifs <;> norm_num,
        fun x => by simp [dec]⟩
    let S : PostInfo ι X Θ I := ⟨P, dec, hdec⟩
    have hprob : ∀ θ i, S.prob ρ θ i = 1 := by
      intro θ i
      have h2 := sum_re_trace_effect P (ρ θ i)
      rw [(hρ θ i).2, Complex.one_re] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h0 : trace (P.effect x * ρ θ i) = 0
      · show dec θ x i * (trace (P.effect x * ρ θ i)).re = _
        rw [h0, Complex.zero_re, mul_zero]
      · have hex : ∃ i, trace (P.effect x * ρ θ i) ≠ 0 := ⟨i, h0⟩
        have hg : g θ x = i := by
          simp only [g, hex, ↓reduceDIte]
          by_contra hne
          exact hex.choose_spec ((mul_eq_zero.mp (hP θ x _ i hne)).resolve_right h0)
        simp [S, dec, hg]
    exact ⟨X, X, ι, inferInstance, inferInstance, inferInstance, inferInstance, S.toQC,
      fun θ i => ⟨by rw [S.probA_toQC, hprob], by rw [S.probB_toQC, hprob]⟩⟩

end Perfect

/-! ### Classical broadcasting is quantum broadcasting -/

section Embedding

variable {ι Θ I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]
variable {A X E : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype E]

/-- The Stinespring isometry of a qc instrument: `|i⟩ ↦ Σ_{x,e} K_{x,e}|i⟩ ⊗ |x⟩ ⊗ |x, e⟩`;
the classical outcome is copied to Bob and to the environment. -/
def qcIso (K : FiniteKrausInstrument ι A X E) : Matrix ((A × X) × (X × E)) ι ℂ :=
  of fun p i => if p.1.2 = p.2.1 then K.operator p.2.1 p.2.2 p.1.1 i else 0

omit [DecidableEq A] in
theorem qcIso_isometry (K : FiniteKrausInstrument ι A X E) : IsIsometry (qcIso K) := by
  have h := K.normalized
  unfold IsIsometry
  rw [← h]
  ext i j
  simp [qcIso, Matrix.mul_apply, Matrix.sum_apply, conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq A] in
theorem channelOf_qcIso (K : FiniteKrausInstrument ι A X E) (ρ : Matrix ι ι ℂ) :
    channelOf (qcIso K) ρ = ∑ x, K.branch x ρ ⊗ₖ single x x 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [qcIso, Matrix.mul_apply, Matrix.sum_apply, conjTranspose_apply, Fintype.sum_prod_type,
    FiniteKrausInstrument.branch, single_apply]
  by_cases hb : b' = b
  · subst hb
    simp
  · have : ∀ c : X, ¬ (c = b ∧ c = b') := fun c h => hb (h.2.symm.trans h.1)
    simp [hb, this]

/-- **qc broadcasting as quantum broadcasting**: Bob's register carries the classical outcome,
and he reads it with the diagonal POVM of his decoder. -/
noncomputable def QCStrategy.toQ (S : QCStrategy ι A X E Θ I) : QStrategy ι A X (X × E) Θ I where
  iso := qcIso S.inst
  isometry := qcIso_isometry S.inst
  alice := S.alice
  bob θ := diagPOVM (S.bob θ) (S.bob_stoch θ)

theorem QCStrategy.probA_toQ (S : QCStrategy ι A X E Θ I) (ρ : Θ → I → Matrix ι ι ℂ) :
    S.toQ.probA ρ = S.probA ρ := by
  funext θ i
  simp only [QStrategy.probA, QCStrategy.probA, QCStrategy.toQ, channelOf_qcIso, map_sum,
    ptraceB_kronecker, trace_single_eq_same, one_smul, FiniteKrausInstrument.channel,
    LinearMap.sum_apply]

theorem QCStrategy.probB_toQ (S : QCStrategy ι A X E Θ I) (ρ : Θ → I → Matrix ι ι ℂ) :
    S.toQ.probB ρ = S.probB ρ := by
  funext θ i
  simp only [QStrategy.probB, QCStrategy.probB, QCStrategy.toQ, channelOf_qcIso, map_sum,
    ptraceA_kronecker, diagPOVM, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
    trace_diagonal_mul_single, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, Complex.re_ofReal_mul]

end Embedding

/-! ### Two post-information labels: quantum broadcasting is no better -/

section Cross

variable {ι Θ I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]
variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E]

theorem sum_kron {J m n p q : Type*} [Fintype J] (f : J → Matrix m n ℂ) (Y : Matrix p q ℂ) :
    (∑ j, f j) ⊗ₖ Y = ∑ j, f j ⊗ₖ Y := by
  ext a b
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

theorem kron_sum {J m n p q : Type*} [Fintype J] (X : Matrix m n ℂ) (f : J → Matrix p q ℂ) :
    X ⊗ₖ (∑ j, f j) = ∑ j, X ⊗ₖ f j := by
  ext a b
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- Alice's and Bob's measurements pulled back through the broadcasting isometry, as one
POVM on the input: `F† (P_j ⊗ Q_k ⊗ 1) F`. -/
noncomputable def jointPOVM {J K : Type} [Fintype J] [Fintype K] (F : Matrix ((A × B) × E) ι ℂ)
    (hF : IsIsometry F) (P : FinitePOVM A J) (Q : FinitePOVM B K) : FinitePOVM ι (J × K) where
  effect jk := Fᴴ * ((P.effect jk.1 ⊗ₖ Q.effect jk.2) ⊗ₖ (1 : Matrix E E ℂ)) * F
  positive jk := (((P.positive jk.1).kronecker (Q.positive jk.2)).kronecker
    PosSemidef.one).conjTranspose_mul_mul_same F
  normalized := by
    have h : ∑ jk : J × K, Fᴴ * ((P.effect jk.1 ⊗ₖ Q.effect jk.2) ⊗ₖ (1 : Matrix E E ℂ)) * F =
        Fᴴ * (((∑ j, P.effect j) ⊗ₖ (∑ k, Q.effect k)) ⊗ₖ (1 : Matrix E E ℂ)) * F := by
      simp only [sum_kron, kron_sum, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [h, P.normalized, Q.normalized, one_kronecker_one, one_kronecker_one, Matrix.mul_one]
    exact hF

omit [DecidableEq ι] [DecidableEq A] in
/-- Heisenberg picture of Alice's reduced output. -/
theorem trace_mul_ptraceB_channelOf (F : Matrix ((A × B) × E) ι ℂ) (P : Matrix A A ℂ)
    (ρ : Matrix ι ι ℂ) :
    trace (P * ptraceB A B (channelOf F ρ)) =
      trace (Fᴴ * ((P ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix E E ℂ)) * F * ρ) := by
  rw [channelOf_apply, trace_mul_ptraceB, trace_mul_ptraceB, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq B] in
/-- Heisenberg picture of Bob's reduced output. -/
theorem trace_mul_ptraceA_channelOf (F : Matrix ((A × B) × E) ι ℂ) (Q : Matrix B B ℂ)
    (ρ : Matrix ι ι ℂ) :
    trace (Q * ptraceA A B (channelOf F ρ)) =
      trace (Fᴴ * (((1 : Matrix A A ℂ) ⊗ₖ Q) ⊗ₖ (1 : Matrix E E ℂ)) * F * ρ) := by
  rw [channelOf_apply, trace_mul_ptraceA, trace_mul_ptraceB, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

variable [DecidableEq I]

/-- The cross strategy: measure Alice's `θa` POVM and Bob's `θb` POVM jointly on the
broadcast output (pulled back to the input), copy both outcomes to both recipients, and after
`θ` decode Alice's component when `sel θ` holds and Bob's otherwise. -/
noncomputable def QStrategy.cross (S : QStrategy ι A B E Θ I) (θa θb : Θ) (sel : Θ → Prop)
    [DecidablePred sel] : PostInfo ι (I × I) Θ I where
  povm := jointPOVM S.iso S.isometry (S.alice θa) (S.bob θb)
  dec θ jk i := if (if sel θ then jk.1 else jk.2) = i then 1 else 0
  dec_stoch θ := ⟨fun _ _ => ite_nonneg zero_le_one le_rfl, fun _ => by simp⟩

theorem QStrategy.prob_cross (S : QStrategy ι A B E Θ I) (θa θb : Θ) (sel : Θ → Prop)
    [DecidablePred sel] (ρ : Θ → I → Matrix ι ι ℂ) (θ : Θ) (i : I) :
    (S.cross θa θb sel).prob ρ θ i =
      if sel θ then
        (trace ((S.alice θa).effect i * ptraceB A B (channelOf S.iso (ρ θ i)))).re
      else (trace ((S.bob θb).effect i * ptraceA A B (channelOf S.iso (ρ θ i)))).re := by
  rw [trace_mul_ptraceB_channelOf, trace_mul_ptraceA_channelOf]
  simp only [PostInfo.prob, QStrategy.cross, jointPOVM, Fintype.sum_prod_type]
  split_ifs with h
  · simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum,
      ← sum_kron, ← kron_sum, (S.bob θb).normalized]
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum,
      ← sum_kron, ← sum_kron, (S.alice θa).normalized]

/-- The two cross strategies for `Θ = {θ₀, θ₁}`. -/
theorem QStrategy.prob_cross_cover (S : QStrategy ι A B E Θ I) {θ₀ θ₁ : Θ}
    (hΘ : ∀ θ, θ = θ₀ ∨ θ = θ₁) [DecidableEq Θ] (ρ : Θ → I → Matrix ι ι ℂ) (θ : Θ) (i : I) :
    (S.cross θ₀ θ₁ (· = θ₀)).prob ρ θ i =
        (if θ = θ₀ then S.probA ρ θ i else S.probB ρ θ i) ∧
      (S.cross θ₁ θ₀ (· ≠ θ₀)).prob ρ θ i =
        (if θ = θ₀ then S.probB ρ θ i else S.probA ρ θ i) := by
  rw [S.prob_cross, S.prob_cross]
  by_cases h : θ = θ₀
  · subst h; simp [QStrategy.probA, QStrategy.probB]
  · have h1 : θ = θ₁ := (hΘ θ).resolve_left h
    subst h1
    simp [h, QStrategy.probA, QStrategy.probB]

variable [Fintype Θ]

/-- **Two labels** (`Prop:classical-broadcasting-equal-2`, the transformation): for
`Θ ⊆ {θ₀, θ₁}`, one of the two cross strategies scores at least `min(S_A, S_B)`. Their
scores add up to `S_A + S_B`. -/
theorem QStrategy.exists_postInfo_ge (S : QStrategy ι A B E Θ I) {θ₀ θ₁ : Θ}
    (hΘ : ∀ θ, θ = θ₀ ∨ θ = θ₁) (p : Θ → I → ℝ) (ρ : Θ → I → Matrix ι ι ℂ) :
    ∃ T : PostInfo ι (I × I) Θ I,
      min (score p (S.probA ρ)) (score p (S.probB ρ)) ≤ score p (T.prob ρ) := by
  classical
  set T₁ := S.cross θ₀ θ₁ (· = θ₀)
  set T₂ := S.cross θ₁ θ₀ (· ≠ θ₀)
  have hsum : score p (T₁.prob ρ) + score p (T₂.prob ρ) =
      score p (S.probA ρ) + score p (S.probB ρ) := by
    simp only [score, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨h1, h2⟩ := S.prob_cross_cover hΘ ρ θ i
    rw [h1, h2]
    split_ifs <;> ring
  have hA := min_le_left (score p (S.probA ρ)) (score p (S.probB ρ))
  have hB := min_le_right (score p (S.probA ρ)) (score p (S.probB ρ))
  by_cases h : score p (T₂.prob ρ) ≤ score p (T₁.prob ρ)
  · exact ⟨T₁, by linarith⟩
  · exact ⟨T₂, by linarith⟩

end Cross

/-! ### Value equalities -/

section Equalities

variable {ι Θ I : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ] [Fintype I]

/-- At most two labels: `Θ` is empty or covered by two elements. -/
theorem isEmpty_or_cover_of_card_le_two (h : Fintype.card Θ ≤ 2) :
    IsEmpty Θ ∨ ∃ θ₀ θ₁ : Θ, ∀ θ, θ = θ₀ ∨ θ = θ₁ := by
  classical
  rcases isEmpty_or_nonempty Θ with h0 | hne
  · exact Or.inl h0
  obtain ⟨θ₀⟩ := hne
  right
  by_cases hall : ∀ θ, θ = θ₀
  · exact ⟨θ₀, θ₀, fun θ => Or.inl (hall θ)⟩
  push Not at hall
  obtain ⟨θ₁, h₁⟩ := hall
  refine ⟨θ₀, θ₁, fun θ => ?_⟩
  by_contra hc
  push Not at hc
  have h3 : ({θ, θ₀, θ₁} : Finset Θ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hc.1, hc.2]), Finset.card_pair (Ne.symm h₁)]
  have := Finset.card_le_univ ({θ, θ₀, θ₁} : Finset Θ)
  omega

/-- The trivial one-outcome POVM. -/
def trivialPOVM : FinitePOVM ι Unit := ⟨fun _ => 1, fun _ => PosSemidef.one, by simp⟩

/-- With no labels every strategy scores zero. -/
theorem score_of_isEmpty [IsEmpty Θ] (p P : Θ → I → ℝ) : score p P = 0 := by
  simp [score]

/-- The trivial post-information strategy when there are no labels. -/
def emptyPostInfo [IsEmpty Θ] : PostInfo ι Unit Θ I :=
  ⟨trivialPOVM, fun θ => isEmptyElim θ, fun θ => isEmptyElim θ⟩

/-- **Quantum broadcasting is no better than classical broadcasting with at most two labels**
(`Prop:classical-broadcasting-equal-2`), for every finite ensemble, every joint prior and every
input dimension. -/
theorem bcValue_eq_cbcValue (hΘ : Fintype.card Θ ≤ 2) (p : Θ → I → ℝ)
    (ρ : Θ → I → Matrix ι ι ℂ) : bcValue p ρ = cbcValue p ρ := by
  classical
  refine sSup_eq_of_dominate ?_ ?_
  · rintro s ⟨A, B, E, _, _, _, _, _, _, S, rfl⟩
    rcases isEmpty_or_cover_of_card_le_two hΘ with hE | ⟨θ₀, θ₁, hcov⟩
    · refine ⟨_, ⟨Unit, Unit, ι, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, (emptyPostInfo (ι := ι) (I := I)).toQC, rfl⟩, ?_⟩
      simp [score_of_isEmpty]
    · obtain ⟨T, hT⟩ := S.exists_postInfo_ge hcov p ρ
      refine ⟨_, ⟨I × I, I × I, ι, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, T.toQC, rfl⟩, ?_⟩
      rwa [T.probA_toQC, T.probB_toQC, min_self]
  · rintro t ⟨A, X, E, _, _, _, _, _, S, rfl⟩
    exact ⟨_, ⟨A, X, X × E, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, S.toQ, rfl⟩, by rw [S.probA_toQ, S.probB_toQ]⟩

/-- With at most two labels, quantum broadcasting equals post-information discrimination. -/
theorem bcValue_eq_piValue (hΘ : Fintype.card Θ ≤ 2) (p : Θ → I → ℝ)
    (ρ : Θ → I → Matrix ι ι ℂ) : bcValue p ρ = piValue p ρ := by
  rw [bcValue_eq_cbcValue hΘ, cbcValue_eq_piValue]

omit [Fintype Θ] in
/-- Perfect classical broadcasting is perfect quantum broadcasting. -/
theorem ClassicallyBroadcastable.broadcastable {ρ : Θ → I → Matrix ι ι ℂ}
    (h : ClassicallyBroadcastable ρ) : Broadcastable ρ := by
  classical
  obtain ⟨A, X, E, _, _, _, _, S, hS⟩ := h
  exact ⟨A, X, X × E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, S.toQ, fun θ i => by rw [S.probA_toQ, S.probB_toQ]; exact hS θ i⟩

/-- **Perfect broadcasting with at most two labels**: quantum and classical orthogonality
broadcasting are equally powerful (the perfect case of `Prop:classical-broadcasting-equal-2`,
without passing through suprema). -/
theorem broadcastable_iff_classically (hΘ : Fintype.card Θ ≤ 2) (ρ : Θ → I → Matrix ι ι ℂ) :
    Broadcastable ρ ↔ ClassicallyBroadcastable ρ := by
  classical
  refine ⟨fun h => ?_, ClassicallyBroadcastable.broadcastable⟩
  obtain ⟨A, B, E, _, _, _, _, _, _, S, hS⟩ := h
  rcases isEmpty_or_cover_of_card_le_two hΘ with hE | ⟨θ₀, θ₁, hcov⟩
  · exact ⟨Unit, Unit, ι, inferInstance, inferInstance, inferInstance, inferInstance,
      (emptyPostInfo (ι := ι) (I := I)).toQC, fun θ => isEmptyElim θ⟩
  · set T := S.cross θ₀ θ₁ (· = θ₀)
    have hT : ∀ θ i, T.prob ρ θ i = 1 := fun θ i => by
      rw [(S.prob_cross_cover hcov ρ θ i).1]
      split_ifs
      · exact (hS θ i).1
      · exact (hS θ i).2
    exact ⟨I × I, I × I, ι, inferInstance, inferInstance, inferInstance, inferInstance, T.toQC,
      fun θ i => ⟨by rw [T.probA_toQC, hT], by rw [T.probB_toQC, hT]⟩⟩

end Equalities

/-! ### Pure inputs with product outputs -/

section Product

variable {ι A B E : Type} [Fintype ι] [Fintype A] [Fintype B] [Fintype E]

/-- The product vector `u ⊗ v` on `A × B`. -/
def prod2 {A' B' : Type} (u : A' → ℂ) (v : B' → ℂ) : A' × B' → ℂ := fun p => u p.1 * v p.2

omit [Fintype ι] [Fintype A] [Fintype B] in
theorem kron_mulVec_prod2 {C D : Type} [Fintype C] [Fintype D] (P : Matrix A C ℂ)
    (Q : Matrix B D ℂ) (u : C → ℂ) (v : D → ℂ) :
    (P ⊗ₖ Q) *ᵥ prod2 u v = prod2 (P *ᵥ u) (Q *ᵥ v) := by
  funext p
  simp only [prod2, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype ι] in
theorem star_prod2_dot (u u' : A → ℂ) (v v' : B → ℂ) :
    star (prod2 u v) ⬝ᵥ prod2 u' v' = (star u ⬝ᵥ u') * (star v ⬝ᵥ v') := by
  simp only [prod2, dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The product vector `a ⊗ b ⊗ c` on `(A × B) × E`. -/
def prodVec (a : A → ℂ) (b : B → ℂ) (c : E → ℂ) : (A × B) × E → ℂ :=
  fun p => a p.1.1 * b p.1.2 * c p.2

omit [Fintype ι] in
theorem kron_mulVec_prodVec (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (R : Matrix E E ℂ)
    (a : A → ℂ) (b : B → ℂ) (c : E → ℂ) :
    ((P ⊗ₖ Q) ⊗ₖ R) *ᵥ prodVec a b c = prodVec (P *ᵥ a) (Q *ᵥ b) (R *ᵥ c) := by
  show ((P ⊗ₖ Q) ⊗ₖ R) *ᵥ prod2 (prod2 a b) c = prod2 (prod2 _ _) _
  rw [kron_mulVec_prod2, kron_mulVec_prod2]

omit [Fintype ι] in
theorem star_prodVec_dot (a a' : A → ℂ) (b b' : B → ℂ) (c c' : E → ℂ) :
    star (prodVec a b c) ⬝ᵥ prodVec a' b' c' =
      (star a ⬝ᵥ a') * (star b ⬝ᵥ b') * (star c ⬝ᵥ c') := by
  show star (prod2 (prod2 a b) c) ⬝ᵥ prod2 (prod2 a' b') c' = _
  rw [star_prod2_dot, star_prod2_dot]

theorem trace_mul_pureState_eq (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    trace (M * pureState v) = star v ⬝ᵥ (M *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [DecidableEq A] in
/-- Alice's Born probability for a pure input whose broadcast image is `a ⊗ b ⊗ c`. -/
theorem trace_mul_ptraceB_channelOf_prod (F : Matrix ((A × B) × E) ι ℂ) (P : Matrix A A ℂ)
    {ψ : ι → ℂ} {a : A → ℂ} {b : B → ℂ} {c : E → ℂ} (h : F *ᵥ ψ = prodVec a b c) :
    trace (P * ptraceB A B (channelOf F (pureState ψ))) =
      (star a ⬝ᵥ (P *ᵥ a)) * (star b ⬝ᵥ b) * (star c ⬝ᵥ c) := by
  rw [trace_mul_ptraceB_channelOf, trace_mul_pureState_eq, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, ← star_mulVec, h, kron_mulVec_prodVec, star_prodVec_dot, one_mulVec,
    one_mulVec]

omit [DecidableEq B] in
/-- Bob's Born probability for a pure input whose broadcast image is `a ⊗ b ⊗ c`. -/
theorem trace_mul_ptraceA_channelOf_prod (F : Matrix ((A × B) × E) ι ℂ) (Q : Matrix B B ℂ)
    {ψ : ι → ℂ} {a : A → ℂ} {b : B → ℂ} {c : E → ℂ} (h : F *ᵥ ψ = prodVec a b c) :
    trace (Q * ptraceA A B (channelOf F (pureState ψ))) =
      (star a ⬝ᵥ a) * (star b ⬝ᵥ (Q *ᵥ b)) * (star c ⬝ᵥ c) := by
  rw [trace_mul_ptraceA_channelOf, trace_mul_pureState_eq, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, ← star_mulVec, h, kron_mulVec_prodVec, star_prodVec_dot, one_mulVec,
    one_mulVec]

end Product

end NLQC.Core.Broadcast
