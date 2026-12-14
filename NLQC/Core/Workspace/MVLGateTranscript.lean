module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Function
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section

/-!
# Adaptive gate/measurement programs and their transcripts
-/

namespace NLQC.Core.MVLGate

open Matrix

/-- **One recorded step** on `q` wires: a gate with label `g ∈ Fin 4` on the wires `i, j`, or a
measurement of wire `i` with outcome `b`. -/
inductive Step (q : ℕ) : Type
  | gate (g : Fin 4) (i j : Fin q)
  | meas (i : Fin q) (b : Bool)
  deriving DecidableEq

variable {q : ℕ}

/-- The number of gates in a transcript. -/
def gateCount : List (Step q) → ℕ
  | [] => 0
  | .gate _ _ _ :: t => gateCount t + 1
  | .meas _ _ :: t => gateCount t

/-- The number of measurements in a transcript. -/
def measCount : List (Step q) → ℕ
  | [] => 0
  | .gate _ _ _ :: t => measCount t
  | .meas _ _ :: t => measCount t + 1

/-- **An adaptive program**: halt, apply a gate and continue, or measure a wire and continue with
the subprogram selected by the outcome. -/
inductive Program (q : ℕ) : Type
  | halt
  | gate (g : Fin 4) (i j : Fin q) (next : Program q)
  | meas (i : Fin q) (next : Bool → Program q)

/-- Prepending a step, as an embedding. -/
def consEmb (s : Step q) : List (Step q) ↪ List (Step q) :=
  ⟨List.cons s, List.cons_injective⟩

theorem disjoint_map_consEmb_meas (i : Fin q) (S T : Finset (List (Step q))) :
    Disjoint (S.map (consEmb (.meas i false))) (T.map (consEmb (.meas i true))) := by
  refine Finset.disjoint_left.2 fun t h1 h2 => ?_
  simp only [Finset.mem_map, consEmb, Function.Embedding.coeFn_mk] at h1 h2
  obtain ⟨a, -, rfl⟩ := h1
  obtain ⟨b, -, hb⟩ := h2
  simp at hb

/-- **The transcripts** of a program: the step lists of its branches. -/
def Program.paths : Program q → Finset (List (Step q))
  | .halt => {[]}
  | .gate g i j next => next.paths.map (consEmb (.gate g i j))
  | .meas i next => ((next false).paths.map (consEmb (.meas i false))).disjUnion
      ((next true).paths.map (consEmb (.meas i true)))
      (disjoint_map_consEmb_meas i _ _)

/-- Every branch has at most `G` gates and `M` measurements. -/
def Program.Bounded (p : Program q) (G M : ℕ) : Prop :=
  ∀ t ∈ p.paths, gateCount t ≤ G ∧ measCount t ≤ M

/-! ### Counting transcripts -/

/-- All one-step extensions of `S` by a gate. -/
def gateExt (S : Finset (List (Step q))) : Finset (List (Step q)) :=
  (Finset.univ : Finset (Fin 4 × Fin q × Fin q)).biUnion fun s =>
    S.map (consEmb (.gate s.1 s.2.1 s.2.2))

/-- All one-step extensions of `S` by a measurement record. -/
def measExt (S : Finset (List (Step q))) : Finset (List (Step q)) :=
  (Finset.univ : Finset (Fin q × Bool)).biUnion fun s => S.map (consEmb (.meas s.1 s.2))

/-- **All transcripts** with at most `G` gates and at most `M` measurements. -/
def boundedTranscripts (q : ℕ) : ℕ → ℕ → Finset (List (Step q))
  | 0, 0 => {[]}
  | G + 1, 0 => insert [] (gateExt (boundedTranscripts q G 0))
  | 0, M + 1 => insert [] (measExt (boundedTranscripts q 0 M))
  | G + 1, M + 1 => insert []
      (gateExt (boundedTranscripts q G (M + 1)) ∪ measExt (boundedTranscripts q (G + 1) M))

theorem mem_gateExt {S : Finset (List (Step q))} {t : List (Step q)} :
    t ∈ gateExt S ↔ ∃ g i j t', t' ∈ S ∧ t = .gate g i j :: t' := by
  simp only [gateExt, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, consEmb,
    Function.Embedding.coeFn_mk, Prod.exists]
  constructor
  · rintro ⟨g, i, j, t', h, rfl⟩
    exact ⟨g, i, j, t', h, rfl⟩
  · rintro ⟨g, i, j, t', h, rfl⟩
    exact ⟨g, i, j, t', h, rfl⟩

theorem mem_measExt {S : Finset (List (Step q))} {t : List (Step q)} :
    t ∈ measExt S ↔ ∃ i b t', t' ∈ S ∧ t = .meas i b :: t' := by
  simp only [measExt, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, consEmb,
    Function.Embedding.coeFn_mk, Prod.exists]
  constructor
  · rintro ⟨i, b, t', h, rfl⟩
    exact ⟨i, b, t', h, rfl⟩
  · rintro ⟨i, b, t', h, rfl⟩
    exact ⟨i, b, t', h, rfl⟩

theorem nil_mem_boundedTranscripts (G M : ℕ) : ([] : List (Step q)) ∈ boundedTranscripts q G M := by
  rcases G with _ | G <;> rcases M with _ | M <;> simp [boundedTranscripts]

theorem gate_cons_mem_boundedTranscripts {g : Fin 4} {i j : Fin q} {t : List (Step q)}
    {G M : ℕ} : Step.gate g i j :: t ∈ boundedTranscripts q G M ↔
      ∃ G', G = G' + 1 ∧ t ∈ boundedTranscripts q G' M := by
  rcases G with _ | G <;> rcases M with _ | M <;>
    simp [boundedTranscripts, mem_gateExt, mem_measExt]

theorem meas_cons_mem_boundedTranscripts {i : Fin q} {b : Bool} {t : List (Step q)}
    {G M : ℕ} : Step.meas i b :: t ∈ boundedTranscripts q G M ↔
      ∃ M', M = M' + 1 ∧ t ∈ boundedTranscripts q G M' := by
  rcases G with _ | G <;> rcases M with _ | M <;>
    simp [boundedTranscripts, mem_gateExt, mem_measExt]

/-- **Membership**: exactly the transcripts with at most `G` gates and `M` measurements. -/
theorem mem_boundedTranscripts {t : List (Step q)} {G M : ℕ} :
    t ∈ boundedTranscripts q G M ↔ gateCount t ≤ G ∧ measCount t ≤ M := by
  induction t generalizing G M with
  | nil => simp [nil_mem_boundedTranscripts, gateCount, measCount]
  | cons s t ih =>
    cases s with
    | gate g i j =>
      rw [gate_cons_mem_boundedTranscripts]
      simp only [gateCount, measCount]
      constructor
      · rintro ⟨G', rfl, h⟩
        have := ih.1 h
        omega
      · rintro ⟨h1, h2⟩
        exact ⟨G - 1, by omega, ih.2 ⟨by omega, h2⟩⟩
    | meas i b =>
      rw [meas_cons_mem_boundedTranscripts]
      simp only [gateCount, measCount]
      constructor
      · rintro ⟨M', rfl, h⟩
        have := ih.1 h
        omega
      · rintro ⟨h1, h2⟩
        exact ⟨M - 1, by omega, ih.2 ⟨h1, by omega⟩⟩

theorem card_gateExt_le (S : Finset (List (Step q))) :
    (gateExt S).card ≤ 4 * q * q * S.card := by
  refine (Finset.card_biUnion_le).trans ?_
  simp [Finset.card_map, Finset.card_univ]
  ring_nf
  rfl

theorem card_measExt_le (S : Finset (List (Step q))) :
    (measExt S).card ≤ 2 * q * S.card := by
  refine (Finset.card_biUnion_le).trans ?_
  simp [Finset.card_map, Finset.card_univ]
  ring_nf
  rfl

/-- **The counting bound** `|T(G, M)| ≤ a^G b^M` for `a ≥ max(16 q², 4)`, `b ≥ max(4q, 2)`. -/
theorem card_boundedTranscripts_le_pow {a b : ℕ} (ha : 16 * q * q ≤ a) (ha4 : 4 ≤ a)
    (hb : 4 * q ≤ b) (hb2 : 2 ≤ b) (G M : ℕ) :
    (boundedTranscripts q G M).card ≤ a ^ G * b ^ M := by
  induction G generalizing M with
  | zero =>
    induction M with
    | zero => simp [boundedTranscripts]
    | succ M ihM =>
      simp only [boundedTranscripts]
      refine (Finset.card_insert_le _ _).trans ?_
      have h1 := card_measExt_le (boundedTranscripts q 0 M)
      have h2 : 2 ≤ b ^ (M + 1) := le_trans hb2 (Nat.le_self_pow (by omega) b)
      have h3 : 2 * q * (boundedTranscripts q 0 M).card * 2 ≤ b ^ (M + 1) := by
        calc 2 * q * (boundedTranscripts q 0 M).card * 2
            = (4 * q) * (boundedTranscripts q 0 M).card := by ring
          _ ≤ b * b ^ M := by
            simp only [pow_zero, one_mul] at ihM
            exact Nat.mul_le_mul hb ihM
          _ = b ^ (M + 1) := by ring
      simp only [pow_zero, one_mul]
      omega
  | succ G ihG =>
    rcases M with _ | M
    · simp only [boundedTranscripts]
      refine (Finset.card_insert_le _ _).trans ?_
      have h1 := card_gateExt_le (boundedTranscripts q G 0)
      have hG := ihG 0
      simp only [pow_zero, mul_one] at hG ⊢
      have h2 : 4 ≤ a ^ (G + 1) := le_trans ha4 (Nat.le_self_pow (by omega) a)
      have h3 : 4 * q * q * (boundedTranscripts q G 0).card * 4 ≤ a ^ (G + 1) := by
        calc 4 * q * q * (boundedTranscripts q G 0).card * 4
            = (16 * q * q) * (boundedTranscripts q G 0).card := by ring
          _ ≤ a * a ^ G := Nat.mul_le_mul ha hG
          _ = a ^ (G + 1) := by ring
      omega
    · simp only [boundedTranscripts]
      refine (Finset.card_insert_le _ _).trans ?_
      have hu := Finset.card_union_le (gateExt (boundedTranscripts q G (M + 1)))
        (measExt (boundedTranscripts q (G + 1) M))
      have h1 := card_gateExt_le (boundedTranscripts q G (M + 1))
      have h2 := card_measExt_le (boundedTranscripts q (G + 1) M)
      have hG := ihG (M + 1)
      have hM : (boundedTranscripts q (G + 1) M).card ≤ a ^ (G + 1) * b ^ M := by
        clear hu h1 h2 hG
        induction M with
        | zero =>
          simp only [boundedTranscripts, pow_zero, mul_one]
          refine (Finset.card_insert_le _ _).trans ?_
          have h1 := card_gateExt_le (boundedTranscripts q G 0)
          have hG := ihG 0
          simp only [pow_zero, mul_one] at hG
          have h2 : 4 ≤ a ^ (G + 1) := le_trans ha4 (Nat.le_self_pow (by omega) a)
          have h3 : 4 * q * q * (boundedTranscripts q G 0).card * 4 ≤ a ^ (G + 1) := by
            calc 4 * q * q * (boundedTranscripts q G 0).card * 4
                = (16 * q * q) * (boundedTranscripts q G 0).card := by ring
              _ ≤ a * a ^ G := Nat.mul_le_mul ha hG
              _ = a ^ (G + 1) := by ring
          omega
        | succ M ihM =>
          simp only [boundedTranscripts]
          refine (Finset.card_insert_le _ _).trans ?_
          have hu := Finset.card_union_le (gateExt (boundedTranscripts q G (M + 1)))
            (measExt (boundedTranscripts q (G + 1) M))
          have h1 := card_gateExt_le (boundedTranscripts q G (M + 1))
          have h2 := card_measExt_le (boundedTranscripts q (G + 1) M)
          have hG := ihG (M + 1)
          set X := a ^ (G + 1) * b ^ (M + 1)
          have hX : 4 ≤ X := le_trans (le_trans ha4 (Nat.le_self_pow (by omega) a))
            (Nat.le_mul_of_pos_right _ (by positivity))
          have e1 : 4 * q * q * (boundedTranscripts q G (M + 1)).card * 4 ≤ X := by
            calc 4 * q * q * (boundedTranscripts q G (M + 1)).card * 4
                = (16 * q * q) * (boundedTranscripts q G (M + 1)).card := by ring
              _ ≤ a * (a ^ G * b ^ (M + 1)) := Nat.mul_le_mul ha hG
              _ = X := by ring
          have e2 : 2 * q * (boundedTranscripts q (G + 1) M).card * 2 ≤ X := by
            calc 2 * q * (boundedTranscripts q (G + 1) M).card * 2
                = (4 * q) * (boundedTranscripts q (G + 1) M).card := by ring
              _ ≤ b * (a ^ (G + 1) * b ^ M) := Nat.mul_le_mul hb ihM
              _ = X := by ring
          omega
      set X := a ^ (G + 1) * b ^ (M + 1)
      have hX : 4 ≤ X := le_trans (le_trans ha4 (Nat.le_self_pow (by omega) a))
        (Nat.le_mul_of_pos_right _ (by positivity))
      have e1 : 4 * q * q * (boundedTranscripts q G (M + 1)).card * 4 ≤ X := by
        calc 4 * q * q * (boundedTranscripts q G (M + 1)).card * 4
            = (16 * q * q) * (boundedTranscripts q G (M + 1)).card := by ring
          _ ≤ a * (a ^ G * b ^ (M + 1)) := Nat.mul_le_mul ha hG
          _ = X := by ring
      have e2 : 2 * q * (boundedTranscripts q (G + 1) M).card * 2 ≤ X := by
        calc 2 * q * (boundedTranscripts q (G + 1) M).card * 2
            = (4 * q) * (boundedTranscripts q (G + 1) M).card := by ring
          _ ≤ b * (a ^ (G + 1) * b ^ M) := Nat.mul_le_mul hb hM
          _ = X := by ring
      omega

/-- **The bit budget** `(⌈log₂ q⌉ + 2)(2G + M)` for a transcript with at most `G` gates and `M`
measurements. -/
def transcriptBits (q G M : ℕ) : ℕ := (Nat.clog 2 q + 2) * (2 * G + M)

/-- **All bounded transcripts fit in `transcriptBits` bits.** -/
theorem card_boundedTranscripts_le (q G M : ℕ) :
    (boundedTranscripts q G M).card ≤ 2 ^ transcriptBits q G M := by
  set L := Nat.clog 2 q
  have hq : q ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) q
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h := card_boundedTranscripts_le_pow (q := q) (a := 2 ^ (2 * L + 4)) (b := 2 ^ (L + 2))
    (by
      have : 16 * q * q ≤ 16 * 2 ^ L * 2 ^ L := by
        have := Nat.mul_le_mul hq hq
        nlinarith
      calc 16 * q * q ≤ 16 * 2 ^ L * 2 ^ L := this
        _ = 2 ^ (2 * L + 4) := by ring)
    (by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * L + 4) := Nat.pow_le_pow_right (by norm_num) (by omega))
    (by
      calc 4 * q ≤ 4 * 2 ^ L := by omega
        _ = 2 ^ (L + 2) := by ring)
    (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by norm_num) (by omega))
    G M
  calc (boundedTranscripts q G M).card ≤ (2 ^ (2 * L + 4)) ^ G * (2 ^ (L + 2)) ^ M := h
    _ = 2 ^ transcriptBits q G M := by
      rw [← pow_mul, ← pow_mul, ← pow_add, transcriptBits]
      congr 1
      ring

/-- **An injective encoding** of bounded transcripts into `transcriptBits q G M` bits. -/
theorem exists_injOn_boundedTranscripts (q G M : ℕ) :
    ∃ enc : List (Step q) → Fin (2 ^ transcriptBits q G M),
      Set.InjOn enc (boundedTranscripts q G M : Set (List (Step q))) := by
  have hc : Fintype.card {t // t ∈ boundedTranscripts q G M} ≤
      Fintype.card (Fin (2 ^ transcriptBits q G M)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact card_boundedTranscripts_le q G M
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  classical
  refine ⟨fun t => if h : t ∈ boundedTranscripts q G M then e ⟨t, h⟩
    else e ⟨[], nil_mem_boundedTranscripts G M⟩, ?_⟩
  intro t ht t' ht' h
  simp only [Finset.mem_coe] at ht ht'
  simp only [ht, ht', dite_true] at h
  exact congrArg Subtype.val (e.injective h)

/-- The encoding of transcripts as `transcriptBits q G M`-bit messages. -/
noncomputable def encodeTranscript (q G M : ℕ) : List (Step q) → Fin (2 ^ transcriptBits q G M) :=
  Classical.choose (exists_injOn_boundedTranscripts q G M)

/-- The decoding of messages back to transcripts. -/
noncomputable def decodeTranscript (q G M : ℕ) : Fin (2 ^ transcriptBits q G M) → List (Step q) :=
  Function.invFunOn (encodeTranscript q G M) (boundedTranscripts q G M : Set (List (Step q)))

theorem decode_encodeTranscript {q G M : ℕ} {t : List (Step q)}
    (ht : t ∈ boundedTranscripts q G M) :
    decodeTranscript q G M (encodeTranscript q G M t) = t :=
  (Classical.choose_spec (exists_injOn_boundedTranscripts q G M)).leftInvOn_invFunOn
    (Finset.mem_coe.2 ht)

theorem Program.Bounded.mem_boundedTranscripts {p : Program q} {G M : ℕ} (hp : p.Bounded G M)
    {t : List (Step q)} (ht : t ∈ p.paths) : t ∈ boundedTranscripts q G M :=
  NLQC.Core.MVLGate.mem_boundedTranscripts.2 (hp t ht)

/-- **The printed count is too small for variable-length transcripts**: on one wire with one
measurement there are three transcripts (`[]`, outcome `0`, outcome `1`), more than the
`2 ^ ((log₂ 1 + 1) · 1) = 2` messages of the printed budget. -/
theorem card_boundedTranscripts_one_zero_one : (boundedTranscripts 1 0 1).card = 3 := by
  simp only [boundedTranscripts]
  decide

/-! ### Semantics and Kraus operators -/

/-- **A semantics** of the step labels on a register `ι`: unitary gates and two-outcome
measurement operators. -/
structure Semantics (q : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The unitary of gate `g` on wires `i, j`. -/
  gate : Fin 4 → Fin q → Fin q → Matrix ι ι ℂ
  gate_unitary : ∀ g i j, (gate g i j)ᴴ * gate g i j = 1
  /-- The measurement operator of outcome `b` on wire `i`. -/
  meas : Fin q → Bool → Matrix ι ι ℂ
  meas_complete : ∀ i, (meas i false)ᴴ * meas i false + (meas i true)ᴴ * meas i true = 1

namespace Semantics

variable {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Semantics q ι)

/-- The operator of one step. -/
def stepOp : Step q → Matrix ι ι ℂ
  | .gate g i j => σ.gate g i j
  | .meas i b => σ.meas i b

/-- **The Kraus operator of a transcript**: the product of its steps, the first step acting
first. -/
def kraus : List (Step q) → Matrix ι ι ℂ
  | [] => 1
  | s :: t => kraus t * σ.stepOp s

theorem kraus_nil : σ.kraus [] = 1 := rfl

theorem kraus_cons (s : Step q) (t : List (Step q)) : σ.kraus (s :: t) = σ.kraus t * σ.stepOp s :=
  rfl

/-- **The branches of a program form a complete instrument**: `Σ_t K_t† K_t = 1`. -/
theorem sum_kraus_paths (p : Program q) :
    ∑ t ∈ p.paths, (σ.kraus t)ᴴ * σ.kraus t = 1 := by
  induction p with
  | halt => simp [Program.paths, kraus]
  | gate g i j next ih =>
    rw [Program.paths, Finset.sum_map]
    simp only [consEmb, Function.Embedding.coeFn_mk, kraus_cons, stepOp, conjTranspose_mul]
    have h : ∀ t, (σ.gate g i j)ᴴ * (σ.kraus t)ᴴ * (σ.kraus t * σ.gate g i j) =
        (σ.gate g i j)ᴴ * ((σ.kraus t)ᴴ * σ.kraus t) * σ.gate g i j := fun t => by
      simp only [Matrix.mul_assoc]
    simp only [h, ← Finset.sum_mul, ← Finset.mul_sum, ih, Matrix.mul_one, σ.gate_unitary]
  | meas i next ih =>
    rw [Program.paths, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
    simp only [consEmb, Function.Embedding.coeFn_mk, kraus_cons, stepOp, conjTranspose_mul]
    have h : ∀ b t, (σ.meas i b)ᴴ * (σ.kraus t)ᴴ * (σ.kraus t * σ.meas i b) =
        (σ.meas i b)ᴴ * ((σ.kraus t)ᴴ * σ.kraus t) * σ.meas i b := fun b t => by
      simp only [Matrix.mul_assoc]
    simp only [h, ← Finset.sum_mul, ← Finset.mul_sum, ih, Matrix.mul_one, σ.meas_complete]

end Semantics

end NLQC.Core.MVLGate
