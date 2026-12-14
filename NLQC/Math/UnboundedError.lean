module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fin.Tuple.Basic
public import NLQC.Math.SignRank
public import NLQC.Math.SupportRank
public import NLQC.Math.CeilLog
public import NLQC.Math.Forster

@[expose] public section

/-!
# Unbounded-error communication complexity and the Paturi–Simon theorem
-/

namespace NLQC.Math

open Matrix Finset

/-- **A private-coin randomized protocol tree**: a leaf announces its bit; at `alice p next`
Alice sends `1` with probability `p x`, at `bob q next` Bob sends `1` with probability `q y`. -/
inductive RandProtocol (X Y : Type*) : Type _
  | output (b : Bool) : RandProtocol X Y
  | alice (p : X → ℝ) (next : Bool → RandProtocol X Y) : RandProtocol X Y
  | bob (q : Y → ℝ) (next : Bool → RandProtocol X Y) : RandProtocol X Y

namespace RandProtocol

variable {X Y : Type*}

/-- The communication cost: the depth of the tree. -/
def depth : RandProtocol X Y → ℕ
  | output _ => 0
  | alice _ next => max (depth (next false)) (depth (next true)) + 1
  | bob _ next => max (depth (next false)) (depth (next true)) + 1

/-- Every node probability lies in `[0, 1]`. -/
def Valid : RandProtocol X Y → Prop
  | output _ => True
  | alice p next => (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧ Valid (next false) ∧ Valid (next true)
  | bob q next => (∀ y, 0 ≤ q y ∧ q y ≤ 1) ∧ Valid (next false) ∧ Valid (next true)

/-- The probability that the protocol outputs `1` on `(x, y)`. -/
noncomputable def accept : RandProtocol X Y → X → Y → ℝ
  | output b, _, _ => if b then 1 else 0
  | alice p next, x, y => p x * accept (next true) x y + (1 - p x) * accept (next false) x y
  | bob q next, x, y => q y * accept (next true) x y + (1 - q y) * accept (next false) x y

/-- **Unbounded-error computation**: a valid protocol whose output is correct with probability
strictly larger than `1/2` on every input. -/
def Computes (P : RandProtocol X Y) (f : X → Y → Bool) : Prop :=
  P.Valid ∧ ∀ x y, (f x y = true → 1 / 2 < P.accept x y) ∧ (f x y = false → P.accept x y < 1 / 2)

/-- The matrix `Pr[output 1] - 1/2`. -/
noncomputable def acceptMatrix (P : RandProtocol X Y) : Matrix X Y ℝ :=
  Matrix.of fun x y => P.accept x y - 1 / 2

theorem rank_const_le [Fintype Y] (c : ℝ) : (Matrix.of fun (_ : X) (_ : Y) => c).rank ≤ 1 := by
  have : (Matrix.of fun (_ : X) (_ : Y) => c) =
      Matrix.vecMulVec (fun _ => c) (fun _ => (1 : ℝ)) := by
    ext x y; simp only [Matrix.of_apply, Matrix.vecMulVec_apply, mul_one]
  rw [this]
  exact Matrix.rank_vecMulVec_le _ _

/-- **The rank bound**: a protocol of depth `c` has `rank (Pr[out = 1] - 1/2) ≤ 2^c`. -/
theorem rank_acceptMatrix_le [Fintype X] [Fintype Y] (P : RandProtocol X Y) :
    P.acceptMatrix.rank ≤ 2 ^ P.depth := by
  classical
  induction P with
  | output b =>
    have e : (output b : RandProtocol X Y).acceptMatrix =
        Matrix.of fun _ _ => (if b then (1 : ℝ) else 0) - 1 / 2 := by
      ext x y; simp only [acceptMatrix, accept, Matrix.of_apply]
    rw [e, depth, pow_zero]
    exact rank_const_le _
  | alice p next ih =>
    have e : (alice p next).acceptMatrix = Matrix.diagonal p * (next true).acceptMatrix +
        Matrix.diagonal (fun x => 1 - p x) * (next false).acceptMatrix := by
      ext x y
      simp only [acceptMatrix, accept, Matrix.of_apply, Matrix.add_apply,
        Matrix.diagonal_mul]
      ring
    rw [e, depth, pow_succ]
    refine (rank_add_le _ _).trans ?_
    have h1 := (Matrix.rank_mul_le_right (Matrix.diagonal p) (next true).acceptMatrix).trans
      (ih true)
    have h2 := (Matrix.rank_mul_le_right (Matrix.diagonal fun x => 1 - p x)
      (next false).acceptMatrix).trans (ih false)
    have h3 := Nat.pow_le_pow_right (by norm_num : 0 < 2)
      (le_max_left (next false).depth (next true).depth)
    have h4 := Nat.pow_le_pow_right (by norm_num : 0 < 2)
      (le_max_right (next false).depth (next true).depth)
    omega
  | bob q next ih =>
    have e : (bob q next).acceptMatrix = (next true).acceptMatrix * Matrix.diagonal q +
        (next false).acceptMatrix * Matrix.diagonal (fun y => 1 - q y) := by
      ext x y
      simp only [acceptMatrix, accept, Matrix.of_apply, Matrix.add_apply,
        Matrix.mul_diagonal]
      ring
    rw [e, depth, pow_succ]
    refine (rank_add_le _ _).trans ?_
    have h1 := (Matrix.rank_mul_le_left (next true).acceptMatrix (Matrix.diagonal q)).trans
      (ih true)
    have h2 := (Matrix.rank_mul_le_left (next false).acceptMatrix
      (Matrix.diagonal fun y => 1 - q y)).trans (ih false)
    have h3 := Nat.pow_le_pow_right (by norm_num : 0 < 2)
      (le_max_left (next false).depth (next true).depth)
    have h4 := Nat.pow_le_pow_right (by norm_num : 0 < 2)
      (le_max_right (next false).depth (next true).depth)
    omega

/-- An unbounded-error protocol's matrix `Pr[out = 1] - 1/2` sign-represents `f`. -/
theorem Computes.signRepresents {P : RandProtocol X Y} {f : X → Y → Bool} (h : P.Computes f) :
    SignRepresents f P.acceptMatrix := fun x y =>
  ⟨fun hf => by simp only [acceptMatrix, Matrix.of_apply]; linarith [(h.2 x y).1 hf],
    fun hf => by simp only [acceptMatrix, Matrix.of_apply]; linarith [(h.2 x y).2 hf]⟩

/-- **Paturi–Simon, lower half**: an unbounded-error protocol of depth `c` gives
`signrank(S_f) ≤ 2^c`. -/
theorem Computes.signRank_le [Fintype X] [Fintype Y] {P : RandProtocol X Y} {f : X → Y → Bool}
    (h : P.Computes f) : signRank f ≤ 2 ^ P.depth :=
  (NLQC.Math.signRank_le h.signRepresents).trans P.rank_acceptMatrix_le

/-! ### Sending a random message -/

/-- The probability that the first bit of a message drawn from `μ x` is `b`. -/
def firstBit {k : ℕ} (μ : X → (Fin (k + 1) → Bool) → ℝ) (b : Bool) (x : X) : ℝ :=
  ∑ m : Fin k → Bool, μ x (Fin.cons b m)

/-- The law of the remaining bits given the first bit `b` (zero when `b` has probability 0). -/
noncomputable def restBits {k : ℕ} (μ : X → (Fin (k + 1) → Bool) → ℝ) (b : Bool) :
    X → (Fin k → Bool) → ℝ :=
  fun x m => μ x (Fin.cons b m) / firstBit μ b x

/-- **Alice sends a `k`-bit message** drawn from `μ x`, bit by bit (each bit with its
conditional probability), and the protocol continues with `cont m`. -/
noncomputable def aliceSend : (k : ℕ) → (X → (Fin k → Bool) → ℝ) →
    ((Fin k → Bool) → RandProtocol X Y) → RandProtocol X Y
  | 0, _, cont => cont finZeroElim
  | k + 1, μ, cont => alice (firstBit μ true) fun b =>
      aliceSend k (restBits μ b) fun m => cont (Fin.cons b m)

theorem sum_fin_succ_bool {k : ℕ} (g : (Fin (k + 1) → Bool) → ℝ) :
    ∑ m, g m = ∑ m : Fin k → Bool, g (Fin.cons true m) + ∑ m : Fin k → Bool,
      g (Fin.cons false m) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem depth_aliceSend_le (k : ℕ) (μ : X → (Fin k → Bool) → ℝ)
    (cont : (Fin k → Bool) → RandProtocol X Y) {D : ℕ} (hD : ∀ m, (cont m).depth ≤ D) :
    (aliceSend k μ cont).depth ≤ k + D := by
  induction k generalizing D with
  | zero => simpa [aliceSend] using hD finZeroElim
  | succ k ih =>
    simp only [aliceSend, depth]
    have h0 := ih (restBits μ false) (fun m => cont (Fin.cons false m)) (fun m => hD _)
    have h1 := ih (restBits μ true) (fun m => cont (Fin.cons true m)) (fun m => hD _)
    omega

theorem firstBit_nonneg {k : ℕ} {μ : X → (Fin (k + 1) → Bool) → ℝ} (hμ : ∀ x m, 0 ≤ μ x m)
    (b : Bool) (x : X) : 0 ≤ firstBit μ b x :=
  Finset.sum_nonneg fun _ _ => hμ _ _

theorem firstBit_nonneg_at {k : ℕ} {μ : X → (Fin (k + 1) → Bool) → ℝ} {x : X}
    (hμ : ∀ m, 0 ≤ μ x m) (b : Bool) : 0 ≤ firstBit μ b x :=
  Finset.sum_nonneg fun _ _ => hμ _

theorem firstBit_add {k : ℕ} (μ : X → (Fin (k + 1) → Bool) → ℝ) (x : X) :
    firstBit μ true x + firstBit μ false x = ∑ m, μ x m :=
  (sum_fin_succ_bool (μ x)).symm

theorem valid_aliceSend (k : ℕ) {μ : X → (Fin k → Bool) → ℝ}
    {cont : (Fin k → Bool) → RandProtocol X Y} (hμ : ∀ x m, 0 ≤ μ x m)
    (hμ1 : ∀ x, ∑ m, μ x m ≤ 1) (hc : ∀ m, (cont m).Valid) : (aliceSend k μ cont).Valid := by
  induction k with
  | zero => exact hc finZeroElim
  | succ k ih =>
    have hr : ∀ b, (∀ x m, 0 ≤ restBits μ b x m) ∧ ∀ x, ∑ m, restBits μ b x m ≤ 1 := by
      intro b
      refine ⟨fun x m => div_nonneg (hμ _ _) (firstBit_nonneg hμ b x), fun x => ?_⟩
      simp only [restBits, ← Finset.sum_div]
      exact div_le_one_of_le₀ le_rfl (firstBit_nonneg hμ b x)
    refine ⟨fun x => ⟨firstBit_nonneg hμ true x, ?_⟩, ?_, ?_⟩
    · have := firstBit_add μ x
      have := firstBit_nonneg hμ false x
      linarith [hμ1 x]
    · exact ih (hr false).1 (hr false).2 (fun m => hc _)
    · exact ih (hr true).1 (hr true).2 (fun m => hc _)

/-- **The acceptance probability of a sent message** is the average over the message. -/
theorem accept_aliceSend (k : ℕ) {μ : X → (Fin k → Bool) → ℝ}
    (cont : (Fin k → Bool) → RandProtocol X Y) {x : X} (hμ : ∀ m, 0 ≤ μ x m)
    (hμ1 : ∑ m, μ x m = 1) (y : Y) :
    (aliceSend k μ cont).accept x y = ∑ m, μ x m * (cont m).accept x y := by
  induction k with
  | zero =>
    rw [Fintype.sum_unique] at hμ1 ⊢
    have : (finZeroElim : Fin 0 → Bool) = default := Subsingleton.elim _ _
    simp only [aliceSend, this, hμ1, one_mul]
    exact congrArg (fun m => (cont m).accept x y) (Subsingleton.elim _ _)
  | succ k ih =>
    have hbranch : ∀ b, firstBit μ b x *
        (aliceSend k (restBits μ b) fun m => cont (Fin.cons b m)).accept x y =
          ∑ m : Fin k → Bool, μ x (Fin.cons b m) * (cont (Fin.cons b m)).accept x y := by
      intro b
      rcases (firstBit_nonneg_at hμ b).eq_or_lt with h0 | hpos
      · have hz : ∀ m, μ x (Fin.cons b m) = 0 := fun m =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => hμ _)).mp h0.symm m (Finset.mem_univ _)
        simp [← h0, hz]
      · rw [ih (fun m => cont (Fin.cons b m)) (fun m => div_nonneg (hμ _) hpos.le)
          (by simp only [restBits, ← Finset.sum_div]; exact div_self hpos.ne'), Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [restBits]
        field_simp
    have h1 : 1 - firstBit μ true x = firstBit μ false x := by
      have := firstBit_add μ x; linarith
    simp only [aliceSend, accept]
    rw [h1, hbranch true, hbranch false, sum_fin_succ_bool]

/-- Bob's randomized output bit: `1` with probability `q y`. -/
def bobOutput (q : Y → ℝ) : RandProtocol X Y := bob q fun b => output b

theorem accept_bobOutput (q : Y → ℝ) (x : X) (y : Y) :
    (bobOutput q : RandProtocol X Y).accept x y = q y := by
  simp [bobOutput, accept]

theorem depth_bobOutput (q : Y → ℝ) : (bobOutput q : RandProtocol X Y).depth = 1 := by
  simp [bobOutput, depth]

/-! ### The Paturi–Simon protocol -/

/-- Reindexing a sum along an embedding (terms off the range vanish). -/
theorem sum_dite_embedding {U B : Type*} [Fintype U] [Fintype B] (e : U ↪ B)
    [∀ b, Decidable (∃ u, e u = b)] (H : U → ℝ) :
    ∑ b, (if h : ∃ u, e u = b then H h.choose else 0) = ∑ u, H u := by
  classical
  have hc : ∀ u, (if h : ∃ u', e u' = e u then H h.choose else 0) = H u := by
    intro u
    have h : ∃ u', e u' = e u := ⟨u, rfl⟩
    simp only [h, ↓reduceDIte, e.injective h.choose_spec]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
  · exact Finset.sum_congr rfl fun u _ => hc u
  · intro b _ hb
    have : ¬ ∃ u, e u = b := by
      rintro ⟨u, rfl⟩
      exact hb (Finset.mem_map_of_mem e (Finset.mem_univ u))
    simp only [this, ↓reduceDIte]

section PaturiSimon

open scoped Classical

variable {d : ℕ} (U : Matrix X (Fin d) ℝ) (V : Matrix (Fin d) Y ℝ)

/-- Alice's unnormalized weight of the signed index `(i, σ)`: `max(±U_{x,i}, 0) + 1`. -/
noncomputable def psWeight (x : X) (u : Fin d × Bool) : ℝ :=
  (if u.2 then max (U x u.1) 0 else max (-U x u.1) 0) + 1

/-- The sign `±1` of `σ`. -/
def psSign (σ : Bool) : ℝ := if σ then 1 else -1

/-- Bob's normalizer `m_y = Σ_i |V_{i,y}| + 1`. -/
noncomputable def psNorm (y : Y) : ℝ := ∑ i, |V i y| + 1

/-- Bob's output probability on `(i, σ)`: `(1 ± V_{i,y}/m_y)/2`. -/
noncomputable def psBob (u : Fin d × Bool) (y : Y) : ℝ :=
  (1 + psSign u.2 * V u.1 y / psNorm V y) / 2

theorem psWeight_pos (x : X) (u : Fin d × Bool) : 0 < psWeight U x u := by
  unfold psWeight; split_ifs <;> positivity

theorem psNorm_pos (y : Y) : 0 < psNorm V y := by
  unfold psNorm
  have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (V i y))
  linarith

theorem abs_le_psNorm (i : Fin d) (y : Y) : |V i y| ≤ psNorm V y := by
  unfold psNorm
  have := Finset.single_le_sum (f := fun j => |V j y|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ i)
  linarith

theorem psBob_mem (u : Fin d × Bool) (y : Y) : 0 ≤ psBob V u y ∧ psBob V u y ≤ 1 := by
  have hm := psNorm_pos V y
  have ha := abs_le_psNorm V u.1 y
  have hq : |psSign u.2 * V u.1 y / psNorm V y| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos hm, div_le_one hm]
    have : |psSign u.2| = 1 := by unfold psSign; split_ifs <;> simp
    rw [this, one_mul]; exact ha
  rw [abs_le] at hq
  unfold psBob
  constructor <;> linarith

/-- The signed weights reproduce `U`: `Σ_σ ±(max(±U, 0) + 1) = U`. -/
theorem sum_psWeight_mul (x : X) (y : Y) :
    ∑ u : Fin d × Bool, psWeight U x u * (psSign u.2 * V u.1 y) = (U * V) x y := by
  rw [Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [psWeight, psSign, ↓reduceIte, Bool.false_eq_true]
  rcases le_total 0 (U x i) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

variable {k : ℕ} (e : Fin d × Bool ↪ (Fin k → Bool))

/-- Alice's message law on bit strings: the normalized weights, carried along `e`. -/
noncomputable def psMsg (x : X) (b : Fin k → Bool) : ℝ :=
  if h : ∃ u, e u = b then psWeight U x h.choose / ∑ u, psWeight U x u else 0

/-- Bob's output probability on a received bit string. -/
noncomputable def psOut (b : Fin k → Bool) (y : Y) : ℝ :=
  if h : ∃ u, e u = b then psBob V h.choose y else 0

/-- **The Paturi–Simon protocol**: Alice sends `e(i, σ)`, Bob outputs a biased bit. -/
noncomputable def paturiSimon : RandProtocol X Y :=
  aliceSend k (psMsg U e) fun b => bobOutput (psOut V e b)

theorem depth_paturiSimon : (paturiSimon U V e).depth ≤ k + 1 :=
  depth_aliceSend_le k _ _ fun _ => (depth_bobOutput _).le

theorem valid_paturiSimon [Nonempty (Fin d × Bool)] : (paturiSimon U V e).Valid := by
  have hN : ∀ x, 0 < ∑ u, psWeight U x u := fun x =>
    Finset.sum_pos (fun u _ => psWeight_pos U x u) Finset.univ_nonempty
  rw [paturiSimon]
  refine valid_aliceSend k (fun x b => ?_) (fun x => le_of_eq ?_) (fun b => ?_)
  · unfold psMsg
    split_ifs
    · exact div_nonneg (psWeight_pos U x _).le (hN x).le
    · exact le_rfl
  · unfold psMsg
    rw [sum_dite_embedding e (fun u => psWeight U x u / ∑ u', psWeight U x u'),
      ← Finset.sum_div, div_self (hN x).ne']
  · refine ⟨fun y => ?_, trivial, trivial⟩
    unfold psOut
    split_ifs
    · exact psBob_mem V _ y
    · exact ⟨le_rfl, zero_le_one⟩

/-- **The acceptance probability**: `1/2 + (UV)_{x,y} / (2 N_x m_y)`. -/
theorem accept_paturiSimon [Nonempty (Fin d × Bool)] (x : X) (y : Y) :
    (paturiSimon U V e).accept x y =
      1 / 2 + (U * V) x y / (2 * (∑ u, psWeight U x u) * psNorm V y) := by
  have hN : 0 < ∑ u, psWeight U x u :=
    Finset.sum_pos (fun u _ => psWeight_pos U x u) Finset.univ_nonempty
  have hm := psNorm_pos V y
  have hμ : ∀ b, 0 ≤ psMsg U e x b := fun b => by
    unfold psMsg
    split_ifs
    · exact div_nonneg (psWeight_pos U x _).le hN.le
    · exact le_rfl
  have hμ1 : ∑ b, psMsg U e x b = 1 := by
    unfold psMsg
    rw [sum_dite_embedding e (fun u => psWeight U x u / ∑ u', psWeight U x u'),
      ← Finset.sum_div, div_self hN.ne']
  rw [paturiSimon, accept_aliceSend k _ hμ hμ1]
  simp only [accept_bobOutput]
  have e1 : ∀ b, psMsg U e x b * psOut V e b y = if h : ∃ u, e u = b then
      psWeight U x h.choose / (∑ u, psWeight U x u) * psBob V h.choose y else 0 := by
    intro b
    unfold psMsg psOut
    split_ifs <;> simp
  simp only [e1]
  rw [sum_dite_embedding e (fun u => psWeight U x u / (∑ u, psWeight U x u) * psBob V u y)]
  simp only [psBob]
  have key : ∀ u : Fin d × Bool, psWeight U x u / (∑ u, psWeight U x u) *
      ((1 + psSign u.2 * V u.1 y / psNorm V y) / 2) =
        psWeight U x u / (2 * ∑ u, psWeight U x u) +
          psWeight U x u * (psSign u.2 * V u.1 y) / (2 * (∑ u, psWeight U x u) * psNorm V y) := by
    intro u; field_simp
  rw [Finset.sum_congr rfl fun u _ => key u, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_div, sum_psWeight_mul U V x y]
  congr 1
  field_simp

end PaturiSimon

/-- **Paturi–Simon, upper half**: every `f` has an unbounded-error protocol of depth
`≤ ⌈log₂ signrank(S_f)⌉ + 2`. -/
theorem exists_computes_depth_le [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    ∃ P : RandProtocol X Y, P.Computes f ∧ P.depth ≤ Nat.clog 2 (signRank f) + 2 := by
  classical
  by_cases hXY : IsEmpty X ∨ IsEmpty Y
  · refine ⟨output false, ⟨trivial, fun x y => ?_⟩, by simp [depth]⟩
    rcases hXY with h | h
    · exact (h.false x).elim
    · exact (h.false y).elim
  push Not at hXY
  obtain ⟨hX, hY⟩ := hXY
  obtain ⟨A, hA, hrk⟩ := exists_signRank f
  obtain ⟨U, V, hUV⟩ := exists_eq_mul_rank A
  have hd : 1 ≤ A.rank := by
    by_contra h0
    have h0' : A.rank = 0 := by omega
    have := eq_zero_of_rank_eq_zero h0'
    obtain ⟨x⟩ := hX
    obtain ⟨y⟩ := hY
    have hxy := hA x y
    rw [this] at hxy
    cases hf : f x y
    · exact lt_irrefl _ (hxy.2 hf)
    · exact lt_irrefl _ (hxy.1 hf)
  have hne : Nonempty (Fin A.rank × Bool) := ⟨(⟨0, hd⟩, true)⟩
  have hcard : Fintype.card (Fin A.rank × Bool) ≤
      Fintype.card (Fin (Nat.clog 2 (A.rank * 2)) → Bool) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun]
    exact Nat.le_pow_clog (by norm_num) _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨paturiSimon U V e, ⟨valid_paturiSimon U V e, fun x y => ?_⟩, ?_⟩
  · have hN : 0 < ∑ u, psWeight U x u :=
      Finset.sum_pos (fun u _ => psWeight_pos U x u) Finset.univ_nonempty
    have hm := psNorm_pos V y
    rw [accept_paturiSimon, ← hUV]
    have hden : 0 < 2 * (∑ u, psWeight U x u) * psNorm V y := by positivity
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · have := div_pos ((hA x y).1 hf) hden; linarith
    · have := div_neg_of_neg_of_pos ((hA x y).2 hf) hden; linarith
  · refine (depth_paturiSimon U V e).trans ?_
    have h1 : Nat.clog 2 (A.rank * 2) ≤ Nat.clog 2 A.rank + 1 := by
      have := clog_mul_le_add 2 A.rank 2
      have h2 : Nat.clog 2 2 = 1 := by
        simpa using Nat.clog_pow 2 1 one_lt_two
      omega
    rw [← hrk]
    omega

end RandProtocol

open RandProtocol

/-- **Unbounded-error communication complexity** `UPP^cc(f)`: the least depth of a private-coin
protocol computing `f` with error strictly below `1/2` on every input. -/
noncomputable def upp {X Y : Type*} (f : X → Y → Bool) : ℕ :=
  sInf {c | ∃ P : RandProtocol X Y, P.Computes f ∧ P.depth = c}

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The minimum is attained. -/
theorem exists_computes_depth_eq_upp (f : X → Y → Bool) :
    ∃ P : RandProtocol X Y, P.Computes f ∧ P.depth = upp f := by
  obtain ⟨P, hP, -⟩ := exists_computes_depth_le f
  exact Nat.sInf_mem (s := {c | ∃ P : RandProtocol X Y, P.Computes f ∧ P.depth = c})
    ⟨P.depth, P, hP, rfl⟩

omit [Fintype X] [Fintype Y] in
theorem upp_le_depth {f : X → Y → Bool} {P : RandProtocol X Y} (h : P.Computes f) :
    upp f ≤ P.depth :=
  Nat.sInf_le ⟨P, h, rfl⟩

/-- **Paturi–Simon** (`lem:upp-signrank`): `UPP(f) ≤ ⌈log₂ signrank(S_f)⌉ + 2`. -/
theorem upp_le_clog_signRank_add_two (f : X → Y → Bool) :
    upp f ≤ Nat.clog 2 (signRank f) + 2 := by
  obtain ⟨P, hP, hd⟩ := exists_computes_depth_le f
  exact (upp_le_depth hP).trans hd

/-- **Paturi–Simon, converse**: `signrank(S_f) ≤ 2^{UPP(f)}`. -/
theorem signRank_le_two_pow_upp (f : X → Y → Bool) : signRank f ≤ 2 ^ upp f := by
  obtain ⟨P, hP, hd⟩ := exists_computes_depth_eq_upp f
  rw [← hd]
  exact hP.signRank_le

/-- `log₂ signrank(S_f) ≤ UPP(f)`. -/
theorem logb_signRank_le_upp (f : X → Y → Bool) :
    Real.logb 2 (signRank f) ≤ upp f := by
  rcases Nat.eq_zero_or_pos (signRank f) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.logb_zero]; positivity
  have h := signRank_le_two_pow_upp f
  have h' : (signRank f : ℝ) ≤ 2 ^ upp f := by exact_mod_cast h
  calc Real.logb 2 (signRank f) ≤ Real.logb 2 ((2 : ℝ) ^ upp f) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) h'
    _ = upp f := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- **Paturi–Simon in the paper's form** (`eq:upp-signrank` with `c = 3`):
`log₂ signrank(S_f) ≥ UPP(f) - 3`. -/
theorem upp_le_logb_signRank_add_three (f : X → Y → Bool) :
    (upp f : ℝ) ≤ Real.logb 2 (signRank f) + 3 := by
  have h := upp_le_clog_signRank_add_two f
  rcases Nat.eq_zero_or_pos (signRank f) with h0 | hpos
  · rw [h0] at h ⊢
    simp only [Nat.clog_zero_right, zero_add] at h
    rw [Nat.cast_zero, Real.logb_zero, zero_add]
    exact_mod_cast h.trans (by norm_num)
  have hc := clog_lt_logb_add_one 2 (n := signRank f) hpos
  have h' : (upp f : ℝ) ≤ Nat.clog 2 (signRank f) + 2 := by exact_mod_cast h
  push_cast at hc
  linarith


/-- **Forster**: `UPP(IP_n) ≥ n/2`, from `signrank(S_{IP_n}) ≥ 2^{n/2}`. -/
theorem half_le_upp_innerProduct (n : ℕ) : (n : ℝ) / 2 ≤ upp (innerProduct n) := by
  refine le_trans ?_ (logb_signRank_le_upp _)
  have h := sqrt_two_pow_le_signRank_innerProduct n
  have hpos : (0 : ℝ) < √(2 ^ n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  calc (n : ℝ) / 2 = Real.logb 2 (√(2 ^ n : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          Real.logb_rpow (by norm_num) (by norm_num)]
        ring
    _ ≤ Real.logb 2 (signRank (innerProduct n)) :=
        Real.logb_le_logb_of_le (by norm_num) hpos h

end NLQC.Math
