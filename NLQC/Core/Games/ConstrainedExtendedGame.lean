module

public import NLQC.Core.Games.LossBB84Game
public import NLQC.Math.OperatorGram

@[expose] public section

/-!
# Lossy and constrained extended non-local games: finite interface and certificates
-/

namespace NLQC.Core.ConstrainedGame

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.DecoderScore
  NLQC.Core.LossBB84
open scoped ComplexOrder Kronecker

/-- **A finite extended game** `(q, V, W)`: weights `q z x y`, referee effects `ref z v` on `R`,
payoff `pay z x y v a b`. -/
structure ExtGame (Z X Y V A B R : Type) where
  /-- The question weights. -/
  q : Z → X → Y → ℝ
  /-- The referee's effects. -/
  ref : Z → V → Matrix R R ℂ
  /-- The payoff (the indicator of the winning set). -/
  pay : Z → X → Y → V → A → B → ℝ

/-- **A finite tensor strategy**: a state on `(H_A × H_B) × R` and POVMs for both players. -/
structure TensorStrategy (HA HB X Y A B R : Type) [Fintype HA] [DecidableEq HA] [Fintype HB]
    [DecidableEq HB] [Fintype A] [Fintype B] where
  /-- The shared state, referee last. -/
  ρ : Matrix ((HA × HB) × R) ((HA × HB) × R) ℂ
  /-- Alice's measurements. -/
  P : X → FinitePOVM HA A
  /-- Bob's measurements. -/
  Q : Y → FinitePOVM HB B

/-- **Linear constraints** `lo ℓ ≤ Σ α_ℓ · prob ≤ hi ℓ` (source `eq:tr_cons`). -/
structure LinConstraints (L Z X Y V A B : Type) where
  /-- The constraint weights. -/
  α : L → Z → X → Y → V → A → B → ℝ
  /-- Lower bounds. -/
  lo : L → ℝ
  /-- Upper bounds. -/
  hi : L → ℝ

section Game

variable {Z X Y V A B R HA HB : Type} [Fintype Z] [Fintype X] [Fintype Y] [Fintype V]
  [Fintype A] [Fintype B] [Fintype R] [DecidableEq R] [Fintype HA] [DecidableEq HA] [Fintype HB]
  [DecidableEq HB]

/-- The test `(P^x_a ⊗ Q^y_b) ⊗ V^z_v`. -/
noncomputable def jointOp (G : ExtGame Z X Y V A B R) (S : TensorStrategy HA HB X Y A B R)
    (z : Z) (x : X) (y : Y) (v : V) (a : A) (b : B) :
    Matrix ((HA × HB) × R) ((HA × HB) × R) ℂ :=
  ((S.P x).effect a ⊗ₖ (S.Q y).effect b) ⊗ₖ G.ref z v

/-- **The probability** of `(v, a, b)` on questions `(z, x, y)` (unconditional on the weights). -/
noncomputable def prob (G : ExtGame Z X Y V A B R) (S : TensorStrategy HA HB X Y A B R)
    (z : Z) (x : X) (y : Y) (v : V) (a : A) (b : B) : ℝ :=
  effectScore (jointOp G S z x y v a b) S.ρ

/-- **A linear functional** `Σ α · prob` of the strategy. -/
noncomputable def linVal (G : ExtGame Z X Y V A B R) (S : TensorStrategy HA HB X Y A B R)
    (α : Z → X → Y → V → A → B → ℝ) : ℝ :=
  ∑ w : Z × X × Y × V × A × B, α w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 *
    prob G S w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2

/-- The operator of a linear functional. -/
noncomputable def gameOp (G : ExtGame Z X Y V A B R) (S : TensorStrategy HA HB X Y A B R)
    (α : Z → X → Y → V → A → B → ℝ) : Matrix ((HA × HB) × R) ((HA × HB) × R) ℂ :=
  ∑ w : Z × X × Y × V × A × B,
    ((α w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 : ℝ) : ℂ) •
      jointOp G S w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2

omit [DecidableEq R] in
theorem linVal_eq_effectScore (G : ExtGame Z X Y V A B R)
    (S : TensorStrategy HA HB X Y A B R) (α : Z → X → Y → V → A → B → ℝ) :
    linVal G S α = effectScore (gameOp G S α) S.ρ := by
  simp only [linVal, gameOp, prob, effectScore_sum, effectScore_smul]

omit [DecidableEq R] in
theorem linVal_sub (G : ExtGame Z X Y V A B R) (S : TensorStrategy HA HB X Y A B R)
    (α β : Z → X → Y → V → A → B → ℝ) :
    linVal G S (fun z x y v a b => α z x y v a b - β z x y v a b) =
      linVal G S α - linVal G S β := by
  simp only [linVal, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq R] in
theorem linVal_sum_mul {L : Type} [Fintype L] (G : ExtGame Z X Y V A B R)
    (S : TensorStrategy HA HB X Y A B R) (μ : L → ℝ) (α : L → Z → X → Y → V → A → B → ℝ) :
    linVal G S (fun z x y v a b => ∑ ℓ, μ ℓ * α ℓ z x y v a b) =
      ∑ ℓ, μ ℓ * linVal G S (α ℓ) := by
  simp only [linVal, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- **The value**: the payoff weighted by `q`. -/
noncomputable def value (G : ExtGame Z X Y V A B R) (S : TensorStrategy HA HB X Y A B R) : ℝ :=
  linVal G S fun z x y v a b => G.q z x y * G.pay z x y v a b

/-- The constraints hold (source `eq:tr_cons`). -/
def Satisfies {L : Type} (G : ExtGame Z X Y V A B R) (C : LinConstraints L Z X Y V A B)
    (S : TensorStrategy HA HB X Y A B R) : Prop :=
  ∀ ℓ, C.lo ℓ ≤ linVal G S (C.α ℓ) ∧ linVal G S (C.α ℓ) ≤ C.hi ℓ

/-- **Both answer `⊥`** on questions `(x, y)`: `Tr(((P^x_⊥ ⊗ Q^y_⊥) ⊗ 1) ρ)`. -/
noncomputable def bothBot (S : TensorStrategy HA HB X Y A B R) (botA : A) (botB : B) (x : X)
    (y : Y) : ℝ :=
  effectScore (((S.P x).effect botA ⊗ₖ (S.Q y).effect botB) ⊗ₖ (1 : Matrix R R ℂ)) S.ρ

/-- **The loss probability** `Σ_{z,x,y} q z x y · Pr[⊥, ⊥ | x, y]` (source `eq:lossy`). -/
noncomputable def lossProb (G : ExtGame Z X Y V A B R) (S : TensorStrategy HA HB X Y A B R)
    (botA : A) (botB : B) : ℝ :=
  ∑ z, ∑ x, ∑ y, G.q z x y * bothBot S botA botB x y

/-- The loss operator. -/
noncomputable def lossOp (G : ExtGame Z X Y V A B R) (S : TensorStrategy HA HB X Y A B R)
    (botA : A) (botB : B) : Matrix ((HA × HB) × R) ((HA × HB) × R) ℂ :=
  ∑ z, ∑ x, ∑ y, ((G.q z x y : ℝ) : ℂ) •
    (((S.P x).effect botA ⊗ₖ (S.Q y).effect botB) ⊗ₖ (1 : Matrix R R ℂ))

omit [Fintype V] in
theorem lossProb_eq_effectScore (G : ExtGame Z X Y V A B R)
    (S : TensorStrategy HA HB X Y A B R) (botA : A) (botB : B) :
    lossProb G S botA botB = effectScore (lossOp G S botA botB) S.ρ := by
  simp only [lossProb, lossOp, bothBot, effectScore_sum, effectScore_smul]

/-- **Response, equality form** (source `eq:lossy`): the loss probability is exactly `1 - η`. -/
def RespEq (G : ExtGame Z X Y V A B R) (S : TensorStrategy HA HB X Y A B R) (botA : A)
    (botB : B) (η : ℝ) : Prop :=
  lossProb G S botA botB = 1 - η

/-- **Response rate at most `η`** on average: the loss probability is at least `1 - η`. -/
def RespAtMost (G : ExtGame Z X Y V A B R) (S : TensorStrategy HA HB X Y A B R) (botA : A)
    (botB : B) (η : ℝ) : Prop :=
  1 - η ≤ lossProb G S botA botB

/-- **Per-input response** (source variant (i)): `Pr[⊥, ⊥ | x, y] = 1 - η` for every input. -/
def RespPerInput (S : TensorStrategy HA HB X Y A B R) (botA : A) (botB : B) (η : ℝ) : Prop :=
  ∀ x y, bothBot S botA botB x y = 1 - η

omit [Fintype V] in
theorem RespEq.respAtMost {G : ExtGame Z X Y V A B R} {S : TensorStrategy HA HB X Y A B R}
    {botA : A} {botB : B} {η : ℝ} (h : RespEq G S botA botB η) : RespAtMost G S botA botB η :=
  h.symm.le

omit [Fintype V] in
/-- Per-input response implies the averaged equality for normalized weights. -/
theorem RespPerInput.respEq {G : ExtGame Z X Y V A B R} {S : TensorStrategy HA HB X Y A B R}
    {botA : A} {botB : B} {η : ℝ} (h : RespPerInput S botA botB η)
    (hq : ∑ z, ∑ x, ∑ y, G.q z x y = 1) : RespEq G S botA botB η := by
  have h' : ∀ x y, bothBot S botA botB x y = 1 - η := h
  simp only [RespEq, lossProb, h', ← Finset.sum_mul, hq, one_mul]

/-- **Lagrangian certificate.** If
`Σ (q · pay - Σ_ℓ μ_ℓ α_ℓ) · test + ν · (loss operator) ≤ κ · 1` with `ν ≥ 0`, then every
strategy satisfying the constraints at response rate at most `η` has
`value ≤ κ + Σ_ℓ max(μ_ℓ lo_ℓ, μ_ℓ hi_ℓ) - ν (1 - η)`. -/
theorem value_le_of_lagrangian {L : Type} [Fintype L] (G : ExtGame Z X Y V A B R)
    (C : LinConstraints L Z X Y V A B) (S : TensorStrategy HA HB X Y A B R) (botA : A)
    (botB : B) (μ : L → ℝ) {ν κ η : ℝ} (hν : 0 ≤ ν)
    (hcert : ((κ : ℂ) • (1 : Matrix ((HA × HB) × R) ((HA × HB) × R) ℂ) -
      gameOp G S (fun z x y v a b => G.q z x y * G.pay z x y v a b -
        ∑ ℓ, μ ℓ * C.α ℓ z x y v a b) - (ν : ℂ) • lossOp G S botA botB).PosSemidef)
    (hρ : S.ρ.PosSemidef) (hρ1 : trace S.ρ = 1) (hC : Satisfies G C S)
    (hresp : RespAtMost G S botA botB η) :
    value G S ≤ κ + ∑ ℓ, max (μ ℓ * C.lo ℓ) (μ ℓ * C.hi ℓ) - ν * (1 - η) := by
  have h := effectScore_nonneg hcert hρ
  rw [effectScore_sub, effectScore_sub, effectScore_smul, effectScore_one hρ1, mul_one,
    effectScore_smul, ← linVal_eq_effectScore, ← lossProb_eq_effectScore] at h
  have hlin : linVal G S (fun z x y v a b => G.q z x y * G.pay z x y v a b -
      ∑ ℓ, μ ℓ * C.α ℓ z x y v a b) = value G S - ∑ ℓ, μ ℓ * linVal G S (C.α ℓ) := by
    rw [linVal_sub, linVal_sum_mul]
    rfl
  rw [hlin] at h
  have hμ : ∀ ℓ, μ ℓ * linVal G S (C.α ℓ) ≤ max (μ ℓ * C.lo ℓ) (μ ℓ * C.hi ℓ) := fun ℓ => by
    rcases le_total 0 (μ ℓ) with hm | hm
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (hC ℓ).2 hm)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left (hC ℓ).1 hm)
  have hsum := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) => hμ ℓ
  have hloss := mul_le_mul_of_nonneg_left hresp hν
  linarith

/-- **Conditional success** (success given not both `⊥`). -/
noncomputable def condValue (G : ExtGame Z X Y V A B R) (S : TensorStrategy HA HB X Y A B R)
    (botA : A) (botB : B) : ℝ :=
  value G S / (1 - lossProb G S botA botB)

/-- **From a Lagrangian bound to conditional success**: if `value + ν · lossProb ≤ κ` and the
answer rate `a = 1 - lossProb` is positive, then `condValue ≤ (κ - ν)/a + ν`. The bound depends
on the answer rate; a bound on the unconditional value alone gives no conditional bound. -/
theorem condValue_le {G : ExtGame Z X Y V A B R} {S : TensorStrategy HA HB X Y A B R}
    {botA : A} {botB : B} {ν κ : ℝ}
    (h : value G S + ν * lossProb G S botA botB ≤ κ) (ha : 0 < 1 - lossProb G S botA botB) :
    condValue G S botA botB ≤ (κ - ν) / (1 - lossProb G S botA botB) + ν := by
  rw [condValue, div_add' _ _ _ ha.ne', div_le_div_iff_of_pos_right ha]
  nlinarith

end Game

/-! ### The first-level moment matrix -/

section Moment

variable {X Y A B R HA HB : Type} [Fintype A] [Fintype B] [Fintype R]
  [DecidableEq R] [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]

/-- **Letters** of the first level: `ε` (`none`), Alice's `(x, a)`, Bob's `(y, b)`. -/
abbrev Letter (X Y A B : Type) : Type := Option ((X × A) ⊕ (Y × B))

/-- The operator of a letter: `1`, `P^x_a ⊗ 1` or `1 ⊗ Q^y_b`. -/
noncomputable def letterOp (S : TensorStrategy HA HB X Y A B R) :
    Letter X Y A B → Matrix (HA × HB) (HA × HB) ℂ
  | none => 1
  | some (Sum.inl (x, a)) => (S.P x).effect a ⊗ₖ (1 : Matrix HB HB ℂ)
  | some (Sum.inr (y, b)) => (1 : Matrix HA HA ℂ) ⊗ₖ (S.Q y).effect b

/-- **The first-level moment matrix** `M((s, r), (t, r')) = Tr(((L_s† L_t) ⊗ |r⟩⟨r'|) ρ)`. -/
noncomputable def momentMatrix (S : TensorStrategy HA HB X Y A B R) :
    Matrix (Letter X Y A B × R) (Letter X Y A B × R) ℂ :=
  fun i j => trace ((((letterOp S i.1)ᴴ * letterOp S j.1) ⊗ₖ Matrix.single i.2 j.2 (1 : ℂ)) * S.ρ)

theorem blockOf_eq_sum_single {L : Type} (Y' : Matrix (L × R) (L × R) ℂ) (s t : L) :
    blockOf Y' s t = ∑ r, ∑ r', Y' (s, r) (t, r') • Matrix.single r r' (1 : ℂ) := by
  conv_lhs => rw [matrix_eq_sum_single (blockOf Y' s t)]
  simp only [blockOf, of_apply, smul_single, smul_eq_mul, mul_one]

omit [DecidableEq HA] [DecidableEq HB] in
/-- **Pairing with a block operator**: `Σ_{i,j} Y_ij M_ij = Tr((Σ_{s,t} L_s† L_t ⊗ Y_{st}) ρ)`
for any `Y`, with `M` built from the operators `T s t` in place of `L_s† L_t`. -/
theorem sum_mul_trace_kron_single {L : Type} [Fintype L] (T : L → L → Matrix (HA × HB) (HA × HB) ℂ)
    (Y' : Matrix (L × R) (L × R) ℂ) (ρ : Matrix ((HA × HB) × R) ((HA × HB) × R) ℂ) :
    ∑ i, ∑ j, Y' i j * trace ((T i.1 j.1 ⊗ₖ Matrix.single i.2 j.2 (1 : ℂ)) * ρ) =
      trace ((∑ s, ∑ t, T s t ⊗ₖ blockOf Y' s t) * ρ) := by
  simp only [blockOf_eq_sum_single, kronecker_sum, kronecker_smul, Finset.sum_mul,
    Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_comm

/-- `Tr ρ` from the `ε` block (source `eq:trM=1`). -/
theorem momentMatrix_trace (S : TensorStrategy HA HB X Y A B R) :
    ∑ r, momentMatrix S ((none, r)) ((none, r)) = trace S.ρ := by
  have h : ∑ r : R, Matrix.single r r (1 : ℂ) = (1 : Matrix R R ℂ) := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · by_cases h : i = j <;> simp [Matrix.single, Matrix.one_apply, h]
    · intro b _ hb
      simp [Matrix.single, hb]
    · simp
  simp only [momentMatrix, letterOp, conjTranspose_one, Matrix.one_mul]
  rw [← trace_sum, ← Finset.sum_mul, ← kronecker_sum, h, one_kronecker_one, Matrix.one_mul]

/-- **Normalization** (source `eq:admissible1`): `Σ_a M(s, (x, a)) = M(s, ε)`. -/
theorem momentMatrix_sum_alice (S : TensorStrategy HA HB X Y A B R) (i : Letter X Y A B × R)
    (x : X) (r : R) :
    ∑ a, momentMatrix S i (some (Sum.inl (x, a)), r) = momentMatrix S i (none, r) := by
  simp only [momentMatrix, letterOp]
  rw [← trace_sum, ← Finset.sum_mul, ← sum_kronecker, ← Matrix.mul_sum, ← sum_kronecker,
    (S.P x).normalized, one_kronecker_one]

/-- **Normalization** for Bob. -/
theorem momentMatrix_sum_bob (S : TensorStrategy HA HB X Y A B R) (i : Letter X Y A B × R)
    (y : Y) (r : R) :
    ∑ b, momentMatrix S i (some (Sum.inr (y, b)), r) = momentMatrix S i (none, r) := by
  simp only [momentMatrix, letterOp]
  rw [← trace_sum, ← Finset.sum_mul, ← sum_kronecker, ← Matrix.mul_sum, ← kronecker_sum,
    (S.Q y).normalized, one_kronecker_one]

/-- **Alice and Bob commute** (source `eq:admissible3`). -/
theorem momentMatrix_alice_bob_comm (S : TensorStrategy HA HB X Y A B R) (x : X) (a : A) (y : Y)
    (b : B) (r r' : R) :
    momentMatrix S (some (Sum.inl (x, a)), r) (some (Sum.inr (y, b)), r') =
      momentMatrix S (some (Sum.inr (y, b)), r) (some (Sum.inl (x, a)), r') := by
  simp only [momentMatrix, letterOp, conjTranspose_kronecker, conjTranspose_one,
    (S.P x).positive a |>.isHermitian.eq, (S.Q y).positive b |>.isHermitian.eq,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **Projective relations** (source `eq:admissible2` and idempotence): if
`P^x_a P^x_{a'} = δ_{a a'} P^x_a`, then `M((x,a),(x,a')) = δ_{a a'} M(ε, (x, a))`. -/
theorem momentMatrix_projective [DecidableEq A] (S : TensorStrategy HA HB X Y A B R) (x : X)
    (hproj : ∀ a a', (S.P x).effect a * (S.P x).effect a' =
      if a = a' then (S.P x).effect a else 0) (a a' : A) (r r' : R) :
    momentMatrix S (some (Sum.inl (x, a)), r) (some (Sum.inl (x, a')), r') =
      if a = a' then momentMatrix S (none, r) (some (Sum.inl (x, a)), r') else 0 := by
  simp only [momentMatrix, letterOp, conjTranspose_kronecker, conjTranspose_one,
    (S.P x).positive a |>.isHermitian.eq, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    hproj]
  split_ifs with h
  · subst h
    rfl
  · simp

omit [DecidableEq HA] [DecidableEq HB] in
/-- `0 ≤ Tr(K ρ)` (in the order of `ℂ`) for positive semidefinite `K` and `ρ`. -/
theorem cg_zero_le_trace_mul {ι : Type} [Fintype ι] [DecidableEq ι] {K ρ : Matrix ι ι ℂ}
    (hK : K.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ trace (K * ρ) := by
  set T := msqrt K
  have hT : T * T = K := msqrt_mul_self hK
  have hTh : Tᴴ = T := msqrt_psd.isHermitian.eq
  have h : trace (K * ρ) = trace (Tᴴ * ρ * T) := by
    rw [hTh, ← hT, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [h]
  exact (hρ.conjTranspose_mul_mul_same T).trace_nonneg

theorem momentMatrix_isHermitian (S : TensorStrategy HA HB X Y A B R) (hρ : S.ρ.IsHermitian) :
    (momentMatrix S).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, momentMatrix]
  rw [← trace_conjTranspose, conjTranspose_mul, hρ.eq, conjTranspose_kronecker,
    conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_single, star_one,
    Matrix.trace_mul_comm]

/-- **The moment matrix of every strategy is positive semidefinite** (source
`lemma:upper_bound`: the strategy gives a feasible point of the first-level relaxation). -/
theorem momentMatrix_posSemidef [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [DecidableEq A] [DecidableEq B] (S : TensorStrategy HA HB X Y A B R)
    (hρ : S.ρ.PosSemidef) : (momentMatrix S).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (momentMatrix_isHermitian S hρ.isHermitian)
    fun c => ?_
  have hY : (vecMulVec (star c) c).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (star c)
  have hK := posSemidef_sum_kron_blockOf hY (letterOp S)
  have h := sum_mul_trace_kron_single (fun s t => (letterOp S s)ᴴ * letterOp S t)
    (vecMulVec (star c) c) S.ρ
  have hq : star c ⬝ᵥ (momentMatrix S *ᵥ c) =
      ∑ i, ∑ j, vecMulVec (star c) c i j * trace ((((letterOp S i.1)ᴴ * letterOp S j.1) ⊗ₖ
        Matrix.single i.2 j.2 (1 : ℂ)) * S.ρ) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, vecMulVec_apply, momentMatrix,
      Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hq, h]
  exact cg_zero_le_trace_mul hK hρ

omit [DecidableEq HA] [DecidableEq HB] in
theorem trace_kron_eq_sum_single (K : Matrix (HA × HB) (HA × HB) ℂ) (F : Matrix R R ℂ)
    (ρ : Matrix ((HA × HB) × R) ((HA × HB) × R) ℂ) :
    trace ((K ⊗ₖ F) * ρ) = ∑ r, ∑ r', F r r' * trace ((K ⊗ₖ Matrix.single r r' (1 : ℂ)) * ρ) := by
  conv_lhs => rw [matrix_eq_sum_single F]
  simp only [kronecker_sum, Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
  have e : Matrix.single r r' (F r r') = F r r' • Matrix.single r r' (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [e, kronecker_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]

/-- **Probabilities from the Alice–Bob blocks** (source `eq:lin_cons1`, `eq:tr_cons`):
`Pr[v, a, b | z, x, y] = Re Σ_{r,r'} V^z_v(r, r') M((x,a,r), (y,b,r'))`. -/
theorem prob_eq_momentMatrix {Z V : Type} (G : ExtGame Z X Y V A B R)
    (S : TensorStrategy HA HB X Y A B R) (z : Z) (x : X) (y : Y) (v : V) (a : A) (b : B) :
    prob G S z x y v a b = (∑ r, ∑ r', G.ref z v r r' *
      momentMatrix S (some (Sum.inl (x, a)), r) (some (Sum.inr (y, b)), r')).re := by
  rw [prob, effectScore, jointOp, trace_kron_eq_sum_single]
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
  simp only [momentMatrix, letterOp, conjTranspose_kronecker, conjTranspose_one,
    (S.P x).positive a |>.isHermitian.eq, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **Soundness of first-level dual matrices**: `Re Σ_{i,j} Y_ij M_ij ≥ 0` for every positive
semidefinite `Y` and every strategy. -/
theorem re_sum_mul_momentMatrix_nonneg [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [DecidableEq A] [DecidableEq B] (S : TensorStrategy HA HB X Y A B R) (hρ : S.ρ.PosSemidef)
    {Y' : Matrix (Letter X Y A B × R) (Letter X Y A B × R) ℂ} (hY : Y'.PosSemidef) :
    0 ≤ (∑ i, ∑ j, Y' i j * momentMatrix S i j).re := by
  have h := sum_mul_trace_kron_single (fun s t => (letterOp S s)ᴴ * letterOp S t) Y' S.ρ
  simp only [momentMatrix]
  rw [h]
  exact (Complex.nonneg_iff.mp (cg_zero_le_trace_mul (posSemidef_sum_kron_blockOf hY _) hρ)).1

/-- **POVM compression in moment form**: for Alice's basis `x` and every positive semidefinite
`Y` on `A × R`, `Re Σ Y((a,r),(a',r')) (δ_{a a'} M(ε r, (x,a) r') - M((x,a) r, (x,a') r')) ≥ 0`.
For projective measurements the bracket vanishes (`momentMatrix_projective`). -/
theorem re_momentMatrix_compression_nonneg [DecidableEq A] (S : TensorStrategy HA HB X Y A B R)
    (hρ : S.ρ.PosSemidef) (x : X) {Y' : Matrix (A × R) (A × R) ℂ} (hY : Y'.PosSemidef) :
    0 ≤ (∑ i, ∑ j, Y' i j * ((if i.1 = j.1 then
      momentMatrix S (none, i.2) (some (Sum.inl (x, i.1)), j.2) else 0) -
      momentMatrix S (some (Sum.inl (x, i.1)), i.2) (some (Sum.inl (x, j.1)), j.2))).re := by
  set Pt : A → Matrix (HA × HB) (HA × HB) ℂ := fun a => (S.P x).effect a ⊗ₖ (1 : Matrix HB HB ℂ)
  have hPt : ∀ a, (Pt a).PosSemidef := fun a => ((S.P x).positive a).kronecker PosSemidef.one
  have hsum : (1 - ∑ a, Pt a).PosSemidef := by
    have : ∑ a, Pt a = 1 := by
      simp only [Pt, ← sum_kronecker, (S.P x).normalized, one_kronecker_one]
    rw [this, sub_self]
    exact PosSemidef.zero
  have hK := posSemidef_sum_kron_blockOf_sub_mul hY Pt hPt hsum
  have hdiag : ∑ a, Pt a ⊗ₖ blockOf Y' a a =
      ∑ a, ∑ a', (if a = a' then Pt a else 0) ⊗ₖ blockOf Y' a a' := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [hdiag, ← Finset.sum_sub_distrib] at hK
  simp only [← Finset.sum_sub_distrib, ← opGram_sub_kronecker] at hK
  have h := sum_mul_trace_kron_single
    (fun a a' => (if a = a' then Pt a else 0) - Pt a * Pt a') Y' S.ρ
  have e : ∀ i j : A × R, trace ((((if i.1 = j.1 then Pt i.1 else 0) - Pt i.1 * Pt j.1) ⊗ₖ
      Matrix.single i.2 j.2 (1 : ℂ)) * S.ρ) =
      (if i.1 = j.1 then momentMatrix S (none, i.2) (some (Sum.inl (x, i.1)), j.2) else 0) -
      momentMatrix S (some (Sum.inl (x, i.1)), i.2) (some (Sum.inl (x, j.1)), j.2) := by
    intro i j
    rw [opGram_sub_kronecker, Matrix.sub_mul, trace_sub]
    congr 1
    · split_ifs
      · simp [momentMatrix, letterOp, Pt]
      · simp
    · simp only [momentMatrix, letterOp, Pt, conjTranspose_kronecker, conjTranspose_one,
        (S.P x).positive i.1 |>.isHermitian.eq, ← mul_kronecker_mul, Matrix.mul_one]
  simp only [e] at h
  rw [h]
  exact (Complex.nonneg_iff.mp (cg_zero_le_trace_mul hK hρ)).1

end Moment

end NLQC.Core.ConstrainedGame
