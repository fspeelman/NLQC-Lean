module

public import NLQC.Core.Games.ParallelCloningGame
public import NLQC.Core.Workspace.ParallelBB84Workspace

@[expose] public section

/-!
# Parallel f-routing against bounded quantum workspaces
-/

-- The laboratories have five function-type registers; their decidable equality needs a larger
-- instance-search size than the default.
set_option synthInstance.maxSize 512

namespace NLQC.Core.CloningGame

open Matrix NLQC NLQC.Math NLQC.Core.DecoderScore
open scoped ComplexOrder Kronecker

variable {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m : ℕ}

/-! ### The routing decoder test -/

section Test

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

variable (Q m A B) in
/-- The decoders' laboratories: outputs, the received registers and a fresh environment. -/
abbrev RoutingLab : Type := Lab Q m (A × (Fin m → Q)) (B × (Fin m → Q))

variable (Q m A B) in
/-- The position of the pre-decoding register in the laboratories (fresh registers in `q₀`). -/
noncomputable def routingPos (p : (A × B) × (Fin m → Q)) : RoutingLab Q m A B :=
  (((fun _ => Classical.arbitrary Q, (p.1.1, fun _ => Classical.arbitrary Q)),
    (fun _ => Classical.arbitrary Q, (p.1.2, fun _ => Classical.arbitrary Q))), p.2)

omit [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem routingPos_injective : Function.Injective (routingPos Q m A B) := by
  intro p p' h
  simp only [routingPos, Prod.mk.injEq] at h
  obtain ⟨⟨⟨-, ⟨h1, -⟩⟩, ⟨-, ⟨h2, -⟩⟩⟩, h3⟩ := h
  exact Prod.ext (Prod.ext h1 h2) h3

variable (Q m A B) in
/-- **The embedding** `ρ ↦ |q₀⟩⟨q₀| ⊗ ρ ⊗ |q₀⟩⟨q₀|` of the pre-decoding register. -/
noncomputable def routingEmbed : Matrix (RoutingLab Q m A B) ((A × B) × (Fin m → Q)) ℂ :=
  of fun g p => if g = routingPos Q m A B p then 1 else 0

theorem routingEmbed_isIsometry : IsIsometry (routingEmbed Q m A B) := by
  change (routingEmbed Q m A B)ᴴ * routingEmbed Q m A B = 1
  ext p p'
  simp only [Matrix.mul_apply, conjTranspose_apply, routingEmbed, of_apply, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Matrix.one_apply]
  by_cases h : p = p'
  · subst h; simp
  · have : routingPos Q m A B p ≠ routingPos Q m A B p' := fun h' => h (routingPos_injective h')
    simp [this, h]

variable (Q m A B) in
/-- A pair of decoders: unitaries on the two laboratories. -/
abbrev RoutingDecoder : Type :=
  {U : Matrix ((Fin m → Q) × (A × (Fin m → Q))) ((Fin m → Q) × (A × (Fin m → Q))) ℂ //
      U ∈ unitaryGroup _ ℂ} ×
    {V : Matrix ((Fin m → Q) × (B × (Fin m → Q))) ((Fin m → Q) × (B × (Fin m → Q))) ℂ //
      V ∈ unitaryGroup _ ℂ}

/-- The decoders' unitary on the laboratories. -/
def RoutingDecoder.op (d : RoutingDecoder Q m A B) :
    Matrix (RoutingLab Q m A B) (RoutingLab Q m A B) ℂ :=
  aliceOp d.1.1 * bobOp d.2.1

variable (Q m) in
/-- **The routing decoder test** (`eq:w_T`): the decoders `d` act on the embedded pre-decoding
state `ρ`; the referee accepts the target string `z` if at most `r` rounds fail. -/
noncomputable def routingTest (r : ℕ) (z : Fin m → Bool) (d : RoutingDecoder Q m A B)
    (ρ : Matrix ((A × B) × (Fin m → Q)) ((A × B) × (Fin m → Q)) ℂ) : ℝ :=
  ∑ a ∈ ParallelStrategy.failurePatterns m r, effectScore (liftE (testCore z a))
    (d.op * (routingEmbed Q m A B * ρ * (routingEmbed Q m A B)ᴴ) * d.opᴴ)

omit [Nonempty Q] in
/-- The round tests over all failure patterns form a partition of unity. -/
theorem sum_testCore (z : Fin m → Bool) [Nonempty Q] :
    ∑ a, testCore (Q := Q) z a = 1 := by
  ext c c'
  simp only [Matrix.sum_apply, testCore, coreOp_apply]
  rw [← Fintype.prod_sum (fun i b => siteTest (Q := Q) (z i) b ((c.1.1 i, c.1.2 i), c.2 i)
    ((c'.1.1 i, c'.1.2 i), c'.2 i))]
  have h : ∀ i, ∑ b : Bool, siteTest (Q := Q) (z i) b ((c.1.1 i, c.1.2 i), c.2 i)
      ((c'.1.1 i, c'.1.2 i), c'.2 i) =
      (1 : Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ) ((c.1.1 i, c.1.2 i), c.2 i)
        ((c'.1.1 i, c'.1.2 i), c'.2 i) := fun i => by
    simp [siteTest]
  simp only [h]
  rw [← coreOp_apply, coreOp_one]

theorem isEffect_sum_testCore (z : Fin m → Bool) (F : Finset (Fin m → Bool)) :
    IsEffect (∑ a ∈ F, testCore (Q := Q) z a) := by
  refine ⟨posSemidef_sum _ fun a _ => (isEffect_testCore z a).1, ?_⟩
  have h : 1 - ∑ a ∈ F, testCore (Q := Q) z a = ∑ a ∈ Fᶜ, testCore z a := by
    rw [← sum_testCore z, ← Finset.sum_add_sum_compl F]
    abel
  rw [h]
  exact posSemidef_sum _ fun a _ => (isEffect_testCore z a).1

theorem isDecoderTest_routingTest (r : ℕ) (z : Fin m → Bool) :
    IsDecoderTest (routingTest Q m (A := A) (B := B) r z) := fun d => by
  set J := routingEmbed Q m A B
  set W := d.op
  set L := ∑ a ∈ ParallelStrategy.failurePatterns m r, liftE (EA := A × (Fin m → Q))
    (EB := B × (Fin m → Q)) (testCore (Q := Q) z a)
  have hL : IsEffect L := by
    have := isEffect_liftE (EA := A × (Fin m → Q)) (EB := B × (Fin m → Q))
      (isEffect_sum_testCore (Q := Q) z (ParallelStrategy.failurePatterns m r))
    rwa [liftE_sum] at this
  have hWJ : IsIsometry (W * J) := by
    change (W * J)ᴴ * (W * J) = 1
    have hW : Wᴴ * W = 1 := isIsometry_aliceOp_mul_bobOp d.1.2 d.2.2
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
    exact routingEmbed_isIsometry
  refine ⟨(W * J)ᴴ * L * (W * J), ⟨hL.1.conjTranspose_mul_mul_same _, ?_⟩, fun ρ => ?_⟩
  · have h : 1 - (W * J)ᴴ * L * (W * J) = (W * J)ᴴ * (1 - L) * (W * J) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, show (W * J)ᴴ * (W * J) = 1 from hWJ]
    rw [h]
    exact hL.2.conjTranspose_mul_mul_same _
  · have hcyc : ∀ X : Matrix (RoutingLab Q m A B) (RoutingLab Q m A B) ℂ,
        trace (X * (W * (J * ρ * Jᴴ) * Wᴴ)) = trace ((W * J)ᴴ * X * (W * J) * ρ) := fun X => by
      rw [conjTranspose_mul]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm]
      simp only [← Matrix.mul_assoc]
    rw [routingTest, ← BB84Game.effectScore_finsetSum, effectScore, effectScore, ← hcyc L]

variable (Q m) in
/-- The error-tolerant parallel cloning bound `Σ_{|a| ≤ r} ((1 + 1/√d)/2)^{m - |a|}`. -/
noncomputable def routingBound (r : ℕ) : ℝ :=
  ∑ a ∈ ParallelStrategy.failurePatterns m r,
    ((1 + (Real.sqrt (Fintype.card Q))⁻¹) / 2) ^ (m - (Finset.univ.filter fun i => a i = true).card)

omit [DecidableEq Q] [Nonempty Q] in
theorem routingBound_nonneg (r : ℕ) : 0 ≤ routingBound Q m r :=
  Finset.sum_nonneg fun _ _ => by positivity

omit [DecidableEq Q] [Nonempty Q] in
theorem routingBound_pos (r : ℕ) : 0 < routingBound Q m r := by
  have hmem : (fun _ => false) ∈ ParallelStrategy.failurePatterns m r := by
    simp [ParallelStrategy.failurePatterns]
  calc (0 : ℝ) < ((1 + (Real.sqrt (Fintype.card Q))⁻¹) / 2) ^
        (m - (Finset.univ.filter fun i => (fun (_ : Fin m) => false) i = true).card) := by
        positivity
    _ ≤ routingBound Q m r := Finset.single_le_sum (f := fun a =>
        ((1 + (Real.sqrt (Fintype.card Q))⁻¹) / 2) ^
          (m - (Finset.univ.filter fun i => a i = true).card)) (fun _ _ => by positivity) hmem

omit [DecidableEq Q] [Nonempty Q] in
theorem routingBound_zero :
    routingBound Q m 0 = ((1 + (Real.sqrt (Fintype.card Q))⁻¹) / 2) ^ m := by
  have h : ParallelStrategy.failurePatterns m 0 = {fun _ => false} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [ParallelStrategy.failurePatterns],
      fun a ha => ?_⟩
    have h0 := (Finset.mem_filter.mp ha).2
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    funext i
    simpa using h0 (Finset.mem_univ i)
  rw [routingBound, h, Finset.sum_singleton]
  simp

omit [DecidableEq Q] in
theorem routingBound_le_card (r : ℕ) :
    routingBound Q m r ≤ (ParallelStrategy.failurePatterns m r).card *
      ((1 + (Real.sqrt (Fintype.card Q))⁻¹) / 2) ^ (m - r) :=
  sum_failurePatterns_pow_le (by positivity) one_add_inv_sqrt_div_two_le_one r

/-- For qubits, `Σ_{|a| ≤ r} β^{m - |a|} ≤ (e^{h(γ)} 2^γ β)^m = μ_γ^m` when `r ≤ γ m`. -/
theorem routingBound_le_mu {r : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 2)
    (hr : (r : ℝ) ≤ γ * m) :
    routingBound (Fin 2) m r ≤
      (Real.exp (Real.binEntropy γ) * (2 : ℝ) ^ γ * BB84Game.beta) ^ m := by
  have h := routingBound_le_card (Q := Fin 2) (m := m) r
  have hβ : (1 + (Real.sqrt (Fintype.card (Fin 2)))⁻¹) / 2 = BB84Game.beta := by
    simp [BB84Game.beta]
  rw [hβ] at h
  exact h.trans (card_failurePatterns_mul_beta_pow_le hγ0 hγ hr)

/-- **The parallel routing label-game bound**: for every density matrix the decoder-optimized
acceptance probabilities satisfy `2^{-m} Σ_z s_z(ρ) ≤ Σ_{|a| ≤ r} ((1 + 1/√d)/2)^{m - |a|}`. -/
theorem isLabelGameBound_routingTest (r : ℕ) :
    IsLabelGameBound (routingTest Q m (A := A) (B := B) r) (routingBound Q m r) := by
  refine IsLabelGameBound.of_forall (isDecoderTest_routingTest r) (routingBound_nonneg r)
    fun ρ hρ hρ1 g => ?_
  set J := routingEmbed Q m A B
  let S : ParallelStrategy Q m :=
    { EA := A × (Fin m → Q)
      EB := B × (Fin m → Q)
      state := J * ρ * Jᴴ
      posSemidef := hρ.mul_mul_conjTranspose_same J
      trace_eq := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          show Jᴴ * J = 1 from routingEmbed_isIsometry, Matrix.one_mul, hρ1]
      encA := fun z => (g z).1.1
      encB := fun z => (g z).2.1
      encA_unitary := fun z => (g z).1.2
      encB_unitary := fun z => (g z).2.2 }
  have h := S.robustValue_le r
  rw [ParallelStrategy.robustValue] at h
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  exact h

end Test

end NLQC.Core.CloningGame

/-! ### Parallel f-routing at a qubit budget -/

namespace NLQC.Core.ParallelWorkspace

open Matrix NLQC NLQC.Math NLQC.Core.DecoderScore NLQC.Core.CloningGame

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- **A `q`-qubit strategy for `QPV^{f,m}_rout`** with message partition `p`: qubit workspaces
split as in `ParallelBB84Strategy`, the referee's `m` qubits (halves of EPR pairs, arbitrary
here), and unitary decoders on fresh output registers. -/
abbrev ParallelRoutingStrategy (X Y : Type) (q m : ℕ) (p : BoundedWorkspacePartition q) : Type :=
  Strategy X Y (Fin m → Fin 2) (Fin (2 ^ (q - p.1))) (Fin (2 ^ (p.1 : ℕ))) (Fin (2 ^ (q - p.2)))
    (Fin (2 ^ (p.2 : ℕ)))
    (RoutingDecoder (Fin 2) m (Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.2 : ℕ)))
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.1 : ℕ))))

/-- The average acceptance probability for the target function `f : X × Y → {0,1}^m` when at
most `r` rounds may fail. -/
noncomputable def ParallelRoutingStrategy.avgAccept {q m : ℕ} {p : BoundedWorkspacePartition q}
    (S : ParallelRoutingStrategy X Y q m p) (r : ℕ) (f : X × Y → (Fin m → Bool)) : ℝ :=
  S.avgSuccess (routingTest (Fin 2) m r) f

/-- Some `q`-qubit routing strategy with partition `p` is accepted with probability `> t`. -/
def ParallelRoutingBeatsAt (q m r : ℕ) (p : BoundedWorkspacePartition q)
    (f : X × Y → (Fin m → Bool)) (t : ℝ) : Prop :=
  ∃ S : ParallelRoutingStrategy X Y q m p, t < S.avgAccept r f

/-- Some `q`-qubit routing strategy (any partition) is accepted with probability `> t`. -/
def ParallelRoutingBeats (q m r : ℕ) (f : X × Y → (Fin m → Bool)) (t : ℝ) : Prop :=
  ∃ p : BoundedWorkspacePartition q, ParallelRoutingBeatsAt q m r p f t

/-- **The parallel f-routing random-function theorem at a fixed partition** (multiplicative form,
`b = Σ_{|a| ≤ r} β^{m - |a|}`). -/
theorem labelFunctionProb_parallelRoutingBeatsAt_le_mgf {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q m r : ℕ) (p : BoundedWorkspacePartition q) {δ lam : ℝ}
    (hδ : 0 < δ) (hlam : 0 ≤ lam) (t : ℝ) :
    labelFunctionProb (fun f => ParallelRoutingBeatsAt (X := X) (Y := Y) q m r p f (t + 3 * δ)) ≤
      min 1 (Real.exp (parallelNetExponent n q m δ - 4 ^ n * (lam * t -
        routingBound (Fin 2) m r * (Real.exp lam - 1)))) := by
  have h := labelFunctionProb_exists_avgSuccess_ge_le_mgf (X := X) (Y := Y)
    (R := Fin m → Fin 2) (KA := Fin (2 ^ (q - p.1))) (MA := Fin (2 ^ (p.1 : ℕ)))
    (KB := Fin (2 ^ (q - p.2))) (MB := Fin (2 ^ (p.2 : ℕ))) (Z := Fin m → Bool)
    (isLabelGameBound_routingTest r) hδ hlam t
  rw [netBound_atBudget_eq_exp hX hY q m p hδ, ← Real.exp_add, Fintype.card_prod, hX, hY] at h
  refine (labelFunctionProb_mono fun f hf => ?_).trans (h.trans (le_of_eq ?_))
  · obtain ⟨S, hS⟩ := hf
    exact ⟨S, hS.le⟩
  · congr 2
    push_cast
    rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
    ring

/-- **All partitions, relative-entropy form** (`b = Σ_{|a| ≤ r} β^{m - |a|} ≤ t`). -/
theorem labelFunctionProb_parallelRoutingBeats_le_rel {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q m r : ℕ) {δ t : ℝ} (hδ : 0 < δ)
    (ht : routingBound (Fin 2) m r ≤ t) :
    labelFunctionProb (fun f => ParallelRoutingBeats (X := X) (Y := Y) q m r f (t + 3 * δ)) ≤
      boundedWorkspacePartitionCount q *
        Real.exp (parallelNetExponent n q m δ - 4 ^ n *
          (t * Real.log (t / routingBound (Fin 2) m r) - t + routingBound (Fin 2) m r)) := by
  have hb0 : 0 < routingBound (Fin 2) m r := routingBound_pos r
  have ht0 : 0 < t := hb0.trans_le ht
  have hlam : 0 ≤ Real.log (t / routingBound (Fin 2) m r) :=
    Real.log_nonneg ((one_le_div hb0).mpr ht)
  refine (labelFunctionProb_exists_le _).trans ?_
  calc ∑ p : BoundedWorkspacePartition q, labelFunctionProb (fun f =>
        ParallelRoutingBeatsAt (X := X) (Y := Y) q m r p f (t + 3 * δ))
      ≤ ∑ _p : BoundedWorkspacePartition q, Real.exp (parallelNetExponent n q m δ - 4 ^ n *
          (t * Real.log (t / routingBound (Fin 2) m r) - t + routingBound (Fin 2) m r)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        refine (labelFunctionProb_parallelRoutingBeatsAt_le_mgf hX hY q m r p hδ hlam t).trans
          ((min_le_right _ _).trans (le_of_eq ?_))
        rw [Real.exp_log (div_pos ht0 hb0),
          show Real.log (t / routingBound (Fin 2) m r) * t - routingBound (Fin 2) m r *
            (t / routingBound (Fin 2) m r - 1) = t * Real.log (t / routingBound (Fin 2) m r) - t +
              routingBound (Fin 2) m r by field_simp; ring]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, card_boundedWorkspacePartition, nsmul_eq_mul]

/-- **Exponentially small soundness for parallel f-routing with an explicit qubit condition**:
with `b = Σ_{|a| ≤ r} β^{m - |a|}` (`≤ |B_r| β^{m - r}`), `e² b ≤ t ≤ 1`, `m ≤ n` and
`2q + k ≤ n` with `14 ln(1 + 6/t)/t ≤ 2^k`, all but a fraction `exp(-4^n t/2)` of the target
functions accept every `q`-qubit strategy with average probability at most `2t`. -/
theorem labelFunctionProb_parallelRoutingBeats_le_of_pow {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q m r k : ℕ) (hmn : m ≤ n) (hq : 2 * q + k ≤ n) {t : ℝ}
    (ht1 : t ≤ 1) (htb : Real.exp 2 * routingBound (Fin 2) m r ≤ t)
    (hk : 14 * Real.log (1 + 6 / t) / t ≤ 2 ^ k) :
    labelFunctionProb (fun f => ParallelRoutingBeats (X := X) (Y := Y) q m r f (2 * t)) ≤
      Real.exp (-(4 ^ n * t / 2)) := by
  have hb0 : 0 < routingBound (Fin 2) m r := routingBound_pos r
  have hbt : routingBound (Fin 2) m r ≤ t := le_trans (le_mul_of_one_le_left hb0.le
    (Real.one_le_exp (by norm_num))) htb
  have ht0 : 0 < t := hb0.trans_le hbt
  have h := labelFunctionProb_parallelRoutingBeats_le_rel hX hY q m r (δ := t / 3)
    (by positivity) hbt (X := X) (Y := Y)
  rw [show t + 3 * (t / 3) = 2 * t by ring] at h
  exact h.trans (partitionCount_mul_exp_rel_le hmn hq hb0 ht1 htb hk)

end NLQC.Core.ParallelWorkspace
