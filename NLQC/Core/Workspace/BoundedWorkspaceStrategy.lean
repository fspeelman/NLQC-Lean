module

public import NLQC.Core.Protocols.QubitBases
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

/-!
# Bounded coherent-workspace strategies and their success scores
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker ComplexOrder

/-! ### The exchange round and the tests -/

namespace BoundedWorkspace

section Round

variable {WA WB KA MA KB MB OA OB EA EB : Type}
  [Fintype WA] [Fintype WB] [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [Fintype OA] [Fintype OB] [Fintype EA] [Fintype EB]
  [DecidableEq WA] [DecidableEq WB] [DecidableEq KA] [DecidableEq MA] [DecidableEq KB]
  [DecidableEq MB] [DecidableEq OA] [DecidableEq OB] [DecidableEq EA] [DecidableEq EB]

/-- **One exchange round after a first stage.** Alice applies `A : W_A → K_A ⊗ M_A`, Bob
`B : W_B → K_B ⊗ M_B`; they exchange `M_A` and `M_B` simultaneously; Alice applies the
Stinespring matrix `D_A` to `K_A ⊗ M_B`, Bob `D_B` to `K_B ⊗ M_A`; the final environments are
discarded. -/
noncomputable def exchangeRound (A : Matrix (KA × MA) WA ℂ) (B : Matrix (KB × MB) WB ℂ)
    (DA : Matrix (OA × EA) (KA × MB) ℂ) (DB : Matrix (OB × EB) (KB × MA) ℂ) :
    Matrix (WA × WB) (WA × WB) ℂ →ₗ[ℂ] Matrix (OA × OB) (OA × OB) ℂ :=
  (kronMap (channelOf DA) (channelOf DB)).comp
    ((reindexMap (exchangeEquiv KA MA KB MB).symm).comp (adConj (A ⊗ₖ B)))

omit [DecidableEq EA] [DecidableEq EB] in
theorem isChannel_exchangeRound {A : Matrix (KA × MA) WA ℂ} {B : Matrix (KB × MB) WB ℂ}
    {DA : Matrix (OA × EA) (KA × MB) ℂ} {DB : Matrix (OB × EB) (KB × MA) ℂ}
    (hA : IsIsometry A) (hB : IsIsometry B) (hDA : IsIsometry DA) (hDB : IsIsometry DB) :
    IsChannel (exchangeRound A B DA DB) :=
  ((isChannel_channelOf hDA).kronMap (isChannel_channelOf hDB)).comp
    ((isChannel_reindexMap _).comp (isChannel_adConj (hA.kronecker hB)))

end Round

/-- The output-and-reference index `((O_A, O_B), R)` of the qubit tests. -/
abbrev TestIndex := (Fin 2 × Fin 2) × Fin 2

/-- **The routing Bell test.** For `b = false` the projector `|Ω⟩⟨Ω|_{O_A R} ⊗ 1_{O_B}`,
for `b = true` the projector `|Ω⟩⟨Ω|_{O_B R} ⊗ 1_{O_A}`, `Ω = (|00⟩ + |11⟩)/√2`. -/
noncomputable def routeTest (b : Bool) : Matrix TestIndex TestIndex ℂ :=
  Matrix.of fun p q =>
    if b then (if p.1.1 = q.1.1 ∧ p.1.2 = p.2 ∧ q.1.2 = q.2 then 1 / 2 else 0)
    else (if p.1.2 = q.1.2 ∧ p.1.1 = p.2 ∧ q.1.1 = q.2 then 1 / 2 else 0)

/-- **The BB84 test.** `Σ_b |b b⟩⟨b b|_{O_A O_B} ⊗ |θ_b⟩⟨θ_b|_R` for the computational
(`θ = false`) or Hadamard (`θ = true`) basis `|θ_b⟩ = qubitBasis θ b`: the referee's outcome
on `R` and both computational-basis readouts agree. -/
noncomputable def bb84Test (θ : Bool) : Matrix TestIndex TestIndex ℂ :=
  Matrix.of fun p q => ∑ b : Fin 2,
    if p.1 = (b, b) ∧ q.1 = (b, b) then qubitBasis θ b p.2 * star (qubitBasis θ b q.2) else 0

/-- **The score of a test**: `Re Tr(T ρ)`. -/
noncomputable def testScore {ι : Type} [Fintype ι] (T ρ : Matrix ι ι ℂ) : ℝ :=
  (trace (T * ρ)).re

section Score

variable {ι : Type} [Fintype ι]

theorem testScore_add (T ρ σ : Matrix ι ι ℂ) :
    testScore T (ρ + σ) = testScore T ρ + testScore T σ := by
  simp [testScore, Matrix.mul_add, trace_add]

theorem testScore_smul (T ρ : Matrix ι ι ℂ) (r : ℝ) :
    testScore T ((r : ℂ) • ρ) = r * testScore T ρ := by
  simp [testScore, Matrix.mul_smul, trace_smul]

theorem testScore_routeTest_false (ρ : Matrix TestIndex TestIndex ℂ) :
    testScore (routeTest false) ρ =
      (1 / 2) * ∑ a : Fin 2, ∑ a' : Fin 2, ∑ o : Fin 2, (ρ ((a', o), a') ((a, o), a)).re := by
  simp only [testScore, trace, diag, Matrix.mul_apply, routeTest, Matrix.of_apply,
    Bool.false_eq_true, ↓reduceIte, Fintype.sum_prod_type, ite_mul, zero_mul, ite_and]
  simp [Finset.sum_ite_eq, Fin.sum_univ_two]
  ring

end Score

/-- **Average over uniform classical inputs.** -/
noncomputable def inputAverage {X Y : Type} [Fintype X] [Fintype Y] (s : X → Y → ℝ) : ℝ :=
  ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ * ∑ x, ∑ y, s x y

/-- **The probability of an event over a uniformly random `f : X → Y → Bool`**: the fraction
of the `2^{|X| |Y|}` truth tables in the event. -/
noncomputable def uniformFunctionProb {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (E : (X → Y → Bool) → Prop) : ℝ :=
  open Classical in
  ((Finset.univ.filter E).card : ℝ) / (Fintype.card (X → Y → Bool) : ℝ)

/-- **Union bound** for `uniformFunctionProb`. -/
theorem uniformFunctionProb_exists_le {X Y ι : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype ι] (E : ι → (X → Y → Bool) → Prop) :
    uniformFunctionProb (fun f => ∃ i, E i f) ≤ ∑ i, uniformFunctionProb (E i) := by
  classical
  unfold uniformFunctionProb
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (Finset.univ.filter fun f : X → Y → Bool => ∃ i, E i f) ⊆
      Finset.univ.biUnion fun i => Finset.univ.filter (E i) := by
    intro f hf
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hf).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨by simp, hi⟩⟩
  have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h' : ((Finset.univ.filter fun f : X → Y → Bool => ∃ i, E i f).card : ℝ) ≤
      ((∑ i, (Finset.univ.filter (E i)).card : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  convert h' using 3
  ext f
  simp

/-! ### Convexity at fixed dimension -/

section Convexity

variable {n : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem map_finsetSum_of_add {F : Matrix n n ℂ → ℝ} (hadd : ∀ X Y, F (X + Y) = F X + F Y)
    {ι : Type} (s : Finset ι) (X : ι → Matrix n n ℂ) : F (∑ i ∈ s, X i) = ∑ i ∈ s, F (X i) :=
  map_sum (AddMonoidHom.mk' F hadd) X s

omit [DecidableEq n] in
/-- **Pure-state bounds extend to mixed states of the same dimension.** A functional that is
additive and real-homogeneous and is at most `c` on every pure state is at most `c` on every
density matrix: decompose `ρ = Σ_j |w_j⟩⟨w_j|` and rescale. No purification is used. -/
theorem le_of_forall_pure {F : Matrix n n ℂ → ℝ} (hadd : ∀ X Y, F (X + Y) = F X + F Y)
    (hsmul : ∀ (r : ℝ) X, F ((r : ℂ) • X) = r * F X) {c : ℝ}
    (hpure : ∀ ψ : n → ℂ, IsUnitVector ψ → F (vecMulVec ψ (star ψ)) ≤ c)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : F ρ ≤ c := by
  obtain ⟨m, w, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ
  set s : Fin m → ℝ := fun j => ∑ i, Complex.normSq (w j i)
  have hs0 : ∀ j, 0 ≤ s j := fun j => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have htrace : ∀ j, (vecMulVec (w j) (star (w j))).trace = (s j : ℂ) := fun j => by
    simp only [trace, diag, vecMulVec_apply, Pi.star_apply, s, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.mul_conj (w j i)
  have hsum : ∑ j, s j = 1 := by
    have h := congrArg Complex.re htr
    rw [trace_sum, Complex.re_sum] at h
    simpa only [htrace, Complex.ofReal_re, Complex.one_re] using h
  have hF0 : F 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    linarith
  have hj : ∀ j, F (vecMulVec (w j) (star (w j))) ≤ c * s j := fun j => by
    rcases (hs0 j).eq_or_lt with h0 | hpos
    · have hw : w j = 0 := by
        funext i
        have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (w j i)).mp
          h0.symm i (Finset.mem_univ i)
        simpa using this
      rw [hw, ← h0]
      simp [hF0]
    · set r : ℝ := (√(s j))⁻¹
      have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
      have hrr : r * r * s j = 1 := by
        simp only [r]
        rw [← mul_inv, Real.mul_self_sqrt (hs0 j), inv_mul_cancel₀ hpos.ne']
      set ψ : n → ℂ := fun i => (r : ℂ) * w j i
      have hψ : IsUnitVector ψ := by
        unfold IsUnitVector
        simp only [ψ, Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
        exact hrr
      have hvec : vecMulVec (w j) (star (w j)) = ((s j : ℝ) : ℂ) • vecMulVec ψ (star ψ) := by
        ext i i'
        simp only [vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul, ψ,
          star_mul', Complex.star_def, Complex.conj_ofReal]
        have hc : ((s j : ℝ) : ℂ) * ((r : ℂ) * (r : ℂ)) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_comm, hrr, Complex.ofReal_one]
        linear_combination (w j i * (starRingEnd ℂ) (w j i')) * hc.symm
      rw [hvec, hsmul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hpure ψ hψ) (hs0 j)
  rw [map_finsetSum_of_add hadd]
  calc ∑ j, F (vecMulVec (w j) (star (w j))) ≤ ∑ j, c * s j := Finset.sum_le_sum fun j _ => hj j
    _ = c := by rw [← Finset.mul_sum, hsum, mul_one]

/-- **Convex combinations**: a weighted average of values `≤ c` is `≤ c`. -/
theorem sum_mul_le_of_le {ι : Type} [Fintype ι] {p a : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {c : ℝ} (ha : ∀ i, a i ≤ c) : ∑ i, p i * a i ≤ c := by
  calc ∑ i, p i * a i ≤ ∑ i, p i * c :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hp i)
    _ = c := by rw [← Finset.sum_mul, hp1, one_mul]

end Convexity

end BoundedWorkspace

open BoundedWorkspace

/-! ### The strategy -/

/-- **A bounded coherent-workspace strategy** (BCS `defi:strategy`): a normalized pure state on
the workspaces and the reference qubit, first-stage unitaries `U_x`, `V_y` on the whole
workspaces `K_A × M_A` and `K_B × M_B` (fixed retained/message partitions), one simultaneous
exchange of `M_A` and `M_B`, and final isometric decoders depending on both inputs. -/
structure BoundedWorkspaceStrategy (X Y KA MA KB MB OA OB : Type) [Fintype KA] [Fintype MA]
    [Fintype KB] [Fintype MB] [Fintype OA] [Fintype OB] [DecidableEq KA] [DecidableEq MA]
    [DecidableEq KB] [DecidableEq MB] [DecidableEq OA] [DecidableEq OB] where
  /-- Alice's final environment (discarded, not charged). -/
  EA : Type
  /-- Bob's final environment (discarded, not charged). -/
  EB : Type
  [fEA : Fintype EA]
  [fEB : Fintype EB]
  [dEA : DecidableEq EA]
  [dEB : DecidableEq EB]
  /-- The initial state on Alice's workspace, Bob's workspace and the reference qubit. -/
  state : ((KA × MA) × (KB × MB)) × Fin 2 → ℂ
  state_unit : IsUnitVector state
  /-- Alice's first-stage unitary `U_x` on her whole workspace. -/
  encA : X → Matrix (KA × MA) (KA × MA) ℂ
  /-- Bob's first-stage unitary `V_y` on his whole workspace. -/
  encB : Y → Matrix (KB × MB) (KB × MB) ℂ
  /-- Alice's final decoder on `K_A × M_B`. -/
  decA : X → Y → Matrix (OA × EA) (KA × MB) ℂ
  /-- Bob's final decoder on `K_B × M_A`. -/
  decB : X → Y → Matrix (OB × EB) (KB × MA) ℂ
  encA_unitary : ∀ x, IsIsometry (encA x)
  encB_unitary : ∀ y, IsIsometry (encB y)
  decA_isometry : ∀ x y, IsIsometry (decA x y)
  decB_isometry : ∀ x y, IsIsometry (decB x y)

attribute [instance] BoundedWorkspaceStrategy.fEA BoundedWorkspaceStrategy.fEB
  BoundedWorkspaceStrategy.dEA BoundedWorkspaceStrategy.dEB

namespace BoundedWorkspaceStrategy

variable {X Y KA MA KB MB OA OB : Type} [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [Fintype OA] [Fintype OB] [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]
  [DecidableEq OA] [DecidableEq OB]

/-- The channel on the workspaces for inputs `(x, y)`. -/
noncomputable def channel (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (x : X) (y : Y) :
    Matrix ((KA × MA) × (KB × MB)) ((KA × MA) × (KB × MB)) ℂ →ₗ[ℂ]
      Matrix (OA × OB) (OA × OB) ℂ :=
  exchangeRound (S.encA x) (S.encB y) (S.decA x y) (S.decB x y)

theorem isChannel_channel (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (x : X) (y : Y) :
    IsChannel (S.channel x y) :=
  isChannel_exchangeRound (S.encA_unitary x) (S.encB_unitary y) (S.decA_isometry x y)
    (S.decB_isometry x y)

/-- The initial density matrix `|ψ⟩⟨ψ|`. -/
def initialState (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) :
    Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ :=
  vecMulVec S.state (star S.state)

/-- The final state on the outputs and the reference for an initial density matrix `ρ`
(possibly mixed): `(channel x y ⊗ id_R)(ρ)`. -/
noncomputable def finalStateOf (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (x : X)
    (y : Y) (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) :
    Matrix ((OA × OB) × Fin 2) ((OA × OB) × Fin 2) ℂ :=
  amplify (S.channel x y) (Fin 2) ρ

/-- The final state of the strategy's own pure initial state. -/
noncomputable def finalState (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (x : X)
    (y : Y) : Matrix ((OA × OB) × Fin 2) ((OA × OB) × Fin 2) ℂ :=
  S.finalStateOf x y S.initialState

/-- The same first stage and decoders with another normalized initial state. -/
def withState (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB)
    (ψ : ((KA × MA) × (KB × MB)) × Fin 2 → ℂ) (hψ : IsUnitVector ψ) :
    BoundedWorkspaceStrategy X Y KA MA KB MB OA OB :=
  { S with state := ψ, state_unit := hψ }

theorem finalState_withState (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB)
    (ψ : ((KA × MA) × (KB × MB)) × Fin 2 → ℂ) (hψ : IsUnitVector ψ) (x : X) (y : Y) :
    (S.withState ψ hψ).finalState x y = S.finalStateOf x y (vecMulVec ψ (star ψ)) := rfl

/-! ### The classically controlled LOSQC protocol of a strategy -/

/-- The strategy as a classically controlled one-round LOSQC protocol (`ControlledNLQC`) whose
quantum inputs are the whole workspaces and whose resource is trivial. -/
noncomputable def toControlledNLQC (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) :
    ControlledNLQC X Y (KA × MA) (KB × MB) OA OB where
  RA := Unit
  RB := Unit
  KA := KA
  KB := KB
  MA := MA
  MB := MB
  EA := S.EA
  EB := S.EB
  resource _ := 1
  resource_unit := by simp [IsUnitVector]
  encA x := (S.encA x).submatrix id (Equiv.prodPUnit (KA × MA))
  encB y := (S.encB y).submatrix id (Equiv.prodPUnit (KB × MB))
  decA := S.decA
  decB := S.decB
  encA_isometry x := (S.encA_unitary x).submatrix_equiv (Equiv.refl _) _
  encB_isometry y := (S.encB_unitary y).submatrix_equiv (Equiv.refl _) _
  decA_isometry := S.decA_isometry
  decB_isometry := S.decB_isometry

theorem kronecker_submatrix_prodPUnit_mul_insertResource {WA WB K L : Type} [Fintype WA]
    [Fintype WB] [DecidableEq WA] [DecidableEq WB] (A : Matrix K WA ℂ) (B : Matrix L WB ℂ) :
    (A.submatrix id (Equiv.prodPUnit WA) ⊗ₖ B.submatrix id (Equiv.prodPUnit WB)) *
        insertResource WA WB (fun _ : Unit × Unit => (1 : ℂ)) = A ⊗ₖ B := by
  ext ⟨k, l⟩ ⟨a, b⟩
  simp [Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type]

/-- **The strategy's channel is the channel of its LOSQC protocol.** -/
theorem channel_toControlledNLQC (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (x : X)
    (y : Y) : S.toControlledNLQC.channel x y = S.channel x y := by
  rw [ControlledNLQC.channel_eq_comp, adConj_comp_adConj]
  change (kronMap (channelOf (S.decA x y)) (channelOf (S.decB x y))).comp
    ((reindexMap (exchangeEquiv KA MA KB MB).symm).comp
      (adConj (((S.encA x).submatrix id (Equiv.prodPUnit (KA × MA)) ⊗ₖ
        (S.encB y).submatrix id (Equiv.prodPUnit (KB × MB))) *
          insertResource (KA × MA) (KB × MB) (fun _ : Unit × Unit => (1 : ℂ))))) = _
  rw [kronecker_submatrix_prodPUnit_mul_insertResource]
  rfl

/-! ### Success scores -/

section Scores

variable [Fintype X] [Fintype Y]
variable (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2)) (f : X → Y → Bool)

/-- **(1) Routing Bell-test success** on inputs `(x, y)` from the initial density matrix `ρ`. -/
noncomputable def routeSuccessOf (x : X) (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) : ℝ :=
  testScore (routeTest (f x y)) (S.finalStateOf x y ρ)

/-- **(2) BB84 success** on inputs `(x, y)` from the initial density matrix `ρ`: both
attackers output the referee's outcome in the basis `f x y`. -/
noncomputable def bb84SuccessOf (x : X) (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) : ℝ :=
  testScore (bb84Test (f x y)) (S.finalStateOf x y ρ)

/-- **(1) Routing Bell-test success** of the strategy on inputs `(x, y)`. -/
noncomputable def routeSuccess (x : X) (y : Y) : ℝ := S.routeSuccessOf f x y S.initialState

/-- **(2) BB84 success** of the strategy on inputs `(x, y)`. -/
noncomputable def bb84Success (x : X) (y : Y) : ℝ := S.bb84SuccessOf f x y S.initialState

/-- **(4) Average routing success** over uniform inputs. -/
noncomputable def avgRouteSuccess : ℝ := inputAverage (S.routeSuccess f)

/-- **(4) Average BB84 success** over uniform inputs. -/
noncomputable def avgBB84Success : ℝ := inputAverage (S.bb84Success f)

/-- Average routing success from a (possibly mixed) initial density matrix. -/
noncomputable def avgRouteSuccessOf
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) : ℝ :=
  inputAverage fun x y => S.routeSuccessOf f x y ρ

/-- Average BB84 success from a (possibly mixed) initial density matrix. -/
noncomputable def avgBB84SuccessOf
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) : ℝ :=
  inputAverage fun x y => S.bb84SuccessOf f x y ρ

omit [Fintype X] [Fintype Y] in
theorem routeSuccess_withState (ψ : ((KA × MA) × (KB × MB)) × Fin 2 → ℂ)
    (hψ : IsUnitVector ψ) (x : X) (y : Y) :
    (S.withState ψ hψ).routeSuccess f x y = S.routeSuccessOf f x y (vecMulVec ψ (star ψ)) :=
  rfl

omit [Fintype X] [Fintype Y] in
theorem bb84Success_withState (ψ : ((KA × MA) × (KB × MB)) × Fin 2 → ℂ)
    (hψ : IsUnitVector ψ) (x : X) (y : Y) :
    (S.withState ψ hψ).bb84Success f x y = S.bb84SuccessOf f x y (vecMulVec ψ (star ψ)) :=
  rfl

/-- `inputAverage` of a pointwise additive and real-homogeneous family is additive and
real-homogeneous. -/
theorem inputAverage_add_smul {n : Type} [Fintype n] (F : X → Y → Matrix n n ℂ → ℝ)
    (hadd : ∀ x y X' Y', F x y (X' + Y') = F x y X' + F x y Y')
    (hsmul : ∀ x y (r : ℝ) X', F x y ((r : ℂ) • X') = r * F x y X') :
    (∀ X' Y', inputAverage (fun x y => F x y (X' + Y')) =
      inputAverage (fun x y => F x y X') + inputAverage (fun x y => F x y Y')) ∧
    (∀ (r : ℝ) X', inputAverage (fun x y => F x y ((r : ℂ) • X')) =
      r * inputAverage (fun x y => F x y X')) := by
  refine ⟨fun X' Y' => ?_, fun r X' => ?_⟩
  · simp only [inputAverage, hadd, Finset.sum_add_distrib, mul_add]
  · simp only [inputAverage, hsmul, ← Finset.mul_sum]
    ring

/-- **Mixed initial states (routing).** If every pure initial state of the same dimension,
with the same first stage and decoders, has average routing success at most `c`, so does
every mixed initial state (`rmk:random-does-not-help`). -/
theorem avgRouteSuccessOf_le_of_pure {c : ℝ}
    (h : ∀ ψ hψ, (S.withState ψ hψ).avgRouteSuccess f ≤ c)
    {ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : S.avgRouteSuccessOf f ρ ≤ c := by
  have hp := inputAverage_add_smul (fun x y ρ => S.routeSuccessOf f x y ρ)
    (fun x y X' Y' => by simp only [routeSuccessOf, finalStateOf, map_add, testScore_add])
    (fun x y r X' => by simp only [routeSuccessOf, finalStateOf, map_smul, testScore_smul])
  exact le_of_forall_pure hp.1 hp.2 (fun ψ hψ => h ψ hψ) hρ htr

/-- **Mixed initial states (BB84).** -/
theorem avgBB84SuccessOf_le_of_pure {c : ℝ}
    (h : ∀ ψ hψ, (S.withState ψ hψ).avgBB84Success f ≤ c)
    {ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : S.avgBB84SuccessOf f ρ ≤ c := by
  have hp := inputAverage_add_smul (fun x y ρ => S.bb84SuccessOf f x y ρ)
    (fun x y X' Y' => by simp only [bb84SuccessOf, finalStateOf, map_add, testScore_add])
    (fun x y r X' => by simp only [bb84SuccessOf, finalStateOf, map_smul, testScore_smul])
  exact le_of_forall_pure hp.1 hp.2 (fun ψ hψ => h ψ hψ) hρ htr

end Scores

/-- **Shared randomness (routing).** A convex combination of strategies with the same register
types, each with average routing success at most `c`, has average success at most `c`. -/
theorem sum_mul_avgRouteSuccess_le [Fintype X] [Fintype Y] {ι : Type} [Fintype ι]
    (S : ι → BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2)) (f : X → Y → Bool)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {c : ℝ}
    (h : ∀ i, (S i).avgRouteSuccess f ≤ c) : ∑ i, p i * (S i).avgRouteSuccess f ≤ c :=
  sum_mul_le_of_le hp hp1 h

/-- **Shared randomness (BB84).** -/
theorem sum_mul_avgBB84Success_le [Fintype X] [Fintype Y] {ι : Type} [Fintype ι]
    (S : ι → BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2)) (f : X → Y → Bool)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {c : ℝ}
    (h : ∀ i, (S i).avgBB84Success f ≤ c) : ∑ i, p i * (S i).avgBB84Success f ≤ c :=
  sum_mul_le_of_le hp hp1 h

end BoundedWorkspaceStrategy

/-! ### Qubit budgets -/

/-- The message-qubit numbers `(m_A, m_B) ∈ {0, …, q}²` at a budget of `q` qubits per
laboratory: Alice keeps `q - m_A` qubits and sends `m_A`, Bob keeps `q - m_B` and sends
`m_B`. -/
abbrev BoundedWorkspacePartition (q : ℕ) := Fin (q + 1) × Fin (q + 1)

/-- The number `L(q) = (q + 1)²` of partitions at budget `q`. -/
def boundedWorkspacePartitionCount (q : ℕ) : ℕ := (q + 1) ^ 2

theorem card_boundedWorkspacePartition (q : ℕ) :
    Fintype.card (BoundedWorkspacePartition q) = boundedWorkspacePartitionCount q := by
  simp [boundedWorkspacePartitionCount, sq]

/-- **The strategies at budget `q` with partition `p`**: Alice's workspace is
`2^(q - m_A) × 2^(m_A)`, Bob's `2^(q - m_B) × 2^(m_B)`, outputs are qubits. -/
abbrev BoundedWorkspaceStrategy.AtBudget (X Y : Type) (q : ℕ) (p : BoundedWorkspacePartition q) :=
  BoundedWorkspaceStrategy X Y (Fin (2 ^ (q - p.1))) (Fin (2 ^ (p.1 : ℕ))) (Fin (2 ^ (q - p.2)))
    (Fin (2 ^ (p.2 : ℕ))) (Fin 2) (Fin 2)

/-- Alice's workspace at budget `q` has dimension `2^q` for every partition. -/
theorem card_boundedWorkspaceA_atBudget (q : ℕ) (p : BoundedWorkspacePartition q) :
    Fintype.card (Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.1 : ℕ))) = 2 ^ q := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_add,
    Nat.sub_add_cancel (Nat.lt_succ_iff.mp p.1.isLt)]

/-- Bob's workspace at budget `q` has dimension `2^q` for every partition. -/
theorem card_boundedWorkspaceB_atBudget (q : ℕ) (p : BoundedWorkspacePartition q) :
    Fintype.card (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.2 : ℕ))) = 2 ^ q := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_add,
    Nat.sub_add_cancel (Nat.lt_succ_iff.mp p.2.isLt)]

namespace BoundedWorkspace

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- **Some budget-`q` strategy with partition `p` has average routing success `> s`.** -/
def RouteBeatsAt (q : ℕ) (p : BoundedWorkspacePartition q) (f : X → Y → Bool) (s : ℝ) : Prop :=
  ∃ S : BoundedWorkspaceStrategy.AtBudget X Y q p, s < S.avgRouteSuccess f

/-- **Some budget-`q` strategy with partition `p` has average BB84 success `> s`.** -/
def BB84BeatsAt (q : ℕ) (p : BoundedWorkspacePartition q) (f : X → Y → Bool) (s : ℝ) : Prop :=
  ∃ S : BoundedWorkspaceStrategy.AtBudget X Y q p, s < S.avgBB84Success f

/-- **Some budget-`q` strategy (any partition) has average routing success `> s`.** -/
def RouteBeats (q : ℕ) (f : X → Y → Bool) (s : ℝ) : Prop :=
  ∃ p : BoundedWorkspacePartition q, RouteBeatsAt q p f s

/-- **Some budget-`q` strategy (any partition) has average BB84 success `> s`.** -/
def BB84Beats (q : ℕ) (f : X → Y → Bool) (s : ℝ) : Prop :=
  ∃ p : BoundedWorkspacePartition q, BB84BeatsAt q p f s

/-- **Union over partitions (routing)**: fixed-partition failure probabilities at most `ε`
give failure probability at most `L(q) ε` over all partitions. -/
theorem uniformFunctionProb_routeBeats_le (q : ℕ) (s ε : ℝ)
    (h : ∀ p, uniformFunctionProb (fun f : X → Y → Bool => RouteBeatsAt q p f s) ≤ ε) :
    uniformFunctionProb (fun f : X → Y → Bool => RouteBeats q f s) ≤
      boundedWorkspacePartitionCount q * ε := by
  refine (uniformFunctionProb_exists_le _).trans ?_
  refine (Finset.sum_le_sum fun p _ => h p).trans ?_
  rw [Finset.sum_const, Finset.card_univ, card_boundedWorkspacePartition, nsmul_eq_mul]

/-- **Union over partitions (BB84).** -/
theorem uniformFunctionProb_bb84Beats_le (q : ℕ) (s ε : ℝ)
    (h : ∀ p, uniformFunctionProb (fun f : X → Y → Bool => BB84BeatsAt q p f s) ≤ ε) :
    uniformFunctionProb (fun f : X → Y → Bool => BB84Beats q f s) ≤
      boundedWorkspacePartitionCount q * ε := by
  refine (uniformFunctionProb_exists_le _).trans ?_
  refine (Finset.sum_le_sum fun p _ => h p).trans ?_
  rw [Finset.sum_const, Finset.card_univ, card_boundedWorkspacePartition, nsmul_eq_mul]

end BoundedWorkspace

end NLQC.Core
