module

public import NLQC.Core.Games.ParallelPMOutcomes

@[expose] public section

/-!
# Operational acceptance of parallel prepare-and-measure routing

The Choi representation gives the same acceptance probability as averaging over
uniform BB84 input strings and measuring each returned qubit in its preparation basis.
-/

set_option synthInstance.maxSize 512

namespace NLQC.Core.CloningGame

open Matrix NLQC NLQC.Math NLQC.Core.DecoderScore NLQC.Core.BB84Game
open scoped ComplexOrder Kronecker

variable {m : ℕ}

/-! ### One round -/

section Site

theorem sum_bb84Effect_basis (θ : Bool) : ∑ c : Fin 2, bb84Effect θ c = 1 :=
  pureState_qubitBasis_sum θ

/-- **The recipient's outcome effect in one round**: on `(A_i, B_i)`, the target's output
(`A` for `z = false`, `B` for `z = true`) measured in the basis `θ` gives `c` (`a = false`) or not
(`a = true`); the other output is not measured. -/
noncomputable def pmOutSite (z a θ : Bool) (c : Fin 2) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  if z then (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (if a then 1 - bb84Effect θ c else bb84Effect θ c)
  else (if a then 1 - bb84Effect θ c else bb84Effect θ c) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem pmSub_kronecker {l n p q : Type} (A B : Matrix l n ℂ) (C : Matrix p q ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [sub_mul]

theorem pmKronecker_sub {l n p q : Type} (A : Matrix l n ℂ) (B C : Matrix p q ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [mul_sub]

theorem sum_one_kronecker_bb84Effect (θ : Bool) :
    ∑ c : Fin 2, (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ bb84Effect θ c = 1 := by
  rw [← kronecker_sum, sum_bb84Effect_basis, one_kronecker_one]

/-- **One round of the prepare-and-measure test, operationally**: the averaged effect of the
outcome `a` is `½ Σ_{θ,c} (recipient's effect) ⊗ |θ_c⟩⟨θ_c|_R`. -/
theorem pmPatternSite_eq_sum (z a : Bool) :
    pmPatternSite z a = (1 / 2 : ℂ) • ∑ θ : Bool, ∑ c : Fin 2,
      pmOutSite z a θ c ⊗ₖ bb84Effect θ c := by
  have hone : (1 : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) =
      (1 / 2 : ℂ) • ∑ θ : Bool, ∑ c : Fin 2,
        (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ bb84Effect θ c := by
    simp only [sum_one_kronecker_bb84Effect, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  cases a
  · cases z
    · simp [pmPatternSite, pmOutSite, BoundedWorkspace.routePMTest]
    · simp [pmPatternSite, pmOutSite, BoundedWorkspace.routePMTest]
  · cases z
    · simp only [pmPatternSite, pmOutSite, ↓reduceIte, Bool.false_eq_true, pmSub_kronecker,
        one_kronecker_one, Finset.sum_sub_distrib, smul_sub]
      rw [← hone]
      simp [BoundedWorkspace.routePMTest]
    · simp only [pmPatternSite, pmOutSite, ↓reduceIte, pmKronecker_sub, one_kronecker_one,
        pmSub_kronecker, Finset.sum_sub_distrib, smul_sub]
      rw [← hone]
      simp [BoundedWorkspace.routePMTest]

end Site

/-! ### `m` rounds -/

section Rounds

/-- **The recipients' outcome effect for `m` rounds**: on `(A_out, B_out)`, round `i` is measured
on the output of `z_i` in the basis `θ_i = (g i).1`, with outcome pattern `a` relative to
`c_i = (g i).2`. -/
noncomputable def pmOutCore (z a : Fin m → Bool) (g : Fin m → Bool × Fin 2) :
    Matrix ((Fin m → Fin 2) × (Fin m → Fin 2)) ((Fin m → Fin 2) × (Fin m → Fin 2)) ℂ :=
  of fun p p' => ∏ i, pmOutSite (z i) (a i) (g i).1 (g i).2 (p.1 i, p.2 i) (p'.1 i, p'.2 i)

/-- **The prepared BB84 string** `⊗_i |θ_i c_i⟩⟨θ_i c_i|`, `g i = (θ_i, c_i)`. -/
noncomputable def pmPrepString (g : Fin m → Bool × Fin 2) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  NLQC.Math.piKron fun i => bb84Effect (g i).1 (g i).2

theorem pmPrepString_transpose (g : Fin m → Bool × Fin 2) :
    (pmPrepString g)ᵀ = pmPrepString g := by
  ext r r'
  simp only [transpose_apply, pmPrepString, NLQC.Math.piKron_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← transpose_apply (bb84Effect (g i).1 (g i).2), bb84Effect_transpose]

variable {Q : Type} in
/-- **Expansion of a tensor product of sums** over an arbitrary finite index. -/
theorem coreOp_sum_fintype {J : Type} [Fintype J] [DecidableEq J]
    (f : Fin m → J → Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ) :
    (coreOp fun i => ∑ j, f i j) = ∑ g : Fin m → J, coreOp fun i => f i (g i) := by
  ext c c'
  rw [coreOp_apply, Matrix.sum_apply]
  simp only [coreOp_apply, Matrix.sum_apply]
  exact Fintype.prod_sum fun i j => f i j ((c.1.1 i, c.1.2 i), c.2 i) ((c'.1.1 i, c'.1.2 i), c'.2 i)

/-- A tensor product of `(output) ⊗ (reference)` rounds is `(output part) ⊗ (reference part)`. -/
theorem coreOp_kronecker (O : Fin m → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (Y : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    (coreOp fun i => O i ⊗ₖ Y i) =
      (of fun p p' : (Fin m → Fin 2) × (Fin m → Fin 2) =>
        ∏ i, O i (p.1 i, p.2 i) (p'.1 i, p'.2 i)) ⊗ₖ NLQC.Math.piKron Y := by
  ext ⟨⟨a, b⟩, r⟩ ⟨⟨a', b'⟩, r'⟩
  simp [coreOp_apply, kroneckerMap_apply, NLQC.Math.piKron_apply, Finset.prod_mul_distrib]

/-- **The `m`-round failure-pattern effect, operationally**:
`pmPatternCore z a = 4^{-m} Σ_g 2^m · pmOutCore z a g ⊗ pmPrepString g`, i.e. `2^{-m}` times the
sum over the `4^m` BB84 strings. -/
theorem pmPatternCore_eq_sum (z a : Fin m → Bool) :
    pmPatternCore z a = ((1 / 2 : ℝ) ^ m) • ∑ g : Fin m → Bool × Fin 2,
      pmOutCore z a g ⊗ₖ pmPrepString g := by
  have hsite : ∀ i, pmPatternSite (z i) (a i) = (fun _ => (1 / 2 : ℂ)) i •
      ∑ j : Bool × Fin 2, pmOutSite (z i) (a i) j.1 j.2 ⊗ₖ bb84Effect j.1 j.2 := fun i => by
    rw [pmPatternSite_eq_sum, Fintype.sum_prod_type]
  rw [pmPatternCore, show (fun i => pmPatternSite (z i) (a i)) = fun i => (fun _ => (1 / 2 : ℂ)) i •
      ∑ j : Bool × Fin 2, pmOutSite (z i) (a i) j.1 j.2 ⊗ₖ bb84Effect j.1 j.2 from funext hsite,
    coreOp_smul, coreOp_sum_fintype, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show ((1 / 2 : ℂ) ^ m) = (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) by push_cast; ring, Complex.coe_smul]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [coreOp_kronecker]
  rfl

variable {EA EB : Type} [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]

/-- An operator on the outputs, extended by the identity on the environments: an operator on
Alice's and Bob's laboratories `L = (A_out × E_A) × (B_out × E_B)`. -/
noncomputable def pmLabOut
    (X : Matrix ((Fin m → Fin 2) × (Fin m → Fin 2)) ((Fin m → Fin 2) × (Fin m → Fin 2)) ℂ) :
    Matrix (((Fin m → Fin 2) × EA) × ((Fin m → Fin 2) × EB))
      (((Fin m → Fin 2) × EA) × ((Fin m → Fin 2) × EB)) ℂ :=
  of fun l l' => if l.1.2 = l'.1.2 ∧ l.2.2 = l'.2.2 then X (l.1.1, l.2.1) (l'.1.1, l'.2.1) else 0

omit [Fintype EA] [Fintype EB] in
theorem liftE_kronecker
    (X : Matrix ((Fin m → Fin 2) × (Fin m → Fin 2)) ((Fin m → Fin 2) × (Fin m → Fin 2)) ℂ)
    (Y : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    liftE (EA := EA) (EB := EB) (X ⊗ₖ Y) = pmLabOut X ⊗ₖ Y := by
  ext g g'
  rw [liftE_apply]
  simp only [kroneckerMap_apply, pmLabOut, of_apply]
  split_ifs <;> simp

/-- The first stage is `(U_z ⊗ V_z) ⊗ 1_R`. -/
theorem aliceOp_mul_bobOp_eq_kronecker (U : Matrix ((Fin m → Fin 2) × EA) ((Fin m → Fin 2) × EA) ℂ)
    (V : Matrix ((Fin m → Fin 2) × EB) ((Fin m → Fin 2) × EB) ℂ) :
    aliceOp U * bobOp V = (U ⊗ₖ V) ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) := by
  rw [aliceOp, bobOp, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]

/-- **The Choi pairing with the decoders**: for the state `J(Φ)` and `W = (U ⊗ V) ⊗ 1_R`,
`Tr[(X ⊗ Y) W J(Φ) W†] = 2^{-m} Tr[X (U ⊗ V) Φ(Yᵀ) (U ⊗ V)†]`. -/
theorem trace_kronecker_mul_conj_choiMatrix
    (Φ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ →ₗ[ℂ]
      Matrix (((Fin m → Fin 2) × EA) × ((Fin m → Fin 2) × EB))
        (((Fin m → Fin 2) × EA) × ((Fin m → Fin 2) × EB)) ℂ)
    (X : Matrix (((Fin m → Fin 2) × EA) × ((Fin m → Fin 2) × EB))
      (((Fin m → Fin 2) × EA) × ((Fin m → Fin 2) × EB)) ℂ)
    (Y : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (W : Matrix (((Fin m → Fin 2) × EA) × ((Fin m → Fin 2) × EB))
      (((Fin m → Fin 2) × EA) × ((Fin m → Fin 2) × EB)) ℂ) :
    trace ((X ⊗ₖ Y) * ((W ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)) * choiMatrix Φ *
      (W ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ))ᴴ)) =
      ((2 : ℂ) ^ m)⁻¹ * trace (X * (W * Φ Yᵀ * Wᴴ)) := by
  have hW : (Wᴴ * X * W) ⊗ₖ Y = (Wᴴ ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)) *
      (X ⊗ₖ Y) * (W ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hc : trace ((X ⊗ₖ Y) * ((W ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)) *
      choiMatrix Φ * (W ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ))ᴴ)) =
      trace (((Wᴴ * X * W) ⊗ₖ Y) * choiMatrix Φ) := by
    rw [hW, conjTranspose_kronecker, conjTranspose_one,
      show (X ⊗ₖ Y) * ((W ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)) * choiMatrix Φ *
        (Wᴴ ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ))) =
        (X ⊗ₖ Y) * ((W ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)) * choiMatrix Φ) *
        (Wᴴ ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [hc, trace_kronecker_mul_choiMatrix]
  congr 1
  · simp
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]

end Rounds

/-! ### The bridge -/

namespace ParallelStrategy

variable (S : ParallelStrategy (Fin 2) m)

/-- **The operational bridge**: if the shared state is the Choi state `J(Φ)` of the attackers'
first channel `Φ : Q^m → L` (the verifier keeps the halves of `m` maximally entangled pairs), the
probability of the failure pattern `a` on the target string `z` is the average over the `4^m`
prepared BB84 strings `g` of the probability that the recipients' outcomes, measured in the
bases `θ_i`, have the pattern `a` relative to the bits `c_i`:
`Pr[a | z] = 4^{-m} Σ_g Tr[pmOutCore z a g · W_z Φ(⊗_i |θ_i c_i⟩⟨θ_i c_i|) W_z†]`. -/
theorem pmPatternSuccess_eq_bb84Average
    (Φ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ →ₗ[ℂ]
      Matrix (((Fin m → Fin 2) × S.EA) × ((Fin m → Fin 2) × S.EB))
        (((Fin m → Fin 2) × S.EA) × ((Fin m → Fin 2) × S.EB)) ℂ)
    (hS : S.state = choiMatrix Φ) (z a : Fin m → Bool) :
    S.pmPatternSuccess z a = (∑ g : Fin m → Bool × Fin 2,
      (trace (pmLabOut (pmOutCore z a g) * ((S.encA z ⊗ₖ S.encB z) * Φ (pmPrepString g) *
        (S.encA z ⊗ₖ S.encB z)ᴴ))).re) / 4 ^ m := by
  rw [pmPatternSuccess, pmPatternCore_eq_sum, liftE_smul, effectScore_real_smul, liftE_sum,
    effectScore_finsetSum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [liftE_kronecker, effectScore, firstStage, aliceOp_mul_bobOp_eq_kronecker, hS,
    trace_kronecker_mul_conj_choiMatrix, pmPrepString_transpose,
    show ((2 : ℂ) ^ m)⁻¹ = (((2 : ℝ) ^ m)⁻¹ : ℝ) by push_cast; ring, Complex.re_ofReal_mul,
    show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
  field_simp
  rw [← mul_pow]
  norm_num

end ParallelStrategy

/-! ### Operational strategies -/

section Operational

variable {EA EB : Type} [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]

/-- **The fixed-state strategy of an operational attack**: Alice receives the verifier's `m`
qubits and applies the isometry `F` (Stinespring dilation of her first channel into the two
laboratories and a discarded environment `Fin n`); on the target string `z` the decoders are the
unitaries `U z`, `V z`. The shared state is the Choi state of the channel. -/
noncomputable def ofChannel {n : ℕ}
    (F : Matrix ((((Fin m → Fin 2) × EA) × ((Fin m → Fin 2) × EB)) × Fin n) (Fin m → Fin 2) ℂ)
    (hF : IsIsometry F)
    (U : (Fin m → Bool) → Matrix ((Fin m → Fin 2) × EA) ((Fin m → Fin 2) × EA) ℂ)
    (hU : ∀ z, U z ∈ unitaryGroup ((Fin m → Fin 2) × EA) ℂ)
    (V : (Fin m → Bool) → Matrix ((Fin m → Fin 2) × EB) ((Fin m → Fin 2) × EB) ℂ)
    (hV : ∀ z, V z ∈ unitaryGroup ((Fin m → Fin 2) × EB) ℂ) : ParallelStrategy (Fin 2) m where
  EA := EA
  EB := EB
  state := choiMatrix (channelOf F)
  posSemidef := posSemidef_choiMatrix_channelOf F
  trace_eq := trace_choiMatrix_channelOf_eq_one hF
  encA := U
  encB := V
  encA_unitary := hU
  encB_unitary := hV

variable (m) in
/-- **The acceptance probability of the operational protocol** with at most `r` wrong outcomes:
the verifier prepares a uniformly random BB84 string `g` (basis and bit of each round), the
attackers apply the channel `Φ` and on the uniformly random target string `z` the decoders
`U z ⊗ V z`; round `i` is measured on the output of `z_i` in the basis `θ_i`. -/
noncomputable def pmOperationalAccept (r : ℕ)
    (Φ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ →ₗ[ℂ]
      Matrix (((Fin m → Fin 2) × EA) × ((Fin m → Fin 2) × EB))
        (((Fin m → Fin 2) × EA) × ((Fin m → Fin 2) × EB)) ℂ)
    (U : (Fin m → Bool) → Matrix ((Fin m → Fin 2) × EA) ((Fin m → Fin 2) × EA) ℂ)
    (V : (Fin m → Bool) → Matrix ((Fin m → Fin 2) × EB) ((Fin m → Fin 2) × EB) ℂ) : ℝ :=
  (∑ z : Fin m → Bool, ∑ a ∈ ParallelStrategy.failurePatterns m r, ∑ g : Fin m → Bool × Fin 2,
    (trace (pmLabOut (pmOutCore z a g) * ((U z ⊗ₖ V z) * Φ (pmPrepString g) *
      (U z ⊗ₖ V z)ᴴ))).re) / 8 ^ m

/-- **The operational acceptance is the robust value of the strategy.** -/
theorem pmOperationalAccept_eq_pmRobustValue {n : ℕ}
    (F : Matrix ((((Fin m → Fin 2) × EA) × ((Fin m → Fin 2) × EB)) × Fin n) (Fin m → Fin 2) ℂ)
    (hF : IsIsometry F)
    (U : (Fin m → Bool) → Matrix ((Fin m → Fin 2) × EA) ((Fin m → Fin 2) × EA) ℂ)
    (hU : ∀ z, U z ∈ unitaryGroup ((Fin m → Fin 2) × EA) ℂ)
    (V : (Fin m → Bool) → Matrix ((Fin m → Fin 2) × EB) ((Fin m → Fin 2) × EB) ℂ)
    (hV : ∀ z, V z ∈ unitaryGroup ((Fin m → Fin 2) × EB) ℂ) (r : ℕ) :
    pmOperationalAccept m r (channelOf F) U V = (ofChannel F hF U hU V hV).pmRobustValue r := by
  rw [ParallelStrategy.pmRobustValue, pmOperationalAccept]
  simp only [(ofChannel F hF U hU V hV).pmPatternSuccess_eq_bb84Average (channelOf F) rfl]
  rw [show (8 : ℝ) ^ m = 4 ^ m * 2 ^ m by rw [← mul_pow]; norm_num, ← div_div]
  congr 1
  simp only [Finset.sum_div]
  rfl

end Operational

/-! ### One round -/

/-- **For `m = 1` the operator is the one-round test** `routePMTest` (`M2`), under the
identification of `Core (Fin 2) 1` with `((A, B), R)`. -/
theorem pmCore_one_apply (z : Fin 1 → Bool) (c c' : Core (Fin 2) 1) :
    pmCore z c c' = BoundedWorkspace.routePMTest (z 0) ((c.1.1 0, c.1.2 0), c.2 0)
      ((c'.1.1 0, c'.1.2 0), c'.2 0) := by
  rw [pmCore, coreOp_apply, Fin.prod_univ_one]

end NLQC.Core.CloningGame
