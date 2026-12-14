module

public import NLQC.Core.Games.ParallelRoutingWorkspace
public import NLQC.Core.CDQS.RoutePrepareMeasure

@[expose] public section

/-!
# Parallel prepare-and-measure routing
-/

-- The laboratories have five function-type registers; their decidable equality needs a larger
-- instance-search size than the default.
set_option synthInstance.maxSize 512

namespace NLQC.Core.CloningGame

open Matrix NLQC NLQC.Math NLQC.Core.DecoderScore
open scoped ComplexOrder Kronecker

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m : ℕ}

/-! ### Tensor products of positive operators -/

section Tensor

/-- **A tensor product of positive semidefinite operators is positive semidefinite.** -/
theorem posSemidef_coreOp {M : Fin m → Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ}
    (hM : ∀ i, (M i).PosSemidef) : (coreOp M).PosSemidef := by
  have h : coreOp M = (coreOp fun i => msqrt (M i))ᴴ * coreOp fun i => msqrt (M i) := by
    rw [coreOp_conjTranspose, coreOp_mul]
    congr 1
    funext i
    rw [msqrt_psd.isHermitian.eq, msqrt_mul_self (hM i)]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

omit [Fintype Q] [DecidableEq Q] in
/-- `coreOp` is additive in each round. -/
theorem coreOp_update_sub (M : Fin m → Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ) (j : Fin m)
    (A B : Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ) :
    coreOp (Function.update M j (A - B)) =
      coreOp (Function.update M j A) - coreOp (Function.update M j B) := by
  ext c c'
  simp only [coreOp_apply, Matrix.sub_apply]
  rw [Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j,
    Fintype.prod_eq_mul_prod_compl j]
  have h : ∀ X : Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ,
      ∏ i ∈ ({j}ᶜ : Finset (Fin m)), Function.update M j X i ((c.1.1 i, c.1.2 i), c.2 i)
        ((c'.1.1 i, c'.1.2 i), c'.2 i) =
      ∏ i ∈ ({j}ᶜ : Finset (Fin m)), M i ((c.1.1 i, c.1.2 i), c.2 i)
        ((c'.1.1 i, c'.1.2 i), c'.2 i) := fun X =>
    Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (by simpa using hi)]
  rw [h, h, h]
  simp only [Function.update_self, Matrix.sub_apply]
  ring

/-- **Tensor monotonicity**: `0 ≤ M_i ≤ N_i` for every round gives `⊗ M_i ≤ ⊗ N_i`. -/
theorem posSemidef_coreOp_sub {M N : Fin m → Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ}
    (hM : ∀ i, (M i).PosSemidef) (hMN : ∀ i, (N i - M i).PosSemidef) :
    (coreOp N - coreOp M).PosSemidef := by
  classical
  have hN : ∀ i, (N i).PosSemidef := fun i => by
    have := (hM i).add (hMN i)
    rwa [add_sub_cancel] at this
  set F : Finset (Fin m) → Matrix (Core Q m) (Core Q m) ℂ :=
    fun s => coreOp fun i => if i ∈ s then N i else M i with hF
  have key : ∀ s : Finset (Fin m), (F s - F ∅).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using PosSemidef.zero
    | insert j s hj ih =>
      have hupd : ∀ X, Function.update (fun i => if i ∈ s then N i else M i) j X =
          fun i => if i = j then X else if i ∈ s then N i else M i := fun X => by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have h1 : F (insert j s) = coreOp (Function.update (fun i => if i ∈ s then N i else M i)
          j (N j)) := by
        simp only [hF, hupd]
        congr 1
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Finset.mem_insert]
      have h2 : F s = coreOp (Function.update (fun i => if i ∈ s then N i else M i) j (M j)) := by
        simp only [hF, hupd]
        congr 1
        funext i
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [hij]
      have hstep : (F (insert j s) - F s).PosSemidef := by
        rw [h1, h2, ← coreOp_update_sub]
        refine posSemidef_coreOp fun i => ?_
        by_cases hij : i = j
        · subst hij; simpa using hMN i
        · rw [Function.update_of_ne hij]
          split_ifs
          · exact hN i
          · exact hM i
      have := hstep.add ih
      rwa [show F (insert j s) - F s + (F s - F ∅) = F (insert j s) - F ∅ by abel] at this
  have h := key Finset.univ
  have hu : F Finset.univ = coreOp N := by simp [hF]
  have he : F ∅ = coreOp M := by simp [hF]
  rwa [hu, he] at h

end Tensor

/-! ### Rounds tested on a subset -/

section Free

/-- Round `i` is tested (`k = true`) with the target projector, or free (`k = false`). -/
noncomputable def freeSiteTest (z k : Bool) : Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ :=
  if k then targetProj Q z else 1

theorem freeSiteTest_isHermitian (z k : Bool) :
    (freeSiteTest (Q := Q) z k)ᴴ = freeSiteTest z k := by
  cases k
  · simp [freeSiteTest]
  · exact targetProj_isHermitian z

variable [Nonempty Q]

theorem freeSiteTest_mul_self (z k : Bool) :
    freeSiteTest (Q := Q) z k * freeSiteTest z k = freeSiteTest z k := by
  cases k
  · simp [freeSiteTest]
  · exact targetProj_mul_self z

/-- **The test of the rounds `K`**: `⊗_{i ∈ K} Π_{z_i} ⊗ 1`. -/
noncomputable def freeTestCore (z K : Fin m → Bool) : Matrix (Core Q m) (Core Q m) ℂ :=
  coreOp fun i => freeSiteTest (z i) (K i)

omit [Nonempty Q] in
theorem freeTestCore_isHermitian (z K : Fin m → Bool) :
    (freeTestCore (Q := Q) z K)ᴴ = freeTestCore z K :=
  coreOp_isHermitian fun _ => freeSiteTest_isHermitian _ _

theorem isEffect_freeTestCore (z K : Fin m → Bool) : IsEffect (freeTestCore (Q := Q) z K) :=
  isEffect_coreOp (fun _ => freeSiteTest_isHermitian _ _) fun _ => freeSiteTest_mul_self _ _

/-- Domination by Alice's tested rounds. -/
theorem freeTestCore_mul_aliceCore {z K : Fin m → Bool} {S : Finset (Fin m)}
    (hS : ∀ i ∈ S, z i = false ∧ K i = true) :
    freeTestCore (Q := Q) z K * aliceCore S = freeTestCore z K := by
  rw [freeTestCore, aliceCore, coreOp_mul]
  congr 1
  funext i
  by_cases hi : i ∈ S
  · obtain ⟨hz, hk⟩ := hS i hi
    simp [hi, hz, hk, freeSiteTest, projA_mul_self]
  · simp [hi]

/-- Domination by Bob's tested rounds. -/
theorem freeTestCore_mul_bobCore {z K : Fin m → Bool} {S : Finset (Fin m)}
    (hS : ∀ i ∈ S, z i = true ∧ K i = true) :
    freeTestCore (Q := Q) z K * bobCore S = freeTestCore z K := by
  rw [freeTestCore, bobCore, coreOp_mul]
  congr 1
  funext i
  by_cases hi : i ∈ S
  · obtain ⟨hz, hk⟩ := hS i hi
    simp [hi, hz, hk, freeSiteTest, projB_mul_self]
  · simp [hi]

end Free

namespace ParallelStrategy

variable (S : ParallelStrategy Q m)

/-- **The probability that every round of `K` passes** on the target string `z`. -/
noncomputable def passSuccess (z K : Fin m → Bool) : ℝ :=
  effectScore (liftE (freeTestCore z K)) (S.firstStage z * S.state * (S.firstStage z)ᴴ)

/-- The Heisenberg-picture operator `W_z† (freeTestCore z K ⊗ 1) W_z`. -/
noncomputable def passHeisenberg (z K : Fin m → Bool) :
    Matrix (Lab Q m S.EA S.EB) (Lab Q m S.EA S.EB) ℂ :=
  (S.firstStage z)ᴴ * liftE (freeTestCore z K) * S.firstStage z

theorem passSuccess_eq (z K : Fin m → Bool) :
    S.passSuccess z K = effectScore (S.passHeisenberg z K) S.state := by
  rw [passSuccess, passHeisenberg, effectScore, effectScore]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

variable [Nonempty Q]

theorem passHeisenberg_posSemidef (z K : Fin m → Bool) : (S.passHeisenberg z K).PosSemidef :=
  (liftE_posSemidef (isEffect_freeTestCore z K).1).conjTranspose_mul_mul_same _

open BB84Game in
/-- **The overlap bound with free rounds**: `‖√W_z^K √W_{z⊕k}^K‖ ≤ (1/√d)^{|{i : k_i, K_i}|}`. -/
theorem opNorm_msqrt_passHeisenberg_mul_le (K k z : Fin m → Bool) :
    opNorm (msqrt (S.passHeisenberg z K) * msqrt (S.passHeisenberg (xorPerm k z) K)) ≤
      cloningOverlap (Fintype.card Q) (fun i => !K i) k := by
  set z' := xorPerm k z
  set T0 := Finset.univ.filter fun i => k i = true ∧ (fun i => !K i) i = false
  set SA := T0.filter fun i => z i = false
  set SB := T0.filter fun i => ¬z i = false
  have hmem : ∀ i ∈ T0, k i = true ∧ K i = true := fun i hi => by
    have := (Finset.mem_filter.mp hi).2
    simpa using this
  have hSA : ∀ i ∈ SA, z i = false ∧ K i = true := fun i hi => by
    obtain ⟨hi0, hz⟩ := Finset.mem_filter.mp hi
    exact ⟨hz, (hmem i hi0).2⟩
  have hSA' : ∀ i ∈ SA, z' i = true ∧ K i = true := fun i hi => by
    obtain ⟨hi0, hz⟩ := Finset.mem_filter.mp hi
    refine ⟨?_, (hmem i hi0).2⟩
    change xorPerm k z i = true
    rw [xorPerm_apply, hz, (hmem i hi0).1]
    rfl
  have hSB : ∀ i ∈ SB, z i = true ∧ K i = true := fun i hi => by
    obtain ⟨hi0, hz⟩ := Finset.mem_filter.mp hi
    exact ⟨by simpa using hz, (hmem i hi0).2⟩
  have hSB' : ∀ i ∈ SB, z' i = false ∧ K i = true := fun i hi => by
    obtain ⟨hi0, hz⟩ := Finset.mem_filter.mp hi
    refine ⟨?_, (hmem i hi0).2⟩
    change xorPerm k z i = false
    rw [xorPerm_apply, show z i = true by simpa using hz, (hmem i hi0).1]
    rfl
  have hcard : SA.card + SB.card = T0.card := Finset.card_filter_add_card_filter_not _
  have hT0 : (Finset.univ.filter fun i => k i = true ∧ (fun i => !K i) i = false).card =
      T0.card := rfl
  have hd1 : 1 ≤ Fintype.card Q := Fintype.card_pos
  rw [cloningOverlap_eq]
  have hTh : ∀ w, (freeTestCore (Q := Q) w K)ᴴ = freeTestCore w K := fun w =>
    freeTestCore_isHermitian w K
  rcases le_total SB.card SA.card with hle | hle
  · set A := aliceOp (EB := S.EB) (S.encA z)
    set B := bobOp (EA := S.EA) (S.encB z')
    set G := Aᴴ * liftE (aliceCore SA) * A
    set H := Bᴴ * liftE (bobCore SA) * B
    have hG : G - S.passHeisenberg z K =
        (S.firstStage z)ᴴ * liftE (aliceCore SA) * S.firstStage z -
        (S.firstStage z)ᴴ * liftE (freeTestCore z K) * S.firstStage z := by
      rw [firstStage, conj_aliceOp_mul_bobOp_of_isBobDiag (isBobDiag_aliceCore SA) _
        (S.encB_unitary z)]
      rfl
    have hH : H - S.passHeisenberg z' K =
        (S.firstStage z')ᴴ * liftE (bobCore SA) * S.firstStage z' -
        (S.firstStage z')ᴴ * liftE (freeTestCore z' K) * S.firstStage z' := by
      rw [firstStage, conj_aliceOp_mul_bobOp_of_isAliceDiag (isAliceDiag_bobCore SA)
        (S.encA_unitary z')]
      rfl
    have hLA : (liftE (EA := S.EA) (EB := S.EB) (aliceCore (Q := Q) SA))ᴴ =
        liftE (aliceCore SA) := by
      rw [liftE_conjTranspose, aliceCore_isHermitian]
    have hLB : (liftE (EA := S.EA) (EB := S.EB) (bobCore (Q := Q) SA))ᴴ = liftE (bobCore SA) := by
      rw [liftE_conjTranspose, bobCore_isHermitian]
    have hLA2 : liftE (EA := S.EA) (EB := S.EB) (aliceCore (Q := Q) SA) * liftE (aliceCore SA) =
        liftE (aliceCore SA) := by rw [liftE_mul, aliceCore_mul_self]
    have hLB2 : liftE (EA := S.EA) (EB := S.EB) (bobCore (Q := Q) SA) * liftE (bobCore SA) =
        liftE (bobCore SA) := by rw [liftE_mul, bobCore_mul_self]
    have hMG : (G - S.passHeisenberg z K).PosSemidef := by
      rw [hG]
      exact posSemidef_conj_liftE_sub (isEffect_freeTestCore z K) (hTh z)
        (aliceCore_isHermitian SA) (aliceCore_mul_self SA) (freeTestCore_mul_aliceCore hSA) _
    have hMH : (H - S.passHeisenberg z' K).PosSemidef := by
      rw [hH]
      exact posSemidef_conj_liftE_sub (isEffect_freeTestCore z' K) (hTh z')
        (bobCore_isHermitian SA) (bobCore_mul_self SA) (freeTestCore_mul_bobCore hSA') _
    have h := opNorm_msqrt_mul_msqrt_le_of_projections (conj_projection_isHermitian hLA)
      (conj_projection_mul_self (aliceOp_mul_conjTranspose (S.encA_unitary z)) hLA2)
      (conj_projection_isHermitian hLB)
      (conj_projection_mul_self (bobOp_mul_conjTranspose (S.encB_unitary z')) hLB2)
      (S.passHeisenberg_posSemidef z K) (S.passHeisenberg_posSemidef z' K) hMG hMH
    refine h.trans ?_
    rw [conj_aliceOp_mul_conj_bobOp (isBobDiag_aliceCore SA) (isAliceDiag_bobCore SA)]
    refine (opNorm_conj_le (opNorm_aliceOp_mul_bobOp_le (S.encA_unitary z)
      (S.encB_unitary z'))).trans ((opNorm_liftE_aliceCore_mul_bobCore_le SA).trans ?_)
    exact inv_pow_le_inv_sqrt_pow hd1 (by rw [hT0]; omega)
  · set A := aliceOp (EB := S.EB) (S.encA z')
    set B := bobOp (EA := S.EA) (S.encB z)
    set G := Bᴴ * liftE (bobCore SB) * B
    set H := Aᴴ * liftE (aliceCore SB) * A
    have hG : G - S.passHeisenberg z K =
        (S.firstStage z)ᴴ * liftE (bobCore SB) * S.firstStage z -
        (S.firstStage z)ᴴ * liftE (freeTestCore z K) * S.firstStage z := by
      rw [firstStage, conj_aliceOp_mul_bobOp_of_isAliceDiag (isAliceDiag_bobCore SB)
        (S.encA_unitary z)]
      rfl
    have hH : H - S.passHeisenberg z' K =
        (S.firstStage z')ᴴ * liftE (aliceCore SB) * S.firstStage z' -
        (S.firstStage z')ᴴ * liftE (freeTestCore z' K) * S.firstStage z' := by
      rw [firstStage, conj_aliceOp_mul_bobOp_of_isBobDiag (isBobDiag_aliceCore SB) _
        (S.encB_unitary z')]
      rfl
    have hLA : (liftE (EA := S.EA) (EB := S.EB) (aliceCore (Q := Q) SB))ᴴ =
        liftE (aliceCore SB) := by
      rw [liftE_conjTranspose, aliceCore_isHermitian]
    have hLB : (liftE (EA := S.EA) (EB := S.EB) (bobCore (Q := Q) SB))ᴴ = liftE (bobCore SB) := by
      rw [liftE_conjTranspose, bobCore_isHermitian]
    have hLA2 : liftE (EA := S.EA) (EB := S.EB) (aliceCore (Q := Q) SB) * liftE (aliceCore SB) =
        liftE (aliceCore SB) := by rw [liftE_mul, aliceCore_mul_self]
    have hLB2 : liftE (EA := S.EA) (EB := S.EB) (bobCore (Q := Q) SB) * liftE (bobCore SB) =
        liftE (bobCore SB) := by rw [liftE_mul, bobCore_mul_self]
    have hMG : (G - S.passHeisenberg z K).PosSemidef := by
      rw [hG]
      exact posSemidef_conj_liftE_sub (isEffect_freeTestCore z K) (hTh z)
        (bobCore_isHermitian SB) (bobCore_mul_self SB) (freeTestCore_mul_bobCore hSB) _
    have hMH : (H - S.passHeisenberg z' K).PosSemidef := by
      rw [hH]
      exact posSemidef_conj_liftE_sub (isEffect_freeTestCore z' K) (hTh z')
        (aliceCore_isHermitian SB) (aliceCore_mul_self SB) (freeTestCore_mul_aliceCore hSB') _
    have h := opNorm_msqrt_mul_msqrt_le_of_projections (conj_projection_isHermitian hLB)
      (conj_projection_mul_self (bobOp_mul_conjTranspose (S.encB_unitary z)) hLB2)
      (conj_projection_isHermitian hLA)
      (conj_projection_mul_self (aliceOp_mul_conjTranspose (S.encA_unitary z')) hLA2)
      (S.passHeisenberg_posSemidef z K) (S.passHeisenberg_posSemidef z' K) hMG hMH
    refine h.trans ?_
    rw [conj_bobOp_mul_conj_aliceOp (isBobDiag_aliceCore SB) (isAliceDiag_bobCore SB)]
    refine (opNorm_conj_le (opNorm_aliceOp_mul_bobOp_le (S.encA_unitary z')
      (S.encB_unitary z))).trans ((opNorm_liftE_bobCore_mul_aliceCore_le SB).trans ?_)
    exact inv_pow_le_inv_sqrt_pow hd1 (by rw [hT0]; omega)

/-- **The parallel cloning bound with free rounds**: for every strategy and set `K` of tested
rounds, `Σ_z Pr[every round of K passes | z] ≤ Π_i (1 + 1/√d if K_i else 2)`. -/
theorem sum_passSuccess_le (K : Fin m → Bool) :
    ∑ z, S.passSuccess z K ≤ ∏ i, (if K i then 1 + (Real.sqrt (Fintype.card Q))⁻¹ else 2) := by
  have h := MoE.re_trace_mul_le_opNorm (∑ z, S.passHeisenberg z K) S.posSemidef S.trace_eq
  rw [Finset.sum_mul, trace_sum, Complex.re_sum] at h
  simp only [S.passSuccess_eq, effectScore]
  refine h.trans ((MoE.opNorm_sum_le_of_latin _ (fun z => S.passHeisenberg_posSemidef z K)
    BB84Game.xorPerm BB84Game.xorPerm_injective
    (cloningOverlap (Fintype.card Q) (fun i => !K i))
    fun k z => S.opNorm_msqrt_passHeisenberg_mul_le K k z).trans (le_of_eq ?_))
  simp only [cloningOverlap]
  rw [← Fintype.prod_sum (fun i (b : Bool) =>
    if b = true ∧ (!K i) = false then (Real.sqrt (Fintype.card Q))⁻¹ else 1)]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases K i <;> simp [add_comm]

end ParallelStrategy

/-! ### The expansion `⊗ ½(1 + P_i) = 2^{-m} Σ_K ⊗_{i ∈ K} P_i` -/

omit [DecidableEq Q] in
theorem effectScore_real_smul {ι : Type} [Fintype ι] (c : ℝ) (E ρ : Matrix ι ι ℂ) :
    effectScore (c • E) ρ = c * effectScore E ρ := by
  rw [effectScore, effectScore, ← Complex.coe_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

/-- **Expansion of the half-identity test**: `⊗_i ½(1 + Π_{z_i}) = 2^{-m} Σ_K freeTestCore z K`. -/
theorem coreOp_half_one_add (z : Fin m → Bool) :
    (coreOp fun i => (1 / 2 : ℂ) • (1 + targetProj Q (z i))) =
      ((1 / 2 : ℝ) ^ m) • ∑ K : Fin m → Bool, freeTestCore z K := by
  rw [coreOp_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show ((1 / 2 : ℂ) ^ m) = (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) by push_cast; ring, Complex.coe_smul]
  congr 1
  ext c c'
  rw [coreOp_apply, Matrix.sum_apply]
  simp only [freeTestCore, coreOp_apply]
  rw [← Fintype.prod_sum (fun i (b : Bool) => freeSiteTest (Q := Q) (z i) b
    ((c.1.1 i, c.1.2 i), c.2 i) ((c'.1.1 i, c'.1.2 i), c'.2 i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [freeSiteTest, Matrix.add_apply, add_comm]

/-! ### The prepare-and-measure test of `m` rounds -/

section PrepareMeasure

open BoundedWorkspace

/-- **The prepare-and-measure test of `m` parallel rounds**, `⊗_i M2_{z_i}` on the rounds'
`((A_i, B_i), R_i)`: the target's output, measured in the referee's random BB84 basis, gives the
referee's outcome. -/
noncomputable def pmCore (z : Fin m → Bool) : Matrix (Core (Fin 2) m) (Core (Fin 2) m) ℂ :=
  coreOp fun i => routePMTest (z i)

theorem posSemidef_pmCore (z : Fin m → Bool) : (pmCore z).PosSemidef :=
  posSemidef_coreOp fun _ => posSemidef_routePMTest _

/-- **`M2 ≤ ½(1 + Π_Ω)` in every round** gives `⊗ M2 ≤ 2^{-m} Σ_K freeTestCore z K`. -/
theorem posSemidef_sum_freeTestCore_sub_pmCore (z : Fin m → Bool) :
    (((1 / 2 : ℝ) ^ m) • ∑ K : Fin m → Bool, freeTestCore (Q := Fin 2) z K -
      pmCore z).PosSemidef := by
  rw [← coreOp_half_one_add]
  refine posSemidef_coreOp_sub (fun _ => posSemidef_routePMTest _) fun i => ?_
  rw [← routeTest_eq_targetProj, half_one_add_routeTest_sub_routePMTest]
  exact posSemidef_routePMBlock _ _

theorem isEffect_pmCore (z : Fin m → Bool) : IsEffect (pmCore z) := by
  refine ⟨posSemidef_pmCore z, ?_⟩
  have h := posSemidef_coreOp_sub (Q := Fin 2) (M := fun i => routePMTest (z i))
    (N := fun _ => 1) (fun _ => posSemidef_routePMTest _) fun i => (isEffect_routePMTest _).2
  rwa [coreOp_one] at h

namespace ParallelStrategy

variable (S : ParallelStrategy (Fin 2) m)

/-- **The probability that every prepare-and-measure round passes** on the target string `z`. -/
noncomputable def pmSuccess (z : Fin m → Bool) : ℝ :=
  effectScore (liftE (pmCore z)) (S.firstStage z * S.state * (S.firstStage z)ᴴ)

/-- **The parallel prepare-and-measure routing value** for a uniform target string. -/
noncomputable def pmValue : ℝ := (∑ z, S.pmSuccess z) / 2 ^ m

theorem pmSuccess_le (z : Fin m → Bool) :
    S.pmSuccess z ≤ (1 / 2 : ℝ) ^ m * ∑ K, S.passSuccess z K := by
  set σ := S.firstStage z * S.state * (S.firstStage z)ᴴ
  have hσ : σ.PosSemidef := S.posSemidef.mul_mul_conjTranspose_same _
  have h := effectScore_nonneg (liftE_posSemidef (EA := S.EA) (EB := S.EB)
    (posSemidef_sum_freeTestCore_sub_pmCore z)) hσ
  rw [liftE_sub, effectScore, Matrix.sub_mul, trace_sub, Complex.sub_re] at h
  have h2 : effectScore (liftE (EA := S.EA) (EB := S.EB)
      (((1 / 2 : ℝ) ^ m) • ∑ K : Fin m → Bool, freeTestCore (Q := Fin 2) z K)) σ =
      (1 / 2 : ℝ) ^ m * ∑ K, S.passSuccess z K := by
    rw [liftE_smul, effectScore_real_smul, liftE_sum, BB84Game.effectScore_finsetSum]
    rfl
  unfold pmSuccess
  change (trace (liftE (pmCore z) * σ)).re ≤ _
  rw [← h2]
  unfold effectScore
  linarith

/-- **Upper bound for parallel prepare-and-measure routing**: every strategy passes all `m`
rounds with probability at most `((1 + β)/2)^m = ((3 + 1/√2)/4)^m`, `β = (1 + 1/√2)/2`. -/
theorem pmValue_le : S.pmValue ≤ ((1 + BB84Game.beta) / 2) ^ m := by
  have hsum : ∑ z, S.pmSuccess z ≤ (1 / 2 : ℝ) ^ m * (3 + (Real.sqrt 2)⁻¹) ^ m := by
    calc ∑ z, S.pmSuccess z ≤ ∑ z, (1 / 2 : ℝ) ^ m * ∑ K, S.passSuccess z K :=
          Finset.sum_le_sum fun z _ => S.pmSuccess_le z
      _ = (1 / 2 : ℝ) ^ m * ∑ K, ∑ z, S.passSuccess z K := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (1 / 2 : ℝ) ^ m * ∑ K : Fin m → Bool,
            ∏ i, (if K i then 1 + (Real.sqrt (Fintype.card (Fin 2)))⁻¹ else 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun K _ => S.sum_passSuccess_le K)
            (by positivity)
      _ = (1 / 2 : ℝ) ^ m * (3 + (Real.sqrt 2)⁻¹) ^ m := by
          congr 1
          rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) =>
            if b then 1 + (Real.sqrt (Fintype.card (Fin 2)))⁻¹ else 2)]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.sum_bool,
            ↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat]
          ring
  rw [pmValue, BB84Game.beta]
  calc (∑ z, S.pmSuccess z) / 2 ^ m ≤ (1 / 2 : ℝ) ^ m * (3 + (Real.sqrt 2)⁻¹) ^ m / 2 ^ m :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = ((1 + (1 + (Real.sqrt 2)⁻¹) / 2) / 2) ^ m := by
        rw [← mul_pow, div_eq_mul_inv, ← inv_pow, ← mul_pow]
        congr 1
        ring

end ParallelStrategy

/-! ### The product phase-covariant strategy -/

/-- **The phase-covariant cloning state of one round** on `((A, B), R)`:
`β|000⟩ + (√2/4)(|011⟩ + |101⟩) + (1 - β)|110⟩`, `β = (2 + √2)/4`. Each of `A`, `B` holds a
clone of the referee's qubit with prepare-and-measure fidelity `β`. -/
noncomputable def pmVec : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun p =>
  if p = ((0, 0), 0) then (((2 + Real.sqrt 2) / 4 : ℝ) : ℂ)
  else if p = ((0, 1), 1) ∨ p = ((1, 0), 1) then ((Real.sqrt 2 / 4 : ℝ) : ℂ)
  else if p = ((1, 1), 0) then (((2 - Real.sqrt 2) / 4 : ℝ) : ℂ) else 0

theorem sqrt_two_mul_self_complex : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem star_pmVec_dotProduct_self : star pmVec ⬝ᵥ pmVec = 1 := by
  have h := sqrt_two_mul_self_complex
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, pmVec, Pi.star_apply]
  simp
  linear_combination (1 / 4 : ℂ) * h

/-- **One round of the phase-covariant state passes with probability `β`** for either target. -/
theorem star_pmVec_dotProduct_routePMTest_mulVec (b : Bool) :
    star pmVec ⬝ᵥ (routePMTest b *ᵥ pmVec) = ((BB84Game.beta : ℝ) : ℂ) := by
  have h := sqrt_two_mul_self_complex
  have hβ : ((BB84Game.beta : ℝ) : ℂ) = (1 + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) / 2 := by
    simp [BB84Game.beta]
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [hβ]
  cases b
  · simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, pmVec, Pi.star_apply,
      routePMTest_false_apply]
    simp
    field_simp
    linear_combination (16 + 8 * ((Real.sqrt 2 : ℝ) : ℂ)) * h
  · simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, pmVec, Pi.star_apply,
      routePMTest_true_apply]
    simp
    field_simp
    linear_combination (16 + 8 * ((Real.sqrt 2 : ℝ) : ℂ)) * h

/-- The product vector `⊗_i v` on the laboratories with trivial environments. -/
noncomputable def siteProductVec (v : (Fin 2 × Fin 2) × Fin 2 → ℂ) :
    Lab (Fin 2) m Unit Unit → ℂ :=
  fun g => BB84Game.prodVec (fun _ => v) (siteEquiv (Fin 2) m ((g.1.1.1, g.1.2.1), g.2))

theorem star_siteProductVec_dotProduct_liftE_mulVec (v : (Fin 2 × Fin 2) × Fin 2 → ℂ)
    (M : Fin m → Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ) :
    star (siteProductVec (m := m) v) ⬝ᵥ (liftE (coreOp M) *ᵥ siteProductVec v) =
      ∏ i, star v ⬝ᵥ (M i *ᵥ v) := by
  rw [← star_prodVec_dotProduct_piKron_mulVec]
  set P := BB84Game.prodVec fun (_ : Fin m) => v
  simp only [dotProduct, mulVec, Pi.star_apply, liftE_apply, coreOp, submatrix_apply,
    siteProductVec]
  simp only [and_self, ↓reduceIte]
  calc ∑ g : Lab (Fin 2) m Unit Unit, star (P (siteEquiv (Fin 2) m ((g.1.1.1, g.1.2.1), g.2))) *
        ∑ g' : Lab (Fin 2) m Unit Unit, NLQC.Math.piKron M
          (siteEquiv (Fin 2) m ((g.1.1.1, g.1.2.1), g.2))
          (siteEquiv (Fin 2) m ((g'.1.1.1, g'.1.2.1), g'.2)) *
            P (siteEquiv (Fin 2) m ((g'.1.1.1, g'.1.2.1), g'.2))
      = ∑ g : Lab (Fin 2) m Unit Unit, star (P (siteEquiv (Fin 2) m ((g.1.1.1, g.1.2.1), g.2))) *
          ∑ ω', NLQC.Math.piKron M (siteEquiv (Fin 2) m ((g.1.1.1, g.1.2.1), g.2)) ω' * P ω' :=
        Finset.sum_congr rfl fun g _ => by
          rw [sum_lab_unit (F := fun ω' =>
            NLQC.Math.piKron M (siteEquiv (Fin 2) m ((g.1.1.1, g.1.2.1), g.2)) ω' * P ω')]
    _ = ∑ ω, star (P ω) * ∑ ω', NLQC.Math.piKron M ω ω' * P ω' :=
        sum_lab_unit (F := fun ω => star (P ω) * ∑ ω', NLQC.Math.piKron M ω ω' * P ω')

theorem star_siteProductVec_pmVec_dotProduct_self :
    star (siteProductVec (m := m) pmVec) ⬝ᵥ siteProductVec pmVec = 1 := by
  have h := star_siteProductVec_dotProduct_liftE_mulVec (m := m) pmVec fun _ => 1
  rw [coreOp_one, liftE_one, Matrix.one_mulVec] at h
  rw [h]
  simp [star_pmVec_dotProduct_self]

/-- **The product phase-covariant strategy**: `m` copies of `pmVec`, no decoding. -/
noncomputable def pmProductStrategy : ParallelStrategy (Fin 2) m where
  EA := Unit
  EB := Unit
  state := pureState (siteProductVec pmVec)
  posSemidef := posSemidef_vecMulVec_self_star _
  trace_eq := by
    rw [← Matrix.mul_one (pureState (siteProductVec pmVec)), Matrix.trace_mul_comm,
      trace_mul_pureState', Matrix.one_mulVec, star_siteProductVec_pmVec_dotProduct_self]
  encA _ := 1
  encB _ := 1
  encA_unitary _ := one_mem _
  encB_unitary _ := one_mem _

/-- The product phase-covariant strategy passes all rounds with probability `β^m` for every target
string. -/
theorem pmProductStrategy_pmSuccess (z : Fin m → Bool) :
    (pmProductStrategy (m := m)).pmSuccess z = BB84Game.beta ^ m := by
  have hW : (pmProductStrategy (m := m)).firstStage z = 1 := by
    change (aliceOp (EB := Unit)
      (1 : Matrix ((Fin m → Fin 2) × Unit) ((Fin m → Fin 2) × Unit) ℂ) *
      bobOp (EA := Unit) (1 : Matrix ((Fin m → Fin 2) × Unit) ((Fin m → Fin 2) × Unit) ℂ) :
        Matrix (Lab (Fin 2) m Unit Unit) (Lab (Fin 2) m Unit Unit) ℂ) = 1
    simp only [aliceOp, bobOp, one_kronecker_one, Matrix.mul_one]
  rw [ParallelStrategy.pmSuccess, hW, Matrix.one_mul, conjTranspose_one, Matrix.mul_one,
    effectScore, pmProductStrategy, trace_mul_pureState', pmCore,
    star_siteProductVec_dotProduct_liftE_mulVec]
  simp only [star_pmVec_dotProduct_routePMTest_mulVec, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- **Lower bound for parallel prepare-and-measure routing**: the product of phase-covariant
cloners has value `β^m`. -/
theorem pmProductStrategy_pmValue : (pmProductStrategy (m := m)).pmValue = BB84Game.beta ^ m := by
  rw [ParallelStrategy.pmValue]
  simp only [pmProductStrategy_pmSuccess, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- **The parallel prepare-and-measure routing bracket** (fixed-state model): every strategy has
value at most `((1 + β)/2)^m`, and the product phase-covariant strategy has value `β^m`. -/
theorem parallelPMValue_bracket :
    (∀ S : ParallelStrategy (Fin 2) m, S.pmValue ≤ ((1 + BB84Game.beta) / 2) ^ m) ∧
      ∃ S : ParallelStrategy (Fin 2) m, S.pmValue = BB84Game.beta ^ m :=
  ⟨fun S => S.pmValue_le, pmProductStrategy, pmProductStrategy_pmValue⟩

/-! ### The prepare-and-measure routing decoder test -/

section Test

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

variable (m) in
/-- **The parallel prepare-and-measure routing decoder test**: the decoders `d` act on the
embedded pre-decoding state `ρ`; the referee accepts the target string `z` if every round passes
the prepare-and-measure test. -/
noncomputable def routingPMTest (z : Fin m → Bool) (d : RoutingDecoder (Fin 2) m A B)
    (ρ : Matrix ((A × B) × (Fin m → Fin 2)) ((A × B) × (Fin m → Fin 2)) ℂ) : ℝ :=
  effectScore (liftE (pmCore z))
    (d.op * (routingEmbed (Fin 2) m A B * ρ * (routingEmbed (Fin 2) m A B)ᴴ) * d.opᴴ)

theorem isDecoderTest_routingPMTest (z : Fin m → Bool) :
    IsDecoderTest (routingPMTest m (A := A) (B := B) z) := fun d => by
  set J := routingEmbed (Fin 2) m A B
  set W := d.op
  set L := liftE (EA := A × (Fin m → Fin 2)) (EB := B × (Fin m → Fin 2)) (pmCore z)
  have hL : IsEffect L := isEffect_liftE (isEffect_pmCore z)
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
  · have hcyc : ∀ X : Matrix (RoutingLab (Fin 2) m A B) (RoutingLab (Fin 2) m A B) ℂ,
        trace (X * (W * (J * ρ * Jᴴ) * Wᴴ)) = trace ((W * J)ᴴ * X * (W * J) * ρ) := fun X => by
      rw [conjTranspose_mul]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm]
      simp only [← Matrix.mul_assoc]
    rw [routingPMTest, effectScore, effectScore, ← hcyc L]

variable (m) in
/-- The parallel prepare-and-measure bound `((1 + β)/2)^m`. -/
noncomputable def pmRoutingBound : ℝ := ((1 + BB84Game.beta) / 2) ^ m

theorem pmRoutingBound_pos : 0 < pmRoutingBound m := by
  have := BB84Game.half_lt_beta
  unfold pmRoutingBound
  positivity

/-- **The parallel prepare-and-measure label-game bound**: for every density matrix the
decoder-optimized acceptance probabilities satisfy `2^{-m} Σ_z s_z(ρ) ≤ ((1 + β)/2)^m`. -/
theorem isLabelGameBound_routingPMTest :
    IsLabelGameBound (routingPMTest m (A := A) (B := B)) (pmRoutingBound m) := by
  refine IsLabelGameBound.of_forall isDecoderTest_routingPMTest pmRoutingBound_pos.le
    fun ρ hρ hρ1 g => ?_
  set J := routingEmbed (Fin 2) m A B
  let S : ParallelStrategy (Fin 2) m :=
    { EA := A × (Fin m → Fin 2)
      EB := B × (Fin m → Fin 2)
      state := J * ρ * Jᴴ
      posSemidef := hρ.mul_mul_conjTranspose_same J
      trace_eq := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          show Jᴴ * J = 1 from routingEmbed_isIsometry, Matrix.one_mul, hρ1]
      encA := fun z => (g z).1.1
      encB := fun z => (g z).2.1
      encA_unitary := fun z => (g z).1.2
      encB_unitary := fun z => (g z).2.2 }
  have h := S.pmValue_le
  rw [ParallelStrategy.pmValue] at h
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  exact h

end Test

end PrepareMeasure

end NLQC.Core.CloningGame

/-! ### Parallel prepare-and-measure routing at a qubit budget -/

namespace NLQC.Core.ParallelWorkspace

open Matrix NLQC NLQC.Math NLQC.Core.DecoderScore NLQC.Core.CloningGame

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The average probability that a `q`-qubit routing strategy passes all `m` prepare-and-measure
rounds for the target function `f : X × Y → {0,1}^m`. -/
noncomputable def ParallelRoutingStrategy.avgPMAccept {q m : ℕ}
    {p : BoundedWorkspacePartition q} (S : ParallelRoutingStrategy X Y q m p)
    (f : X × Y → (Fin m → Bool)) : ℝ :=
  S.avgSuccess (routingPMTest m) f

/-- Some `q`-qubit strategy with partition `p` passes all prepare-and-measure rounds with average
probability `> t`. -/
def ParallelPMRoutingBeatsAt (q m : ℕ) (p : BoundedWorkspacePartition q)
    (f : X × Y → (Fin m → Bool)) (t : ℝ) : Prop :=
  ∃ S : ParallelRoutingStrategy X Y q m p, t < S.avgPMAccept f

/-- Some `q`-qubit strategy (any partition) passes all prepare-and-measure rounds with average
probability `> t`. -/
def ParallelPMRoutingBeats (q m : ℕ) (f : X × Y → (Fin m → Bool)) (t : ℝ) : Prop :=
  ∃ p : BoundedWorkspacePartition q, ParallelPMRoutingBeatsAt q m p f t

/-- **Parallel prepare-and-measure routing, random functions, fixed partition** (multiplicative
form, `b = ((1 + β)/2)^m`). -/
theorem labelFunctionProb_parallelPMRoutingBeatsAt_le_mgf {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q m : ℕ) (p : BoundedWorkspacePartition q) {δ lam : ℝ}
    (hδ : 0 < δ) (hlam : 0 ≤ lam) (t : ℝ) :
    labelFunctionProb (fun f => ParallelPMRoutingBeatsAt (X := X) (Y := Y) q m p f (t + 3 * δ)) ≤
      min 1 (Real.exp (parallelNetExponent n q m δ - 4 ^ n * (lam * t -
        pmRoutingBound m * (Real.exp lam - 1)))) := by
  have h := labelFunctionProb_exists_avgSuccess_ge_le_mgf (X := X) (Y := Y)
    (R := Fin m → Fin 2) (KA := Fin (2 ^ (q - p.1))) (MA := Fin (2 ^ (p.1 : ℕ)))
    (KB := Fin (2 ^ (q - p.2))) (MB := Fin (2 ^ (p.2 : ℕ))) (Z := Fin m → Bool)
    isLabelGameBound_routingPMTest hδ hlam t
  rw [netBound_atBudget_eq_exp hX hY q m p hδ, ← Real.exp_add, Fintype.card_prod, hX, hY] at h
  refine (labelFunctionProb_mono fun f hf => ?_).trans (h.trans (le_of_eq ?_))
  · obtain ⟨S, hS⟩ := hf
    exact ⟨S, hS.le⟩
  · congr 2
    push_cast
    rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
    ring

/-- **All partitions, relative-entropy form** (`b = ((1 + β)/2)^m ≤ t`). -/
theorem labelFunctionProb_parallelPMRoutingBeats_le_rel {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q m : ℕ) {δ t : ℝ} (hδ : 0 < δ) (ht : pmRoutingBound m ≤ t) :
    labelFunctionProb (fun f => ParallelPMRoutingBeats (X := X) (Y := Y) q m f (t + 3 * δ)) ≤
      boundedWorkspacePartitionCount q *
        Real.exp (parallelNetExponent n q m δ - 4 ^ n *
          (t * Real.log (t / pmRoutingBound m) - t + pmRoutingBound m)) := by
  have hb0 : 0 < pmRoutingBound m := pmRoutingBound_pos
  have ht0 : 0 < t := hb0.trans_le ht
  have hlam : 0 ≤ Real.log (t / pmRoutingBound m) := Real.log_nonneg ((one_le_div hb0).mpr ht)
  refine (labelFunctionProb_exists_le _).trans ?_
  calc ∑ p : BoundedWorkspacePartition q, labelFunctionProb (fun f =>
        ParallelPMRoutingBeatsAt (X := X) (Y := Y) q m p f (t + 3 * δ))
      ≤ ∑ _p : BoundedWorkspacePartition q, Real.exp (parallelNetExponent n q m δ - 4 ^ n *
          (t * Real.log (t / pmRoutingBound m) - t + pmRoutingBound m)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        refine (labelFunctionProb_parallelPMRoutingBeatsAt_le_mgf hX hY q m p hδ hlam t).trans
          ((min_le_right _ _).trans (le_of_eq ?_))
        rw [Real.exp_log (div_pos ht0 hb0),
          show Real.log (t / pmRoutingBound m) * t - pmRoutingBound m *
            (t / pmRoutingBound m - 1) = t * Real.log (t / pmRoutingBound m) - t +
              pmRoutingBound m by field_simp; ring]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, card_boundedWorkspacePartition, nsmul_eq_mul]

/-- **Exponentially small soundness for parallel prepare-and-measure routing**: with
`b = ((1 + β)/2)^m`, `e² b ≤ t ≤ 1`, `m ≤ n` and `2q + k ≤ n` with `14 ln(1 + 6/t)/t ≤ 2^k`, all
but a fraction `exp(-4^n t/2)` of the target functions accept every `q`-qubit strategy (all `m`
prepare-and-measure rounds) with average probability at most `2t`. -/
theorem labelFunctionProb_parallelPMRoutingBeats_le_of_pow {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q m k : ℕ) (hmn : m ≤ n) (hq : 2 * q + k ≤ n) {t : ℝ}
    (ht1 : t ≤ 1) (htb : Real.exp 2 * pmRoutingBound m ≤ t)
    (hk : 14 * Real.log (1 + 6 / t) / t ≤ 2 ^ k) :
    labelFunctionProb (fun f => ParallelPMRoutingBeats (X := X) (Y := Y) q m f (2 * t)) ≤
      Real.exp (-(4 ^ n * t / 2)) := by
  have hb0 : 0 < pmRoutingBound m := pmRoutingBound_pos
  have hbt : pmRoutingBound m ≤ t := le_trans (le_mul_of_one_le_left hb0.le
    (Real.one_le_exp (by norm_num))) htb
  have ht0 : 0 < t := hb0.trans_le hbt
  have h := labelFunctionProb_parallelPMRoutingBeats_le_rel hX hY q m (δ := t / 3)
    (by positivity) hbt (X := X) (Y := Y)
  rw [show t + 3 * (t / 3) = 2 * t by ring] at h
  exact h.trans (partitionCount_mul_exp_rel_le hmn hq hb0 ht1 htb hk)

end NLQC.Core.ParallelWorkspace
