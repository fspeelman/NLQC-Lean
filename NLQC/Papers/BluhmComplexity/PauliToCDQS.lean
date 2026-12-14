module

public import NLQC.Papers.BluhmComplexity.Coherent
public import NLQC.Papers.BluhmComplexity.MeasureToCDQS
public import NLQC.Papers.BluhmComplexity.CDQSProperties

@[expose] public section

/-!
# `thm:PaulitoCDQS`: coherent Pauli gives CDQS
-/

namespace NLQC.Papers.BluhmComplexity

open Matrix NLQC NLQC.Core NLQC.Core.ControlledNLQC NLQC.Core.Broadcast
open scoped Kronecker ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The phase function of the CDQS' protocol: `f(x, y) ∧ s ∧ z`. -/
def pauliPhase (f : X → Y → Bool) : X × Fin 2 → Y × Fin 2 → Bool :=
  fun xs yz => f xs.1 yz.1 && decide (xs.2 = 1) && decide (yz.2 = 1)

/-- Alice's embedding `|s⟩ ↦ |x, s⟩`. -/
def secretEmb (x : X) : Matrix ((X × Fin 2) × Unit) (Fin 2) ℂ :=
  Matrix.of fun p s => if p.1.1 = x ∧ p.1.2 = s then 1 else 0

/-- Bob's preparation `|y⟩ ⊗ |+⟩`. -/
noncomputable def plusEmb (y : Y) : Matrix ((Y × Fin 2) × Unit) Unit ℂ :=
  Matrix.of fun p _ => if p.1.1 = y then ((Real.sqrt 2)⁻¹ : ℂ) else 0

theorem isIsometry_secretEmb (x : X) : IsIsometry (secretEmb x) := by
  ext s s'
  simp only [secretEmb, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_one, star_zero]
  by_cases h : s = s' <;> simp [h, ite_and, eq_comm]

theorem isIsometry_plusEmb (y : Y) : IsIsometry (plusEmb y) := by
  have h := sqrt_two_inv_mul_self
  have hs := star_sqrt_two_inv
  ext u u'
  simp only [plusEmb, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_zero, hs]
  simp [h]

/-- The read-out `|z, a⟩ ↦ H|a⟩ ⊗ |z⟩_E`: Hadamard on the qubit, the rest discarded. -/
noncomputable def hadRead (Z : Type) [DecidableEq Z] :
    Matrix (Fin 2 × (Z × Unit)) ((Z × Fin 2) × Unit) ℂ :=
  Matrix.of fun p q => if p.2.1 = q.1.1 then hadVec p.1 q.1.2 else 0

theorem isIsometry_hadRead (Z : Type) [Fintype Z] [DecidableEq Z] : IsIsometry (hadRead Z) := by
  have h := sqrt_two_inv_mul_self
  have hs := star_sqrt_two_inv
  ext ⟨⟨z, a⟩, u⟩ ⟨⟨z', a'⟩, u'⟩
  cases u; cases u'
  simp only [hadRead, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_zero, Finset.univ_unique,
    Finset.sum_singleton, Prod.mk.injEq, and_true]
  by_cases hz : z = z'
  · subst hz
    fin_cases a <;> fin_cases a' <;>
      simp [hadVec, Fin.sum_univ_two, hs] <;> linear_combination 2 * h
  · simp [hz, Ne.symm hz]

/-- **The CDQS' protocol of `thm:PaulitoCDQS`** as a one-round protocol with Bob's input
trivial. -/
noncomputable def pauliProtocol (P : ControlledNLQC Unit Unit ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit)
    ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit)) :
    ControlledNLQC X Y (Fin 2) Unit ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit) :=
  (liftInputs P).pre secretEmb plusEmb isIsometry_secretEmb isIsometry_plusEmb

/-- **The CDQS' protocol of `thm:PaulitoCDQS`**: the referee gets Bob's holding. -/
noncomputable abbrev pauliCDQS (P : ControlledNLQC Unit Unit ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit)
    ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit)) : CDQS X Y (Fin 2) :=
  (pauliProtocol P).toCDQS

theorem pauliCDQS_resource (P : ControlledNLQC Unit Unit ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit)
    ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit)) : (pauliCDQS P).resource = P.resource := rfl

theorem channel_pauliProtocol (P : ControlledNLQC Unit Unit ((X × Fin 2) × Unit)
    ((Y × Fin 2) × Unit) ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit)) (x : X) (y : Y) :
    (pauliProtocol P).channel x y =
      (P.channel () ()).comp (adConj (secretEmb x ⊗ₖ plusEmb y)) := by
  rw [pauliProtocol, channel_pre]
  rfl

/-! ### The ideal outputs -/

/-- The input `|s⟩⟨s| ⊗ 1` (Bob's input trivial). -/
abbrev secretIn (s : Fin 2) : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ :=
  Matrix.single s s (1 : ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)

theorem secretIn_eq (s : Fin 2) :
    secretIn s = vecMulVec (Pi.single (s, ()) 1) (star (Pi.single (s, ()) 1)) := by
  ext ⟨a, u⟩ ⟨b, w⟩
  simp [vecMulVec_apply, Matrix.single_apply, Pi.single_apply, kroneckerMap_apply, ite_and]
  grind

/-- The columns of the ideal coherent isometry. -/
theorem cfPhase_mul_emb_apply (f : X → Y → Bool) (x x' : X) (y y' : Y) (s s' z : Fin 2)
    (u u' w : Unit) :
    (cfPhase (pauliPhase f) * (secretEmb x ⊗ₖ plusEmb y)) (((x', s'), u), ((y', z), u')) (s, w) =
      if x' = x ∧ s' = s ∧ y' = y then (Real.sqrt 2 : ℂ)⁻¹ * sgnC (pauliPhase f (x, s) (y, z))
        else 0 := by
  cases u; cases u'; cases w
  simp only [Matrix.mul_apply, kroneckerMap_apply, ctrlU_apply, phaseFam, scalarFam,
    secretEmb, plusEmb, Matrix.of_apply, Fintype.sum_prod_type, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Finset.univ_unique, Finset.sum_singleton, ite_and]
  simp [Finset.sum_ite_eq']
  by_cases h1 : x' = x <;> by_cases h2 : s' = s <;> by_cases h3 : y' = y <;>
    simp [h1, h2, h3, mul_comm]
  fin_cases z <;> simp

theorem stineComp_apply' {ι κ ν δ ε : Type} [Fintype κ] [Fintype ε] [DecidableEq ε]
    (G : Matrix (ν × δ) κ ℂ) (F : Matrix (κ × ε) ι ℂ) (n : ν) (d : δ) (e : ε) (i : ι) :
    stineComp G F (n, (d, e)) i = ∑ k, G (n, d) k * F (k, e) i := by
  simp only [stineComp, Matrix.submatrix_apply, Matrix.mul_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, id, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

/-- **Ideal correctness**: for `f(x, y) = 1`, Bob's Hadamard read-out of the ideal output on
`|s⟩` is `|s⟩⟨s|`. -/
theorem ideal_bob_read (f : X → Y → Bool) {x : X} {y : Y} (hf : f x y = true) (s : Fin 2) :
    channelOf (hadRead Y) (ptraceA ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit)
      (adConj (cfPhase (pauliPhase f)) (adConj (secretEmb x ⊗ₖ plusEmb y) (secretIn s)))) =
      Matrix.single s s 1 := by
  have h := sqrt_two_inv_mul_self
  rw [← LinearMap.comp_apply (adConj _) (adConj _), adConj_comp_adConj,
    ← LinearMap.comp_apply (ptraceA _ _), ptraceA_comp_adConj,
    ← LinearMap.comp_apply (channelOf (hadRead Y)), channelOf_comp_channelOf, secretIn_eq,
    channelOf_vecMulVec]
  set M := Matrix.of fun k e => ∑ i, stineComp (hadRead Y)
    ((cfPhase (pauliPhase f) * (secretEmb x ⊗ₖ plusEmb y)).submatrix
      (Equiv.prodComm ((Y × Fin 2) × Unit) ((X × Fin 2) × Unit)) id) (k, e) i *
        (Pi.single (s, ()) (1 : ℂ) : Fin 2 × Unit → ℂ) i
  have hM : M = Matrix.of fun r (de : (Y × Unit) × ((X × Fin 2) × Unit)) =>
      if r = s ∧ de = ((y, ()), ((x, s), ())) then (1 : ℂ) else 0 := by
    ext r ⟨⟨d, u⟩, ⟨⟨xe, se⟩, u'⟩⟩
    cases u; cases u'
    simp only [M, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, stineComp_apply', Matrix.submatrix_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, id, hadRead, Fintype.sum_prod_type,
      Finset.univ_unique, Finset.sum_singleton, cfPhase_mul_emb_apply]
    simp only [ite_mul, zero_mul]
    by_cases h1 : d = y <;> by_cases h2 : xe = x <;> by_cases h3 : se = s
    · subst h1 h2 h3
      simp only [pauliPhase, hf, Bool.true_and, and_true, true_and]
      fin_cases r <;> fin_cases se <;>
        simp [hadVec, sgnC, Fin.sum_univ_two] <;> linear_combination 2 * h
    all_goals simp [h1, h2, h3]
  rw [hM]
  ext r r'
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  grind

/-- The input `H|z⟩⟨z|H ⊗ 1`. -/
noncomputable abbrev hadIn (z : Fin 2) : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ :=
  vecMulVec (hadVec z) (star (hadVec z)) ⊗ₖ (1 : Matrix Unit Unit ℂ)

theorem hadIn_eq (z : Fin 2) :
    hadIn z = vecMulVec (fun p : Fin 2 × Unit => hadVec z p.1)
      (star fun p : Fin 2 × Unit => hadVec z p.1) := by
  ext ⟨a, u⟩ ⟨b, w⟩
  simp [vecMulVec_apply, kroneckerMap_apply]

/-- **Ideal security**: for `f(x, y) = 0`, Alice's Hadamard read-out of the ideal output on
`H|z⟩` is `|z⟩⟨z|`. -/
theorem ideal_alice_read (f : X → Y → Bool) {x : X} {y : Y} (hf : f x y = false) (z : Fin 2) :
    channelOf (hadRead X) (ptraceB ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit)
      (adConj (cfPhase (pauliPhase f)) (adConj (secretEmb x ⊗ₖ plusEmb y) (hadIn z)))) =
      Matrix.single z z 1 := by
  have h := sqrt_two_inv_mul_self
  rw [← LinearMap.comp_apply (adConj _) (adConj _), adConj_comp_adConj,
    ← LinearMap.comp_apply (ptraceB _ _), ← channelOf_eq_comp,
    ← LinearMap.comp_apply (channelOf (hadRead X)), channelOf_comp_channelOf, hadIn_eq,
    channelOf_vecMulVec]
  set M := Matrix.of fun k e => ∑ i, stineComp (hadRead X)
    (cfPhase (pauliPhase f) * (secretEmb x ⊗ₖ plusEmb y)) (k, e) i * hadVec z i.1
  have hM : M = Matrix.of fun r (de : (X × Unit) × ((Y × Fin 2) × Unit)) =>
      if r = z ∧ de.1.1 = x ∧ de.2.1.1 = y then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by
    ext r ⟨⟨d, u⟩, ⟨⟨ye, be⟩, u'⟩⟩
    cases u; cases u'
    simp only [M, Matrix.of_apply, stineComp_apply', hadRead, Fintype.sum_prod_type,
      Finset.univ_unique, Finset.sum_singleton, cfPhase_mul_emb_apply, ite_mul, zero_mul]
    by_cases h1 : d = x <;> by_cases h3 : ye = y
    · subst h1 h3
      simp only [pauliPhase, hf, Bool.false_and, sgnC]
      fin_cases r <;> fin_cases z <;>
        simp [hadVec, Fin.sum_univ_two] <;> linear_combination (Real.sqrt 2 : ℂ)⁻¹ * (2 * h)
    all_goals simp [h1, h3]
  rw [hM]
  ext r r'
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Fintype.sum_prod_type, Fin.sum_univ_two]
  by_cases h1 : r = z <;> by_cases h2 : r' = z
  · subst h1 h2
    simp only [↓reduceIte, map_inv₀, Complex.conj_ofReal]
    linear_combination 2 * h
  · subst h1; simp [Ne.symm h2, h2]
  · simp [h1, Ne.symm h1]
  · simp [h1, Ne.symm h1]

/-! ### Correctness and security -/

variable (P : ControlledNLQC Unit Unit ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit)
  ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit))

theorem isChannel_ptraceA' (A B : Type) [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] : IsChannel (ptraceA A B) := by
  have e : ptraceA A B = (ptraceA A B).comp (adConj (1 : Matrix (A × B) (A × B) ℂ)) := by
    ext Z i j; simp
  rw [e, ptraceA_comp_adConj]
  exact isChannel_channelOf (isIsometry_one.submatrix_equiv _ (Equiv.refl _))

theorem traceDist_read_le {f : X → Y → Bool} {ε : ℝ} (h : ImplementsUnitary P (cfPhase (pauliPhase f)) ε)
    {Z : Type} [Fintype Z] [DecidableEq Z]
    (T : Matrix (((X × Fin 2) × Unit) × ((Y × Fin 2) × Unit))
      (((X × Fin 2) × Unit) × ((Y × Fin 2) × Unit)) ℂ →ₗ[ℂ] Matrix Z Z ℂ) (hT : IsChannel T)
    (x : X) (y : Y) {ρ : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ} (hρ : traceNorm ρ = 1) :
    traceDist (T (adConj (cfPhase (pauliPhase f)) (adConj (secretEmb x ⊗ₖ plusEmb y) ρ)))
      (T ((pauliProtocol P).channel x y ρ)) ≤ ε := by
  have e := traceDist_apply_le_diamondError
    ((T.comp (adConj (cfPhase (pauliPhase f)))).comp (adConj (secretEmb x ⊗ₖ plusEmb y)))
    ((T.comp (P.channel () ())).comp (adConj (secretEmb x ⊗ₖ plusEmb y))) hρ
  simp only [LinearMap.comp_apply] at e
  rw [channel_pauliProtocol]
  refine e.trans ?_
  refine (diamondError_comp_channel_le (isChannel_adConj
    ((isIsometry_secretEmb x).kronecker (isIsometry_plusEmb y))) _ _).trans ?_
  refine (diamondError_channel_comp_le hT _ _).trans ?_
  rw [diamondError_symm]
  exact h

/-- **Correctness of `thm:PaulitoCDQS`**: for `f(x, y) = 1` the referee (Bob's second round,
then the Hadamard read-out) recovers `s` with probability at least `1 - ε`. -/
theorem pauliCDQS_correct {f : X → Y → Bool} {ε : ℝ}
    (h : ImplementsUnitary P (cfPhase (pauliPhase f)) ε) : (pauliCDQS P).CorrectC f ε := by
  intro x y hf
  set R := pauliProtocol P
  refine ⟨(channelOf (hadRead Y)).comp ((channelOf (R.decB x y)).comp
    (reindexMap (Equiv.prodComm R.MA R.KB))), (isChannel_channelOf (isIsometry_hadRead Y)).comp
      ((isChannel_channelOf (R.decB_isometry x y)).comp (isChannel_reindexMap _)), fun s => ?_⟩
  have hY : traceNorm (secretIn s) = 1 := by
    rw [traceNorm_kronecker_unit, traceNorm_single_self]
  have hmarg : ((channelOf (hadRead Y)).comp ((channelOf (R.decB x y)).comp
      (reindexMap (Equiv.prodComm R.MA R.KB)))) ((pauliCDQS P).secretState x y s) =
      channelOf (hadRead Y) (ptraceA _ _ (R.channel x y (secretIn s))) := by
    have e := congrArg (fun Φ => Φ (secretIn s)) (R.toCDQS_ptraceA_comp_channel x y)
    simp only [LinearMap.comp_apply] at e
    rw [e, ptraceB_kronecker_unit]
    rfl
  have hT : IsChannel ((channelOf (hadRead Y)).comp
      (ptraceA ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit))) := by
    exact (isChannel_channelOf (isIsometry_hadRead Y)).comp (isChannel_ptraceA' _ _)
  have hdist := traceDist_read_le P h _ hT x y hY
  simp only [LinearMap.comp_apply] at hdist
  rw [ideal_bob_read f hf s] at hdist
  have htr : trace (channelOf (hadRead Y) (ptraceA _ _ (R.channel x y (secretIn s)))) = 1 := by
    rw [← LinearMap.comp_apply (channelOf (hadRead Y)), hT.trace_eq,
      (R.isChannel_channel x y).trace_eq, trace_kronecker, trace_one, trace_single_eq_same]
    simp
  have h1 := one_sub_re_le_traceDist_single htr s
  rw [hmarg]
  linarith

theorem hadMat_conjTranspose : hadMatᴴ = hadMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadMat, hadVec]

theorem hadMat_conj_had (r : Fin 2) :
    hadMat * vecMulVec (hadVec r) (star (hadVec r)) * hadMatᴴ = Matrix.single r r 1 := by
  have hH : hadMat * hadMat = 1 := by
    have := isIsometry_hadMat
    rwa [IsIsometry, hadMat_conjTranspose] at this
  rw [← hadMat_conj_single, hadMat_conjTranspose]
  simp only [← Matrix.mul_assoc, hH, Matrix.one_mul]
  rw [Matrix.mul_assoc, hH, Matrix.mul_one]

/-- **Security of `thm:PaulitoCDQS`**: for `f(x, y) = 0` Alice's output keeps the secret
coherently, so she predicts its Hadamard value with probability `≥ 1 - ε`, and the messages for
`s = 0, 1` are within trace distance `√ε` of their average. -/
theorem pauliCDQS_secure {f : X → Y → Bool} {ε : ℝ}
    (h : ImplementsUnitary P (cfPhase (pauliPhase f)) ε) : (pauliCDQS P).SecureC f (√ε) := by
  intro x y hf
  set R := pauliProtocol P
  set ρ : Fin 2 → Matrix (R.MA × R.KB) (R.MA × R.KB) ℂ :=
    fun r => (pauliCDQS P).secretState x y r
  have hρ := fun r => secretState_density (pauliCDQS P) x y r
  set e : Fin 2 ≃ Fin 2 × Unit := (Equiv.prodPUnit (Fin 2)).symm
  set G := (R.firstStine x y).submatrix id e
  have hG : IsIsometry G := (R.isIsometry_firstStine x y).submatrix_equiv (Equiv.refl _) e
  set G' := G * hadMat
  have hG' : IsIsometry G' := hG.mul isIsometry_hadMat
  set D := stineComp (hadRead X) (R.decA x y)
  have hD : IsIsometry D := isIsometry_stineComp (isIsometry_hadRead X) (R.decA_isometry x y)
  have hchanG : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      channelOf G M = channelOf (R.firstStine x y) (M ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    intro M
    rw [channelOf_submatrix_right, LinearMap.comp_apply]
    congr 1
    ext p q
    simp [e, kroneckerMap_apply]
  -- Alice predicts the Hadamard value of the secret
  have hδ : ∀ z, 1 - ε ≤ (channelOf D (channelOf G' (Matrix.single z z 1)) z z).re := by
    intro z
    have hY : traceNorm (hadIn z) = 1 := by
      rw [traceNorm_kronecker_unit, traceNorm_vecMulVec_hadVec]
    have hmarg : channelOf D (channelOf G' (Matrix.single z z 1)) =
        channelOf (hadRead X) (ptraceB _ _ (R.channel x y (hadIn z))) := by
      rw [← channelOf_comp_adConj, LinearMap.comp_apply, adConj_apply, hadMat_conj_single,
        hchanG, ← channelOf_comp_channelOf, LinearMap.comp_apply,
        ← LinearMap.comp_apply (channelOf (R.decA x y)), ← R.ptraceB_comp_channel]
      rfl
    have hT : IsChannel ((channelOf (hadRead X)).comp
        (ptraceB ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit))) := by
      refine (isChannel_channelOf (isIsometry_hadRead X)).comp ?_
      rw [ptraceB_eq_channelOf]
      exact isChannel_channelOf isIsometry_one
    have hdist := traceDist_read_le P h _ hT x y hY
    simp only [LinearMap.comp_apply] at hdist
    rw [ideal_alice_read f hf z] at hdist
    have htr : trace (channelOf (hadRead X) (ptraceB _ _ (R.channel x y (hadIn z)))) = 1 := by
      rw [← LinearMap.comp_apply (channelOf (hadRead X)), hT.trace_eq,
        (R.isChannel_channel x y).trace_eq, trace_kronecker, trace_one, trace_vecMulVec_hadVec]
      simp
    have h1 := one_sub_re_le_traceDist_single htr z
    rw [hmarg]
    linarith
  have hcore := traceNorm_bob_hadamard_sub_le hG' hD hδ
  -- Bob's states are the CDQS' messages
  have hswap : ∀ r, channelOf (G'.submatrix (Equiv.prodComm _ _) id)
      (vecMulVec (hadVec r) (star (hadVec r))) =
        reindexMap (Equiv.prodComm R.KB R.MA).symm (ρ r) := by
    intro r
    have hG2 : G.submatrix (Equiv.prodComm _ _) id = (R.toCDQS.stine x y).submatrix
        (Equiv.prodCongr (Equiv.prodComm R.KB R.MA) (Equiv.refl _)) id := by
      simp only [G]
      rw [ControlledNLQC.toCDQS_firstStine]
      rfl
    have hG3 : G'.submatrix (Equiv.prodComm _ _) id = G.submatrix (Equiv.prodComm _ _) id * hadMat :=
      by ext p q; simp [G', Matrix.mul_apply]
    rw [hG3, ← channelOf_comp_adConj, LinearMap.comp_apply, adConj_apply, hadMat_conj_had, hG2,
      channelOf_submatrix_prodCongr, LinearMap.comp_apply]
    rfl
  have hdiff : traceNorm (ρ 0 - ρ 1) ≤ 4 * √ε := by
    rw [hswap, hswap, ← map_sub, reindexMap_apply, traceNorm_submatrix_equiv] at hcore
    exact hcore
  have hhalf : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.zero_le_real.mpr (by norm_num)
  refine ⟨(1 / 2 : ℂ) • (ρ 0 + ρ 1), ((hρ 0).1.add (hρ 1).1).smul hhalf, ?_, ?_⟩
  · rw [trace_smul, trace_add, (hρ 0).2, (hρ 1).2]; norm_num
  · intro r
    unfold traceDist
    have e0 : (1 / 2 : ℂ) • (ρ 0 + ρ 1) - ρ 0 = (-(1 / 2) : ℂ) • (ρ 0 - ρ 1) := by
      rw [smul_add, smul_sub]; module
    have e1 : (1 / 2 : ℂ) • (ρ 0 + ρ 1) - ρ 1 = (1 / 2 : ℂ) • (ρ 0 - ρ 1) := by
      rw [smul_add, smul_sub]; module
    fin_cases r
    · simp only [Fin.zero_eta]
      rw [e0, traceNorm_smul]
      simp only [norm_neg, norm_div, norm_one, Complex.norm_ofNat]
      linarith
    · simp only [Fin.mk_one]
      rw [e1, traceNorm_smul]
      simp only [norm_div, norm_one, Complex.norm_ofNat]
      linarith

/-- **`thm:PaulitoCDQS`, the protocol**: an `ε`-implementation of `Cf-PHASE` for
`f(x, y) ∧ s ∧ z` gives a CDQS' for `f` with a one-bit secret, the same resource, correctness
error `ε` (failure probability) and security error `√ε` (trace distance). -/
theorem phase_to_cdqsPrime {f : X → Y → Bool} {ε : ℝ}
    (h : ImplementsUnitary P (cfPhase (pauliPhase f)) ε) :
    (pauliCDQS P).CorrectC f ε ∧ (pauliCDQS P).SecureC f (√ε) :=
  ⟨pauliCDQS_correct P h, pauliCDQS_secure P h⟩

/-! ### The task-level statement -/

/-- **CDQS'** (secret type `S`) with `n` copies of `η` and `m` Bell pairs. -/
def CDQSPrimePlusWith (S : Type) [Fintype S] [DecidableEq S] (f : X → Y → Bool) {RA RB : Type}
    (η : RA × RB → ℂ) (n m : ℕ) (ε δ : ℝ) : Prop :=
  ∃ C : CDQS X Y S, ResourcePlus C.resource η n bellRes m ∧ C.CorrectC f ε ∧ C.SecureC f δ

/-- **Qubit CDQS** with `n` copies of `η` and `m` Bell pairs, `ε`-correct and `ε`-secure. -/
def CDQSPlusWith (f : X → Y → Bool) {RA RB : Type} (η : RA × RB → ℂ) (n m : ℕ) (ε : ℝ) :
    Prop :=
  ∃ C : CDQS X Y (Fin 2), ResourcePlus C.resource η n bellRes m ∧ C.Correct f ε ∧ C.Secure f ε

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem CDQSPlusWith.toCDQSWith {f : X → Y → Bool} {RA RB : Type} {η : RA × RB → ℂ} {n : ℕ}
    {ε : ℝ} (h : CDQSPlusWith f η n 0 ε) : CDQSWith f η n ε := by
  obtain ⟨C, hR, hc, hs⟩ := h
  exact ⟨C, hR.toCopies, hc, hs⟩

/-- `Cf-PHASE` for `f` gives `Cf-PHASE` for `f(x, y) ∧ s ∧ z` with two more Bell pairs. -/
theorem phase_to_pauliPhase [Inhabited X] [Inhabited Y] (f : X → Y → Bool) {RA RB : Type}
    {η : RA × RB → ℂ} {n m : ℕ} {ε : ℝ} (h : PhaseWith f η n m ε) :
    PhaseWith (pauliPhase f) η n (m + 2) ε := by
  obtain ⟨P, hR, hP⟩ := h
  have h1 := hP.andAlice (X' := X × Fin 2) (Y' := Y) Prod.fst id fun xs => decide (xs.2 = 1)
  have h2 := h1.andBob (X' := X × Fin 2) (Y' := Y × Fin 2) id Prod.fst
    fun yz => decide (yz.2 = 1)
  exact ⟨_, resourcePlus_andBob (resourcePlus_andAlice hR _ _ _ _) _ _ _ _, h2⟩

/-- **`thm:PaulitoCDQS`, CDQS'**: `Cf-PAULI` (`V Z V†` on Alice's qubit, any unitary `V`) for `f`
with `n` copies and `m` Bell pairs gives CDQS' for `f` with a one-bit secret, `n` copies and
`m + 2` Bell pairs, correctness `ε`, security `√ε`. -/
theorem pauli_to_cdqsPrime [Inhabited X] [Inhabited Y] (f : X → Y → Bool)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1) {RA RB : Type} {η : RA × RB → ℂ}
    {n m : ℕ} {ε : ℝ} (h : CfUWith f (pauliTarget V) η n m ε) :
    CDQSPrimePlusWith (Fin 2) f η n (m + 2) ε (√ε) := by
  obtain ⟨P, hR, hP⟩ := phase_to_pauliPhase f (cfpauli_to_phase f hV h)
  obtain ⟨hc, hs⟩ := phase_to_cdqsPrime P hP
  exact ⟨pauliCDQS P, hR, hc, hs⟩

/-- **`thm:PaulitoCDQS`**: `Cf-PAULI` for `f` with `n` copies and `m` Bell pairs gives a qubit
CDQS for `f` with `2n` copies and `2m + 4` Bell pairs (two CDQS' instances for the Pauli
one-time pad, `thm:CDQS'toCDQS`), errors `max(2ε, 2√ε)`. An `O(1)` implication. -/
theorem thm_PaulitoCDQS [Inhabited X] [Inhabited Y] (f : X → Y → Bool)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1) {RA RB : Type} {η : RA × RB → ℂ}
    {n m : ℕ} {ε : ℝ} (h : CfUWith f (pauliTarget V) η n m ε) :
    CDQSPlusWith f η (2 * n) (2 * m + 4) (max (2 * ε) (2 * √ε)) := by
  obtain ⟨C, hR, hc, hs⟩ := pauli_to_cdqsPrime f hV h
  obtain ⟨hc', hs'⟩ := cdqsPrime_to_cdqs (C.par C) pauliBasis (hc.par hc) (hs.par hs)
  refine ⟨quantumPad (C.par C) pauliBasis, ?_, ?_, ?_⟩
  · have := hR.prod hR
    rw [show 2 * n = n + n by ring, show 2 * m + 4 = m + 2 + (m + 2) by ring]
    exact this
  · intro x y hf
    obtain ⟨D, hD, he⟩ := hc' x y hf
    exact ⟨D, hD, he.trans (by rw [← two_mul]; exact le_max_left _ _)⟩
  · intro x y hf
    obtain ⟨σ, hσ, hσ1, he⟩ := hs' x y hf
    exact ⟨σ, hσ, hσ1, he.trans (by rw [← two_mul]; exact le_max_right _ _)⟩

/-! ### `thm:CDQSamplification` (quoted from Asadi et al., arXiv:2404.14491), statement only -/

/-- **`thm:CDQSamplification`**: a qubit CDQS for `f` with
correctness and security errors `0.09` (half diamond norm), `c` qubits of communication and
`E` qubits of resource gives, for every `k`, a CDQS for `f` with `k`-qubit secrets, errors
`2^{-a k}` and `O(k c)` communication and `O(k E)` resource qubits (constants uniform in `f`).
Costs are measured as `log₂` of register dimensions. See `cdqsAmplification` in
`CDQSAmplificationLinear.lean` for the proof. -/
def CDQSAmplification : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ K : ℕ, ∀ (X Y : Type) (f : X → Y → Bool) (C : CDQS X Y (Fin 2)),
    C.Correct f 0.09 → C.Secure f 0.09 → ∀ k : ℕ, 1 ≤ k → ∃ C' : CDQS X Y (Fin k → Fin 2),
      C'.Correct f (2 ^ (-(a * k))) ∧ C'.Secure f (2 ^ (-(a * k))) ∧
      Real.logb 2 (Fintype.card C'.RA * Fintype.card C'.RB) ≤
        K * k * Real.logb 2 (Fintype.card C.RA * Fintype.card C.RB) + K * k ∧
      Real.logb 2 (Fintype.card C'.MA * Fintype.card C'.MB) ≤
        K * k * Real.logb 2 (Fintype.card C.MA * Fintype.card C.MB) + K * k

end NLQC.Papers.BluhmComplexity
