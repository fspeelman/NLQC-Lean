module

public import NLQC.Core.PBT.PortBasedGeneral

@[expose] public section

/-!
# Port-based teleportation with a resource `(O ⊗ 𝟙)|Φ⁺⟩^{⊗N}`

The optimized resources of port-based teleportation (Mozrzymas–Studziński–Strelchuk–Horodecki,
arXiv:1707.08456v1, Section 4; Yoshida–Koizumi–Studziński–Quintino–Murao, arXiv:2408.11902v3,
Eqs. (`covariant_resource_state`), (`covariant_O`)) have the form
`ψ_O = (O ⊗ 𝟙)|Φ⁺⟩^{⊗N}`, i.e. `ψ_O(a, b) = d^{-N/2} O_{ab}` (`opResource O`), for an operator
`O` on Alice's ports. With a POVM `E` on Alice's input and ports (`povmInstrument`):

* `isUnitVector_opResource`: `ψ_O` is normalized iff `tr(O†O) = d^N`;
* `scoreU_genChannel_opResource`: the entanglement fidelity is
  `F = d⁻² ∑ᵢ Re tr(Eᵢ (𝟙 ⊗ O) ηᵢ (𝟙 ⊗ O)†)`, with the port signals `ηᵢ` of the maximally
  entangled resource (`signal`), generalizing `scoreU_channel` ([BK, Lemma A.1]);
* `isUnitarilyCovariant_genChannel_opResource`: if `O` commutes with every `Ū^{⊗N}` and every
  `Eᵢ` commutes with `U ⊗ Ū^{⊗N}` (`aliceConj U`), the channel is unitarily covariant.
-/

namespace NLQC.Core.PortBased

open Matrix NLQC NLQC.Math ClassicalCommunication
open scoped Kronecker ComplexOrder MatrixOrder

variable {α : Type} [Fintype α] [DecidableEq α] {N : ℕ}

/-- The resource `(O ⊗ 𝟙)|Φ⁺⟩^{⊗N}`: `ψ_O(a, b) = d^{-N/2} O_{ab}` on Alice's ports `a` and Bob's
ports `b`. -/
noncomputable def opResource (O : Matrix (Fin N → α) (Fin N → α) ℂ) :
    (Fin N → α) × (Fin N → α) → ℂ :=
  fun p => (((√((Fintype.card α : ℝ) ^ N))⁻¹ : ℝ) : ℂ) * O p.1 p.2

/-- `ψ_𝟙 = Φ⁺^{⊗N}`. -/
theorem opResource_one : opResource (1 : Matrix (Fin N → α) (Fin N → α) ℂ) =
    maxEntangled (Fin N → α) := by
  funext p
  simp only [opResource, maxEntangled, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    invSqrtCard_fun_eq]

omit [DecidableEq α] in
theorem card_pow_pos [Nonempty α] : (0 : ℝ) < (Fintype.card α : ℝ) ^ N := by
  have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  positivity

omit [DecidableEq α] in
theorem invSqrt_mul_self_card_pow [Nonempty α] :
    (√((Fintype.card α : ℝ) ^ N))⁻¹ * (√((Fintype.card α : ℝ) ^ N))⁻¹ =
      ((Fintype.card α : ℝ) ^ N)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt card_pow_pos.le]

/-- `∑_{a,b} |O_{ab}|² = Re tr(O†O)`. -/
theorem sum_normSq_eq_re_trace {ι : Type*} [Fintype ι] (O : Matrix ι ι ℂ) :
    ∑ p : ι × ι, Complex.normSq (O p.1 p.2) = (trace (Oᴴ * O)).re := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [conjTranspose_apply, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

omit [DecidableEq α] in
/-- **Normalization**: `ψ_O` is a unit vector iff `Re tr(O†O) = d^N`. -/
theorem isUnitVector_opResource [Nonempty α] {O : Matrix (Fin N → α) (Fin N → α) ℂ}
    (hO : (trace (Oᴴ * O)).re = (Fintype.card α : ℝ) ^ N) : IsUnitVector (opResource O) := by
  unfold IsUnitVector
  simp only [opResource, Complex.normSq_mul, Complex.normSq_ofReal]
  rw [← Finset.mul_sum, sum_normSq_eq_re_trace, hO, invSqrt_mul_self_card_pow]
  exact inv_mul_cancel₀ card_pow_pos.ne'

/-! ### The Kraus operators -/

/-- The Kraus operator `K_{i,w,y} |c⟩ = d^{-N/2} ∑ₓ ⟨y| Mᵢ |c, join i x w⟩ |x⟩` for a family `M`
of operators on Alice's input and ports (for the resource `ψ_O` and the POVM `E`,
`Mᵢ = √Eᵢ (𝟙 ⊗ O)`). -/
noncomputable def krausOpM (M : Fin N → Matrix (Alice α N) (Alice α N) ℂ) (i : Fin N)
    (w : Rest α N i) (y : Alice α N) : Matrix α α ℂ :=
  Matrix.of fun x c => (((√((Fintype.card α : ℝ) ^ N))⁻¹ : ℝ) : ℂ) * M i y (c, join i x w)

/-- `(M (𝟙 ⊗ O))_{p, (c, b)} = ∑ₐ M_{p, (c, a)} O_{ab}`. -/
theorem mul_one_kronecker_apply {ι : Type*} (M : Matrix ι (Alice α N) ℂ)
    (O : Matrix (Fin N → α) (Fin N → α) ℂ) (p : ι) (c : α) (b : Fin N → α) :
    (M * ((1 : Matrix α α ℂ) ⊗ₖ O)) p (c, b) = ∑ a, M p (c, a) * O a b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c]
  · simp [kroneckerMap_apply]
  · intro c' _ hc'
    simp [kroneckerMap_apply, hc']
  · simp

/-- The Kraus operators of `genChannel ψ_O (povmInstrument E)` are those of `Mᵢ = √Eᵢ (𝟙 ⊗ O)`. -/
theorem genKraus_opResource_povmInstrument (O : Matrix (Fin N → α) (Fin N → α) ℂ)
    (E : Fin N → Matrix (Alice α N) (Alice α N) ℂ) (hE : ∀ i, (E i).PosSemidef)
    (hsum : ∑ i, E i = 1) (i : Fin N) (w : Rest α N i) (k : Unit) (y : Alice α N) :
    genKraus (opResource O) (povmInstrument E hE hsum) i w k y =
      krausOpM (fun j => msqrt (E j) * (1 ⊗ₖ O)) i w y := by
  ext x c
  simp only [genKraus, krausOpM, povmInstrument, opResource, of_apply, mul_one_kronecker_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem genChannel_opResource_eq_sum (O : Matrix (Fin N → α) (Fin N → α) ℂ)
    (E : Fin N → Matrix (Alice α N) (Alice α N) ℂ) (hE : ∀ i, (E i).PosSemidef)
    (hsum : ∑ i, E i = 1) (X : Matrix α α ℂ) :
    genChannel (opResource O) (povmInstrument E hE hsum) X =
      ∑ i, ∑ q : Rest α N i × Alice α N,
        krausOpM (fun j => msqrt (E j) * (1 ⊗ₖ O)) i q.1 q.2 * X *
          (krausOpM (fun j => msqrt (E j) * (1 ⊗ₖ O)) i q.1 q.2)ᴴ := by
  rw [genChannel_eq_sum_genKraus]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_unique]
  simp only [genKraus_opResource_povmInstrument]

/-! ### Entanglement fidelity -/

/-- `|vᵢ,w⟩` through `𝟙 ⊗ O`: `((𝟙 ⊗ O) vᵢ,w)(x, a) = O(a, join i x w)`. -/
theorem kronecker_one_mulVec_portVec (O : Matrix (Fin N → α) (Fin N → α) ℂ) (i : Fin N)
    (w : Rest α N i) (p : Alice α N) :
    ((1 ⊗ₖ O) *ᵥ portVec i w) p = O p.2 (join i p.1 w) := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, portVec, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq']

theorem frobInner_one_sliceAt_genStine_opResource (O : Matrix (Fin N → α) (Fin N → α) ℂ)
    (E : Fin N → Matrix (Alice α N) (Alice α N) ℂ) (hE : ∀ i, (E i).PosSemidef)
    (hsum : ∑ i, E i = 1) (i : Fin N) (w : Rest α N i) (k : Unit) (y : Alice α N) :
    frobInner (1 : Matrix α α ℂ)
        (sliceAt (genStine (opResource O) (povmInstrument E hE hsum)) (⟨i, w⟩, (k, y))) =
      (((√((Fintype.card α : ℝ) ^ N))⁻¹ : ℝ) : ℂ) *
        (msqrt (E i) *ᵥ ((1 ⊗ₖ O) *ᵥ portVec i w)) y := by
  have h1 : frobInner (1 : Matrix α α ℂ)
      (sliceAt (genStine (opResource O) (povmInstrument E hE hsum)) (⟨i, w⟩, (k, y))) =
      ∑ x, genStine (opResource O) (povmInstrument E hE hsum) (x, (⟨i, w⟩, (k, y))) x := by
    unfold frobInner
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  rw [h1]
  have h2 : (msqrt (E i) *ᵥ ((1 ⊗ₖ O) *ᵥ portVec i w)) y =
      ∑ x, ∑ a, msqrt (E i) y (x, a) * O a (join i x w) := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [kronecker_one_mulVec_portVec]
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [genStine, povmInstrument, opResource, of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **Entanglement fidelity of PBT with the resource `ψ_O`** (generalizing [BK, Lemma A.1]):
`F = d⁻² ∑ᵢ Re tr(Eᵢ (𝟙 ⊗ O) ηᵢ (𝟙 ⊗ O)†)`. -/
theorem scoreU_genChannel_opResource [Nonempty α] (O : Matrix (Fin N → α) (Fin N → α) ℂ)
    (E : Fin N → Matrix (Alice α N) (Alice α N) ℂ) (hE : ∀ i, (E i).PosSemidef)
    (hsum : ∑ i, E i = 1) :
    scoreU (1 : Matrix α α ℂ) (genChannel (opResource O) (povmInstrument E hE hsum)) =
      ((Fintype.card α : ℝ) ^ 2)⁻¹ *
        ∑ i, (trace (E i * ((1 ⊗ₖ O) * signal i * (1 ⊗ₖ O)ᴴ))).re := by
  set s : ℝ := (√((Fintype.card α : ℝ) ^ N))⁻¹
  have hss : s * s = ((Fintype.card α : ℝ) ^ N)⁻¹ := invSqrt_mul_self_card_pow
  have hU (f : Unit × Alice α N → ℝ) : ∑ ko, f ko = ∑ y, f ((), y) := by
    rw [Fintype.sum_prod_type, Fintype.sum_unique]
  rw [genChannel, scoreU_channelOf, Fintype.sum_prod_type, Fintype.sum_sigma]
  simp only [hU]
  simp only [frobInner_one_sliceAt_genStine_opResource, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_inv, Complex.normSq_natCast]
  simp only [← Finset.mul_sum, sum_normSq_msqrt_mulVec (hE _)]
  have htr (i : Fin N) : trace (E i * ((1 ⊗ₖ O) * signal i * (1 ⊗ₖ O)ᴴ)) =
      ((Fintype.card α : ℂ) ^ N)⁻¹ * ∑ w : Rest α N i,
        star ((1 ⊗ₖ O) *ᵥ portVec i w) ⬝ᵥ (E i *ᵥ ((1 ⊗ₖ O) *ᵥ portVec i w)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, trace_mul_signal]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp only [htr]
  have hc : ((Fintype.card α : ℂ) ^ N)⁻¹ = ((((Fintype.card α : ℝ) ^ N)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  simp only [hc, Complex.re_ofReal_mul, Complex.re_sum, ← Finset.mul_sum]
  rw [← hss]
  ring

/-! ### Covariance -/

/-- **Kraus covariance**: if `𝒰 = U ⊗ Ū^{⊗N}` commutes with every `Mᵢ`, then
`K_{i,w,y} U = ∑_{w',p} (U^{⊗(N-1)})_{w w'} 𝒰_{y p} U K_{i,w',p}`. -/
theorem krausOpM_mul_unitary {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ)
    {M : Fin N → Matrix (Alice α N) (Alice α N) ℂ}
    (hM : ∀ i, Commute (aliceConj U) (M i)) (i : Fin N) (w : Rest α N i)
    (y : Alice α N) :
    krausOpM M i w y * U = ∑ q : Rest α N i × Alice α N,
      (restPow U i w q.1 * aliceConj U y q.2) • (U * krausOpM M i q.1 q.2) := by
  set S := M i
  set W := aliceConj (N := N) U
  set s : ℂ := (((√((Fintype.card α : ℝ) ^ N))⁻¹ : ℝ) : ℂ)
  have hWW : W * Wᴴ = 1 := by
    have := mem_unitaryGroup_iff.mp (aliceConj_mem_unitaryGroup (N := N) hU)
    rwa [star_eq_conjTranspose] at this
  set T := W * S with hTdef
  have hS : S = T * Wᴴ := by
    rw [hTdef, (hM i).eq, Matrix.mul_assoc, hWW, Matrix.mul_one]
  have hSe : ∀ q, S y q = ∑ q', T y q' * star (W q q') := fun q => by
    conv_lhs => rw [hS]
    simp [Matrix.mul_apply, conjTranspose_apply]
  have hWc : ∀ (c' : α) (b : Fin N → α) (q : Alice α N),
      star (W (c', b) q) = star (U c' q.1) * ∏ m, U (b m) (q.2 m) := fun c' b q => by
    simp [W, aliceConj_apply, star_prod]
  ext x c
  simp only [Matrix.mul_apply, krausOpM, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hP : ∀ (x' : α) (w' : Rest α N i),
      ∏ m, U (join i x w m) (join i x' w' m) = U x x' * restPow U i w w' := fun x' w' => by
    rw [prod_eq_mul_prod_ne i, join_apply_self, join_apply_self]
    congr 1
    simp only [restPow, kroneckerPi_apply]
    exact Finset.prod_congr rfl fun m _ => by rw [join_apply_of_ne _ _ _ m.2,
      join_apply_of_ne _ _ _ m.2]
  have hT : ∀ q, T y q = ∑ p, W y p * M i p q := fun q => by
    simp [hTdef, Matrix.mul_apply, S]
  have hR : ∑ q : Rest α N i × Alice α N, restPow U i w q.1 * W y q.2 *
        ∑ j, U x j * (s * M i q.2 (c, join i j q.1)) =
      s * ∑ j, ∑ w', U x j * restPow U i w w' * T y (c, join i j w') := by
    calc ∑ q : Rest α N i × Alice α N, restPow U i w q.1 * W y q.2 *
          ∑ j, U x j * (s * M i q.2 (c, join i j q.1))
        = ∑ w' : Rest α N i, ∑ p : Alice α N, ∑ j, restPow U i w w' * W y p *
            (U x j * (s * M i p (c, join i j w'))) := by
          rw [Fintype.sum_prod_type]; simp only [Finset.mul_sum]
      _ = ∑ w' : Rest α N i, ∑ j, ∑ p : Alice α N, restPow U i w w' * W y p *
            (U x j * (s * M i p (c, join i j w'))) :=
          Finset.sum_congr rfl fun w' _ => Finset.sum_comm
      _ = ∑ j, ∑ w' : Rest α N i, ∑ p : Alice α N, restPow U i w w' * W y p *
            (U x j * (s * M i p (c, join i j w'))) := Finset.sum_comm
      _ = s * ∑ j, ∑ w', U x j * restPow U i w w' * T y (c, join i j w') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w' _ => ?_
          rw [hT, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
  have hL : ∑ j, s * M i y (j, join i x w) * U j c =
      s * ∑ j, ∑ w', U x j * restPow U i w w' * T y (c, join i j w') := by
    have e1 : ∀ j, s * M i y (j, join i x w) * U j c =
        s * ∑ q' : Alice α N, T y q' * (∏ m, U (join i x w m) (q'.2 m)) *
          (star (U j q'.1) * U j c) := fun j => by
      rw [show M i y (j, join i x w) = S y (j, join i x w) from rfl, hSe]
      simp only [hWc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q' _ => ?_
      ring
    simp only [e1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_star_mul_unitary hU, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
    · simp only [↓reduceIte]
      rw [← sum_join i (fun q2 => T y (c, q2) * ∏ m, U (join i x w m) (q2 m))]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w' _ => ?_
      rw [hP]; ring
    · intro b _ hb; simp [hb]
    · simp
  rw [hL, hR]

/-- **Covariance of the Kraus family `krausOpM M`** if `𝒰` commutes with every `Mᵢ`. -/
theorem sum_krausOpM_covariant {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ)
    {M : Fin N → Matrix (Alice α N) (Alice α N) ℂ}
    (hM : ∀ i, Commute (aliceConj U) (M i)) (X : Matrix α α ℂ) :
    ∑ i, ∑ q : Rest α N i × Alice α N,
        krausOpM M i q.1 q.2 * (U * X * Uᴴ) * (krausOpM M i q.1 q.2)ᴴ =
      U * (∑ i, ∑ q : Rest α N i × Alice α N,
        krausOpM M i q.1 q.2 * X * (krausOpM M i q.1 q.2)ᴴ) * Uᴴ := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  have hV : restPow U i ⊗ₖ aliceConj (N := N) U ∈ unitaryGroup (Rest α N i × Alice α N) ℂ :=
    kronecker_mem_unitaryGroup (kroneckerPi_mem_unitaryGroup fun _ => hU)
      (aliceConj_mem_unitaryGroup hU)
  have key := sum_mul_mul_conjTranspose_eq_of_mix
    (fun q : Rest α N i × Alice α N => krausOpM M i q.1 q.2 * U)
    (fun q => U * krausOpM M i q.1 q.2) hV
    (fun q => by rw [krausOpM_mul_unitary hU hM]; rfl) X
  simp only [conjTranspose_mul, Matrix.mul_assoc] at key ⊢
  exact key

/-- `𝟙 ⊗ O` commutes with `U ⊗ Ū^{⊗N}` when `O` commutes with `Ū^{⊗N}`. -/
theorem commute_aliceConj_kronecker_one {U : Matrix α α ℂ} {O : Matrix (Fin N → α) (Fin N → α) ℂ}
    (hO : Commute (kroneckerPi fun _ : Fin N => U.map star) O) :
    Commute (aliceConj (N := N) U) (1 ⊗ₖ O) := by
  unfold Commute SemiconjBy aliceConj
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hO.eq]

/-- **Covariance of PBT with the resource `ψ_O`**: if `O` commutes with every `Ū^{⊗N}` and every
POVM element commutes with every `U ⊗ Ū^{⊗N}`, then `𝓔(U X U†) = U 𝓔(X) U†`. -/
theorem isUnitarilyCovariant_genChannel_opResource (O : Matrix (Fin N → α) (Fin N → α) ℂ)
    (E : Fin N → Matrix (Alice α N) (Alice α N) ℂ) (hE : ∀ i, (E i).PosSemidef)
    (hsum : ∑ i, E i = 1)
    (hO : ∀ U ∈ unitaryGroup α ℂ, Commute (kroneckerPi fun _ : Fin N => U.map star) O)
    (hEU : ∀ U ∈ unitaryGroup α ℂ, ∀ i, Commute (aliceConj (N := N) U) (E i)) :
    IsUnitarilyCovariant (genChannel (opResource O) (povmInstrument E hE hsum)) := by
  intro U hU X
  rw [genChannel_opResource_eq_sum, genChannel_opResource_eq_sum]
  refine sum_krausOpM_covariant hU (fun i => ?_) X
  exact Commute.mul_right (Commute.cfc_real (hEU U hU i).symm Real.sqrt).symm
    (commute_aliceConj_kronecker_one (hO U hU))

end NLQC.Core.PortBased
