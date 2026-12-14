module

public import NLQC.Core.Protocols.DoubleGroupProtocol
public import NLQC.Core.Protocols.DiagonalPhase
public import NLQC.Core.Protocols.FiniteGroupDiagonal
public import NLQC.Core.Protocols.LOSCCDefs
public import NLQC.Core.Protocols.ControlledDilation
public import NLQC.Math.ProjectiveRepresentation
public import NLQC.Math.FourierBasis

@[expose] public section

/-!
# The controlled projective-group protocol
-/

namespace NLQC.Core

open Matrix Complex NLQC NLQC.Math
open scoped Kronecker

section ControlledGate

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
variable [Fintype β] [DecidableEq β]

/-- A controlled gate `∑ₓ Pₓ ⊗ Vₓ` with isometric branches is an isometry. -/
theorem controlledGate_conjTranspose_mul_self (P : ProjectiveResolution ι α)
    {V : ι → Matrix β β ℂ} (hV : ∀ x, (V x)ᴴ * V x = 1) :
    (controlledGate P V)ᴴ * controlledGate P V = 1 := by
  rw [controlledGate, conjTranspose_sum, Matrix.sum_mul]
  have h : ∀ i, (P.proj i ⊗ₖ V i)ᴴ * ∑ j, P.proj j ⊗ₖ V j = P.proj i ⊗ₖ (1 : Matrix β β ℂ) := by
    intro i
    rw [Matrix.mul_sum, Finset.sum_eq_single i]
    · rw [conjTranspose_kronecker, (P.isHermitian_proj i).eq, ← mul_kronecker_mul,
        P.proj_mul_proj, hV]
      simp
    · intro j _ hj
      rw [conjTranspose_kronecker, (P.isHermitian_proj i).eq, ← mul_kronecker_mul,
        P.proj_mul_proj]
      simp [Ne.symm hj]
    · simp
  simp only [h]
  rw [← sum_kronecker, P.sum_proj, one_kronecker_one]

/-- A controlled gate with unitary branches is unitary. -/
theorem controlledGate_mem_unitaryGroup (P : ProjectiveResolution ι α) {V : ι → Matrix β β ℂ}
    (hV : ∀ x, V x ∈ unitaryGroup β ℂ) : controlledGate P V ∈ unitaryGroup (α × β) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact controlledGate_conjTranspose_mul_self P fun x => by
    have := hV x
    rwa [mem_unitaryGroup_iff', star_eq_conjTranspose] at this

end ControlledGate

section Readout

theorem invSqrtCard_sq_mul_card' (G : Type*) [Fintype G] [Nonempty G] :
    invSqrtCard G ^ 2 * Fintype.card G = 1 := by
  have h : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [invSqrtCard, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- A flat readout basis for a register `G`: the rows `|G|^{-1/2} φ(m, ·)`, `m ∈ M`, of a
matrix with orthonormal columns, all of whose phases `φ(m, j)` have modulus one. -/
structure FlatReadout (G M : Type) [Fintype G] [DecidableEq G] [Fintype M] where
  /-- The phases `φ(m, j)`. -/
  phase : M → G → ℂ
  norm_phase : ∀ m j, ‖phase m j‖ = 1
  /-- Column orthogonality `∑ₘ φ̄(m, j) φ(m, j') = |G| δ_{jj'}`. -/
  orthogonal : ∀ j j', ∑ m, star (phase m j) * phase m j' =
    if j = j' then (Fintype.card G : ℂ) else 0

namespace FlatReadout

variable {G M : Type} [Fintype G] [DecidableEq G] [Fintype M] (φ : FlatReadout G M)

/-- The readout matrix `C_{mj} = |G|^{-1/2} φ(m, j)`. -/
noncomputable def matrix : Matrix M G ℂ := of fun m j => (invSqrtCard G : ℂ) * φ.phase m j

theorem star_phase_mul_phase (m : M) (j : G) : star (φ.phase m j) * φ.phase m j = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    φ.norm_phase]
  norm_num

theorem matrix_conjTranspose_mul_self : φ.matrixᴴ * φ.matrix = 1 := by
  ext j j'
  have hterm : ∀ m, φ.matrixᴴ j m * φ.matrix m j' =
      ((invSqrtCard G ^ 2 : ℝ) : ℂ) * (star (φ.phase m j) * φ.phase m j') := fun m => by
    simp only [matrix, conjTranspose_apply, of_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    push_cast
    ring
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun m _ => hterm m, ← Finset.mul_sum,
    φ.orthogonal, Matrix.one_apply]
  split_ifs with h
  · have : Nonempty G := ⟨j⟩
    exact_mod_cast invSqrtCard_sq_mul_card' G
  · simp

/-- **The Fourier readout** of [Yu, `eqn5`]: for a labelling `⌜·⌝ : G ≃ Fin N` of the group
elements by the integers `0, …, N - 1`, the phases `φ(m, j) = e^{2πi m ⌜j⌝/N}`, i.e. the
rows of `F = N^{-1/2} ∑_{m, j} e^{2πi mj/N} |m⟩⟨j|`. -/
noncomputable def fourier (lab : G ≃ Fin (Fintype.card G)) : FlatReadout G (Fin (Fintype.card G))
    where
  phase m j := fourierPhase (Fintype.card G) m (lab j)
  norm_phase _ _ := norm_fourierPhase _ _ _
  orthogonal j j' := by
    rw [sum_star_fourierPhase_mul]
    simp only [lab.injective.eq_iff]

end FlatReadout

end Readout

section Protocol

variable {G ι ιA ιB M : Type} [Group G] [Fintype G] [DecidableEq G]
variable [Fintype ι] [DecidableEq ι] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
variable [Fintype M]
variable (V : UnitaryProjectiveRep G ιB)

/-- The twist `λ(k, j⁻¹)/λ(j⁻¹, j)` of [Yu, `eqn5`]. -/
noncomputable def yuTwist (k j : G) : ℂ := V.factor k j⁻¹ / V.factor j⁻¹ j

omit [Fintype G] [DecidableEq G] in
theorem norm_yuTwist (k j : G) : ‖yuTwist V k j‖ = 1 := by
  rw [yuTwist, norm_div, V.norm_factor, V.norm_factor, div_one]

omit [Fintype G] [DecidableEq G] in
/-- The twist identity at `j = l k`: `λ(k, (lk)⁻¹)/λ((lk)⁻¹, lk) • V (l⁻¹) V (l k) = V k`. -/
theorem yuTwist_smul_mul (k l : G) : yuTwist V k (l * k) • (V l⁻¹ * V (l * k)) = V k := by
  have hk : k * (l * k)⁻¹ = l⁻¹ := by group
  have h := V.twist_smul_mul_eq k (l * k)
  rw [hk] at h
  exact h

/-- Alice's twisted shift `R_k = ∑ⱼ λ(k, j⁻¹)/λ(j⁻¹, j) |j k⁻¹⟩⟨j|` [Yu, `eqn5`]. -/
noncomputable def twistedShift (k : G) : Matrix G G ℂ :=
  monomialMatrix (Equiv.mulRight k⁻¹) (yuTwist V k)

omit [Fintype G] in
theorem twistedShift_apply (k l j : G) :
    twistedShift V k l j = if l = j * k⁻¹ then yuTwist V k j else 0 := by
  unfold twistedShift
  rw [monomialMatrix_apply]
  rfl

theorem twistedShift_mem_unitaryGroup (k : G) : twistedShift V k ∈ unitaryGroup G ℂ :=
  monomialMatrix_mem_unitaryGroup _ (norm_yuTwist V k)

variable (P : ProjectiveResolution ι ιA) (g : ι → G) (φ : FlatReadout G M)

/-- Alice's controlled twisted shift `∑ᵢ Pᵢ ⊗ R_{gᵢ}` on her data and resource half. -/
noncomputable def controlledTwistedShift : Matrix (ιA × G) (ιA × G) ℂ :=
  controlledGate P fun i => twistedShift V (g i)

/-- **Yu's shared measurement** [Yu, Fig. 1]: maximally entangled resource on `G × G`;
Alice applies `∑ᵢ Pᵢ ⊗ R_{gᵢ}` and measures her resource half (outcome `l`), Bob applies
the controlled `V` and measures his resource half in the flat basis `φ` (outcome `m`). -/
noncomputable def projectiveGroupMeasurement : SharedMeasurement ιA ιB G G G M where
  resource := maxEntangled G
  resource_unit := isUnitVector_maxEntangled'
  krausA l := (controlledTwistedShift V P g).submatrix (fun a => (a, l)) id
  krausB := controlledRowKraus V φ.matrix
  normalizedA := by
    rw [sum_conjTranspose_rowSlice']
    exact controlledGate_conjTranspose_mul_self P fun i => by
      have := twistedShift_mem_unitaryGroup V (g i)
      rwa [mem_unitaryGroup_iff', star_eq_conjTranspose] at this
  normalizedB := sum_controlledRowKraus _ V.conjTranspose_mul_self _
    φ.matrix_conjTranspose_mul_self

omit [Fintype G] in
theorem controlledTwistedShift_slice (l r : G) :
    ((controlledTwistedShift V P g).submatrix (fun a => (a, l)) id).submatrix id
        (fun a => (a, r)) = ∑ i, twistedShift V (g i) l r • P.proj i := by
  rw [submatrix_submatrix, controlledTwistedShift, controlledGate, submatrix_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_id, Function.id_comp, kronecker_submatrix_snd]

/-- **The branch before correction** [Yu, `eqn7`, measurement step]: the outcome `(l, m)`
selects `j = l gᵢ` in sector `i`. -/
theorem branch_projectiveGroupMeasurement (l : G) (m : M) :
    (projectiveGroupMeasurement V P g φ).branch l m =
      ∑ i, ((invSqrtCard G : ℂ) * (yuTwist V (g i) (l * g i) * φ.matrix m (l * g i))) •
        (P.proj i ⊗ₖ V (l * g i)) := by
  rw [SharedMeasurement.branch, kronecker_mul_insertResource]
  simp only [projectiveGroupMeasurement, controlledTwistedShift_slice, controlledRowKraus_slice,
    maxEntangled, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [sum_kronecker, smul_kronecker, kronecker_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (l * g i)]
  · simp only [twistedShift_apply, mul_inv_cancel_right, ↓reduceIte]
    congr 1
    ring
  · intro r _ hr
    have : l ≠ r * (g i)⁻¹ := fun h => hr (by rw [h, inv_mul_cancel_right])
    simp only [twistedShift_apply, this, ↓reduceIte, mul_zero, zero_smul]
  · simp

/-- Alice's correction `D_{lm} = ∑ᵢ φ̄(m, l gᵢ) Pᵢ` [Yu, `eqn5`]. -/
noncomputable def yuCorrectionA (l : G) (m : M) : Matrix ιA ιA ℂ :=
  P.spectral fun i => star (φ.phase m (l * g i))

theorem yuCorrectionA_mem_unitaryGroup (l : G) (m : M) :
    yuCorrectionA P g φ l m ∈ unitaryGroup ιA ℂ :=
  P.spectral_mem_unitaryGroup fun i => by rw [norm_star, φ.norm_phase]

/-- **Every corrected branch is `|G|⁻¹ U`** [Yu, `eqn7`]: after Alice's `D_{lm}` and Bob's
`V (l⁻¹)`, the outcome `(l, m)` leaves `|G|⁻¹ ∑ᵢ Pᵢ ⊗ V (gᵢ)`. -/
theorem correctedBranch_projectiveGroupMeasurement (l : G) (m : M) :
    (yuCorrectionA P g φ l m ⊗ₖ V l⁻¹) * (projectiveGroupMeasurement V P g φ).branch l m =
      (Fintype.card G : ℂ)⁻¹ • controlledGate P fun i => V (g i) := by
  rw [branch_projectiveGroupMeasurement, Matrix.mul_sum, controlledGate, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, ← mul_kronecker_mul, yuCorrectionA,
    ProjectiveResolution.spectral_mul_proj, smul_kronecker, smul_smul,
    ← yuTwist_smul_mul V (g i) l, kronecker_smul, smul_smul]
  congr 1
  have hN : ((invSqrtCard G : ℂ)) ^ 2 * (Fintype.card G : ℂ) = 1 := by
    exact_mod_cast invSqrtCard_sq_mul_card' G
  have hs : ((invSqrtCard G : ℂ)) ^ 2 = (Fintype.card G : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left hN
  have hφ := φ.star_phase_mul_phase m (l * g i)
  simp only [FlatReadout.matrix, of_apply]
  linear_combination (yuTwist V (g i) (l * g i) * (invSqrtCard G : ℂ) ^ 2) * hφ +
    yuTwist V (g i) (l * g i) * hs

/-- **Yu's protocol** [Yu, Fig. 1]: the shared measurement followed by Alice's `D_{lm}` and
Bob's `V (l⁻¹)`. Both quantum messages are one-dimensional. -/
noncomputable def projectiveGroupProtocol :
    NLQC.ClassicalCommunication.FiniteClassicalProtocol ιA ιB G G ιA ιB Unit Unit G M Unit
      Unit ιA ιB Unit Unit :=
  (projectiveGroupMeasurement V P g φ).toProtocol (yuCorrectionA P g φ) (fun l _ => V l⁻¹)
    (yuCorrectionA_mem_unitaryGroup P g φ) (fun l _ => V.mem_unitaryGroup l⁻¹)

omit [Fintype G] [DecidableEq G] in
theorem controlledGate_projectiveRep_mem_unitaryGroup :
    (controlledGate P fun i => V (g i)) ∈ unitaryGroup (ιA × ιB) ℂ :=
  controlledGate_mem_unitaryGroup P fun i => V.mem_unitaryGroup (g i)

/-- **Exact implementation** [Yu, Sec. II]: the protocol implements
`U = ∑ᵢ Pᵢ ⊗ V (gᵢ)` exactly. -/
theorem operationalChannel_projectiveGroupProtocol :
    (projectiveGroupProtocol V P g φ).operationalChannel =
      adConj (controlledGate P fun i => V (g i)) :=
  SharedMeasurement.operationalChannel_toProtocol_eq_adConj
    (controlledGate_projectiveRep_mem_unitaryGroup V P g) (fun _ _ => (Fintype.card G : ℂ)⁻¹)
    (correctedBranch_projectiveGroupMeasurement V P g φ)

theorem resource_projectiveGroupProtocol :
    (projectiveGroupProtocol V P g φ).resource = maxEntangled G := rfl

theorem hasQuantumFootprint_projectiveGroupProtocol :
    (projectiveGroupProtocol V P g φ).HasQuantumFootprint (Fintype.card G) :=
  (SharedMeasurement.hasQuantumFootprint_toProtocol _).mpr (schmidtRank_le_card_left _)

/-- **Uniform outcome statistics** [Yu, after `eqn7`]: every branch satisfies
`K_{lm}† K_{lm} = |G|⁻² I`, so each outcome pair `(l, m)` occurs with probability `|G|⁻²`
for every input state. -/
theorem conjTranspose_branch_mul_branch_projectiveGroupMeasurement (l : G) (m : M) :
    ((projectiveGroupMeasurement V P g φ).branch l m)ᴴ *
        (projectiveGroupMeasurement V P g φ).branch l m =
      ((Fintype.card G : ℂ) ^ 2)⁻¹ • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) := by
  set K := (projectiveGroupMeasurement V P g φ).branch l m
  set C := yuCorrectionA P g φ l m ⊗ₖ V l⁻¹
  set U := controlledGate P fun i => V (g i)
  have hC : Cᴴ * C = 1 := SharedMeasurement.isIsometry_of_mem_unitaryGroup
    (kronecker_mem_unitaryGroup (yuCorrectionA_mem_unitaryGroup P g φ l m)
      (V.mem_unitaryGroup l⁻¹))
  have hU : Uᴴ * U = 1 := SharedMeasurement.isIsometry_of_mem_unitaryGroup
    (controlledGate_projectiveRep_mem_unitaryGroup V P g)
  have hK : C * K = (Fintype.card G : ℂ)⁻¹ • U :=
    correctedBranch_projectiveGroupMeasurement V P g φ l m
  have h1 : Kᴴ * K = (C * K)ᴴ * (C * K) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, hC, Matrix.one_mul]
  rw [h1, hK, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul, star_inv₀,
    star_natCast, ← sq, inv_pow]

/-- **Controlled projective-group unitaries have exact LOSCC protocols** [Yu, Sec. II]:
for a finite group `G`, a unitary projective representation `V` of `G` on Bob's space, a
projective resolution `(Pᵢ)` on Alice's space and any labels `gᵢ ∈ G`, the unitary
`∑ᵢ Pᵢ ⊗ V (gᵢ)` has an exact LOSCC protocol whose resource is maximally entangled of
Schmidt rank `|G|`. -/
theorem hasExactLOSCC_controlledProjectiveRep :
    HasExactLOSCC (controlledGate P fun i => V (g i)) (Fintype.card G) :=
  ⟨G, G, G, Fin (Fintype.card G), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    projectiveGroupProtocol V P g (FlatReadout.fourier (Fintype.equivFin G)),
    operationalChannel_projectiveGroupProtocol V P g _,
    hasQuantumFootprint_projectiveGroupProtocol V P g _⟩

end Protocol

end NLQC.Core
