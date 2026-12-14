module

public import NLQC.Core.Protocols.ProjectiveGroupProtocol
public import NLQC.Core.Localization.MeasureDistance
public import NLQC.Core.Channels.ChannelAlgebra
public import NLQC.Core.Protocols.FiniteTable
public import NLQC.Core.Protocols.FiniteGroupDiagonal
public import NLQC.Core.Protocols.Conventions
public import NLQC.Math.RightQuasigroup

@[expose] public section

/-!
# The approximate right-quasigroup protocol
-/

namespace NLQC.Core

open Matrix Complex NLQC NLQC.Math
open scoped Kronecker

section Dilation

variable {ι κ ε : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype ε] [DecidableEq ε]

/-- `‖Ad_U - Ad_V‖⋄ ≤ 2 ‖U - V‖_op` for rectangular isometries. -/
theorem diamondNorm_adConj_sub_le' {U V : Matrix κ ι ℂ} (hU : IsIsometry U)
    (hV : IsIsometry V) : diamondNorm (adConj U - adConj V) ≤ 2 * opNorm (U - V) := by
  apply diamondNorm_le
  intro a X hX
  rw [amplify_sub', ClassicalCommunication.amplify_adConj, ClassicalCommunication.amplify_adConj]
  set A := U ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)
  set B := V ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)
  have hD : A - B = (U - V) ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [A, B, sub_mul]
  have hsplit : A * X * Aᴴ - B * X * Bᴴ = (A - B) * X * Aᴴ + B * X * (A - B)ᴴ := by
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hsplit, hD]
  have hDn : opNorm ((U - V) ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) ≤ opNorm (U - V) :=
    opNorm_kronecker_one_le _
  have hA : opNorm Aᴴ ≤ 1 := by
    rw [opNorm_conjTranspose]
    exact (opNorm_kronecker_one_le U).trans hU.opNorm_le_one
  have hB : opNorm B ≤ 1 := (opNorm_kronecker_one_le V).trans hV.opNorm_le_one
  have h0 := opNorm_nonneg (U - V)
  have hX0 := traceNorm_nonneg X
  calc traceNorm (((U - V) ⊗ₖ 1) * X * Aᴴ + B * X * ((U - V) ⊗ₖ 1)ᴴ)
      ≤ traceNorm (((U - V) ⊗ₖ 1) * X * Aᴴ) + traceNorm (B * X * ((U - V) ⊗ₖ 1)ᴴ) :=
        traceNorm_add_le _ _
    _ ≤ opNorm ((U - V) ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) * traceNorm X * opNorm Aᴴ +
          opNorm B * traceNorm X * opNorm ((U - V) ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ))ᴴ :=
        add_le_add (traceNorm_mul_mul_le _ _ _) (traceNorm_mul_mul_le _ _ _)
    _ ≤ opNorm (U - V) * 1 * 1 + 1 * 1 * opNorm (U - V) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul (mul_le_mul hDn hX hX0 h0) hA (opNorm_nonneg _)
            (mul_nonneg h0 zero_le_one)
        · refine mul_le_mul (mul_le_mul hB hX hX0 zero_le_one) ?_ (opNorm_nonneg _)
            (by norm_num)
          rw [opNorm_conjTranspose]
          exact hDn
    _ = 2 * opNorm (U - V) := by ring

omit [DecidableEq ι] in
/-- `channelOf F` is `Ad_F` followed by the partial trace `channelOf 1`. -/
theorem channelOf_eq_comp_adConj (F : Matrix (κ × ε) ι ℂ) :
    channelOf F = (channelOf (1 : Matrix (κ × ε) (κ × ε) ℂ)).comp (adConj F) := by
  apply LinearMap.ext
  intro X
  simp [channelOf_apply, adConj_apply]

/-- Stack a family of operators `W e : ι → κ` into one map `ι → κ ⊗ ε`,
`∑ₑ W e ⊗ |e⟩`. -/
def stackRows (W : ε → Matrix κ ι ℂ) : Matrix (κ × ε) ι ℂ := of fun p x => W p.2 p.1 x

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ε] [DecidableEq ε] in
theorem sliceAt_stackRows (W : ε → Matrix κ ι ℂ) (e : ε) : sliceAt (stackRows W) e = W e := by
  ext
  rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] [DecidableEq ε] in
theorem stackRows_conjTranspose_mul_self (W : ε → Matrix κ ι ℂ) :
    (stackRows W)ᴴ * stackRows W = ∑ e, (W e)ᴴ * W e := by
  ext x y
  simp only [stackRows, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]
  exact Finset.sum_comm

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq ε] in
theorem channelOf_stackRows (W : ε → Matrix κ ι ℂ) :
    channelOf (stackRows W) = ∑ e, adConj (W e) := by
  rw [ClassicalCommunication.channelOf_eq_sum_adConj]
  simp only [sliceAt_stackRows]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ε] [DecidableEq ε] in
theorem stackRows_sub (W W' : ε → Matrix κ ι ℂ) :
    stackRows W - stackRows W' = stackRows fun e => W e - W' e := by
  ext
  rfl

end Dilation

section BlockAlgebra

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
variable [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
theorem controlledGate_conjTranspose_mul_controlledGate (P : ProjectiveResolution ι α)
    (A B : ι → Matrix β β ℂ) :
    (controlledGate P A)ᴴ * controlledGate P B = controlledGate P fun i => (A i)ᴴ * B i := by
  rw [controlledGate, controlledGate, controlledGate, conjTranspose_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single i]
  · rw [conjTranspose_kronecker, (P.isHermitian_proj i).eq, ← mul_kronecker_mul,
      P.proj_mul_proj]
    simp
  · intro j _ hj
    rw [conjTranspose_kronecker, (P.isHermitian_proj i).eq, ← mul_kronecker_mul,
      P.proj_mul_proj]
    simp [Ne.symm hj]
  · simp

omit [Fintype β] [DecidableEq β] in
theorem controlledGate_sub (P : ProjectiveResolution ι α) (A B : ι → Matrix β β ℂ) :
    controlledGate P A - controlledGate P B = controlledGate P fun i => A i - B i := by
  rw [controlledGate, controlledGate, controlledGate, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kronecker_sub']

omit [Fintype β] [DecidableEq β] in
theorem sum_controlledGate {L : Type} [Fintype L] (P : ProjectiveResolution ι α)
    (A : L → ι → Matrix β β ℂ) :
    ∑ l, controlledGate P (A l) = controlledGate P fun i => ∑ l, A l i := by
  simp only [controlledGate, kronecker_sum]
  exact Finset.sum_comm

omit [Fintype β] [DecidableEq β] in
theorem smul_controlledGate (P : ProjectiveResolution ι α) (c : ℂ) (A : ι → Matrix β β ℂ) :
    c • controlledGate P A = controlledGate P fun i => c • A i := by
  simp only [controlledGate, Finset.smul_sum, kronecker_smul]

end BlockAlgebra

theorem FlatReadout.card_eq {G M : Type} [Fintype G] [DecidableEq G] [Fintype M] [Nonempty G]
    (φ : FlatReadout G M) : (Fintype.card M : ℂ) = Fintype.card G := by
  obtain ⟨j⟩ := ‹Nonempty G›
  have h := φ.orthogonal j j
  simp only [φ.star_phase_mul_phase, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at h
  exact h

section Quasigroup

open scoped Matrix.Norms.L2Operator

variable {Q ι ιA ιB M : Type} [Fintype Q] [DecidableEq Q]
variable [Fintype ι] [DecidableEq ι] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
variable [Fintype M]
variable (q : RightQuasigroup Q)

/-- **`(η, δ)`-approximate unitary representation** [Yu, `defi1`, `eqn11`]: for every `k`,
`‖V_{l(j,k)} V_k - V_j‖_op < η` for at least `N(1 - δ)` values of `j`, where `l(j, k)` is the
unique solution of `l * k = j`. (Unitarity of the `V_j` is a separate hypothesis.) -/
def IsApproxUnitaryRep (V : Q → Matrix ιB ιB ℂ) (η δ : ℝ) : Prop :=
  ∀ k, (Fintype.card Q : ℝ) * (1 - δ) ≤
    ((Finset.univ.filter fun j => opNorm (V (q.ldiv j k) * V k - V j) < η).card : ℝ)

/-- Alice's permutation `R̂_k = ∑ⱼ |l(j, k)⟩⟨j|` [Yu, `eqn13`]. -/
noncomputable def quasiShift (k : Q) : Matrix Q Q ℂ :=
  monomialMatrix (q.mulRight k).symm fun _ => 1

omit [Fintype Q] in
theorem quasiShift_apply (k l j : Q) :
    quasiShift q k l j = if l = q.ldiv j k then 1 else 0 := by
  unfold quasiShift
  rw [monomialMatrix_apply]
  rfl

theorem quasiShift_mem_unitaryGroup (k : Q) : quasiShift q k ∈ unitaryGroup Q ℂ :=
  monomialMatrix_mem_unitaryGroup _ fun _ => norm_one

variable (V : Q → Matrix ιB ιB ℂ) (hV : ∀ k, V k ∈ unitaryGroup ιB ℂ)
variable (P : ProjectiveResolution ι ιA) (g : ι → Q) (φ : FlatReadout Q M)

include hV in
omit [Fintype Q] [DecidableEq Q] in
theorem conjTranspose_mul_self_of_mem (k : Q) : (V k)ᴴ * V k = 1 := by
  have := hV k
  rwa [mem_unitaryGroup_iff', star_eq_conjTranspose] at this

include hV in
/-- **The shared measurement of [Yu, Fig. 2]**: maximally entangled resource on `Q × Q`;
Alice applies `∑ᵢ Pᵢ ⊗ R̂_{gᵢ}` and reads `l`, Bob applies the controlled `V` and reads `m` in
the flat basis `φ`. -/
noncomputable def quasigroupMeasurement [Nonempty Q] : SharedMeasurement ιA ιB Q Q Q M where
  resource := maxEntangled Q
  resource_unit := isUnitVector_maxEntangled'
  krausA l := (controlledGate P fun i => quasiShift q (g i)).submatrix (fun a => (a, l)) id
  krausB := controlledRowKraus V φ.matrix
  normalizedA := by
    rw [sum_conjTranspose_rowSlice']
    exact controlledGate_conjTranspose_mul_self P fun i => by
      have := quasiShift_mem_unitaryGroup q (g i)
      rwa [mem_unitaryGroup_iff', star_eq_conjTranspose] at this
  normalizedB := sum_controlledRowKraus _ (conjTranspose_mul_self_of_mem V hV) _
    φ.matrix_conjTranspose_mul_self

omit [Fintype Q] in
theorem quasiShift_slice (l r : Q) :
    ((controlledGate P fun i => quasiShift q (g i)).submatrix (fun a => (a, l)) id).submatrix id
        (fun a => (a, r)) = ∑ i, quasiShift q (g i) l r • P.proj i := by
  rw [submatrix_submatrix, controlledGate, submatrix_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_id, Function.id_comp, kronecker_submatrix_snd]

variable [Nonempty Q]

/-- The branch before correction [Yu, `eqn14`, measurement step]: the outcome `(l, m)` selects
`j = l * gᵢ` in sector `i`. -/
theorem branch_quasigroupMeasurement (l : Q) (m : M) :
    (quasigroupMeasurement q V hV P g φ).branch l m =
      ∑ i, ((invSqrtCard Q : ℂ) * φ.matrix m (q.mul l (g i))) •
        (P.proj i ⊗ₖ V (q.mul l (g i))) := by
  rw [SharedMeasurement.branch, kronecker_mul_insertResource]
  simp only [quasigroupMeasurement, quasiShift_slice, controlledRowKraus_slice, maxEntangled,
    ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [sum_kronecker, smul_kronecker, kronecker_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (q.mul l (g i))]
  · simp only [quasiShift_apply, q.mul_ldiv, ↓reduceIte]
    congr 1
    ring
  · intro r _ hr
    have : l ≠ q.ldiv r (g i) := fun h => hr (by rw [h, q.ldiv_mul])
    simp [quasiShift_apply, this]
  · simp

/-- Alice's correction `D̂_{lm} = ∑ᵢ φ̄(m, l * gᵢ) Pᵢ` [Yu, `eqn13`]. -/
noncomputable def quasiCorrectionA (l : Q) (m : M) : Matrix ιA ιA ℂ :=
  P.spectral fun i => star (φ.phase m (q.mul l (g i)))

omit [Nonempty Q] in
theorem quasiCorrectionA_mem_unitaryGroup (l : Q) (m : M) :
    quasiCorrectionA q P g φ l m ∈ unitaryGroup ιA ℂ :=
  P.spectral_mem_unitaryGroup fun i => by rw [norm_star, φ.norm_phase]

/-- The outcome unitary `𝒰_l = ∑ᵢ Pᵢ ⊗ V_l† V_{l * gᵢ}` [Yu, `eqn16`]. -/
noncomputable def outcomeUnitary (l : Q) : Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  controlledGate P fun i => star (V l) * V (q.mul l (g i))

include hV in
omit [Fintype Q] [DecidableEq Q] [Nonempty Q] in
theorem outcomeUnitary_mem_unitaryGroup (l : Q) :
    outcomeUnitary q V P g l ∈ unitaryGroup (ιA × ιB) ℂ :=
  controlledGate_mem_unitaryGroup P fun _ => mul_mem (Unitary.star_mem (hV l)) (hV _)

/-- **The corrected branch** [Yu, `eqn14`]: after `D̂_{lm}` and `V_l†` the outcome `(l, m)`
leaves `N⁻¹ 𝒰_l`. -/
theorem correctedBranch_quasigroupMeasurement (l : Q) (m : M) :
    (quasiCorrectionA q P g φ l m ⊗ₖ star (V l)) * (quasigroupMeasurement q V hV P g φ).branch l m =
      (Fintype.card Q : ℂ)⁻¹ • outcomeUnitary q V P g l := by
  rw [branch_quasigroupMeasurement, Matrix.mul_sum, outcomeUnitary, controlledGate,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, ← mul_kronecker_mul, quasiCorrectionA,
    ProjectiveResolution.spectral_mul_proj, smul_kronecker, smul_smul]
  congr 1
  have hN : ((invSqrtCard Q : ℂ)) ^ 2 * (Fintype.card Q : ℂ) = 1 := by
    exact_mod_cast invSqrtCard_sq_mul_card' Q
  have hs : ((invSqrtCard Q : ℂ)) ^ 2 = (Fintype.card Q : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left hN
  have hφ := φ.star_phase_mul_phase m (q.mul l (g i))
  simp only [FlatReadout.matrix, of_apply]
  linear_combination ((invSqrtCard Q : ℂ) ^ 2) * hφ + hs

/-- **The protocol of [Yu, Fig. 2]**: the shared measurement followed by `D̂_{lm}` and
`V_l†`. -/
noncomputable def quasigroupProtocol :
    NLQC.ClassicalCommunication.FiniteClassicalProtocol ιA ιB Q Q ιA ιB Unit Unit Q M Unit
      Unit ιA ιB Unit Unit :=
  (quasigroupMeasurement q V hV P g φ).toProtocol (quasiCorrectionA q P g φ)
    (fun l _ => star (V l)) (quasiCorrectionA_mem_unitaryGroup q P g φ)
    (fun l _ => Unitary.star_mem (hV l))

theorem hasQuantumFootprint_quasigroupProtocol :
    (quasigroupProtocol q V hV P g φ).HasQuantumFootprint (Fintype.card Q) :=
  (SharedMeasurement.hasQuantumFootprint_toProtocol _).mpr (schmidtRank_le_card_left _)

omit [DecidableEq Q] in
theorem normSq_invSqrtCard : (Complex.normSq (invSqrtCard Q : ℂ) : ℂ) = (Fintype.card Q : ℂ)⁻¹ := by
  rw [Complex.normSq_ofReal]
  have hN : ((invSqrtCard Q : ℂ)) ^ 2 * (Fintype.card Q : ℂ) = 1 := by
    exact_mod_cast invSqrtCard_sq_mul_card' Q
  rw [← eq_inv_of_mul_eq_one_left hN]
  push_cast
  ring

/-- **The implemented channel** [Yu, `eqn19`]: `N⁻¹ ∑_l Ad_{𝒰_l}`. -/
theorem operationalChannel_quasigroupProtocol :
    (quasigroupProtocol q V hV P g φ).operationalChannel =
      ∑ l, (Fintype.card Q : ℂ)⁻¹ • adConj (outcomeUnitary q V P g l) := by
  rw [quasigroupProtocol, SharedMeasurement.operationalChannel_toProtocol]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [correctedBranch_quasigroupMeasurement, SharedMeasurement.adConj_smul]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have hN : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [map_inv₀, Complex.normSq_natCast, φ.card_eq]
  push_cast
  field_simp

/-- The Stinespring isometry `V' = N^{-1/2} ∑_l 𝒰_l ⊗ |l⟩` of the implemented channel
[Yu, `eqn25`]. -/
noncomputable def outcomeDilation : Matrix ((ιA × ιB) × Q) (ιA × ιB) ℂ :=
  stackRows fun l => (invSqrtCard Q : ℂ) • outcomeUnitary q V P g l

/-- The Stinespring isometry `U' = N^{-1/2} ∑_l 𝒰 ⊗ |l⟩` of the target [Yu, `eqn25`]. -/
noncomputable def targetDilation : Matrix ((ιA × ιB) × Q) (ιA × ιB) ℂ :=
  stackRows fun _ : Q => (invSqrtCard Q : ℂ) • controlledGate P fun i => V (g i)

omit [DecidableEq Q] in
theorem isIsometry_stackRows_smul {W : Q → Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hW : ∀ l, (W l)ᴴ * W l = 1) :
    IsIsometry (stackRows fun l => (invSqrtCard Q : ℂ) • W l) := by
  unfold IsIsometry
  rw [stackRows_conjTranspose_mul_self]
  have h : ∀ l, ((invSqrtCard Q : ℂ) • W l)ᴴ * ((invSqrtCard Q : ℂ) • W l) =
      ((invSqrtCard Q : ℂ) ^ 2) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) := fun l => by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hW, smul_smul, Complex.star_def,
      Complex.conj_ofReal, sq]
  have hN : ((invSqrtCard Q : ℂ)) ^ 2 * (Fintype.card Q : ℂ) = 1 := by
    exact_mod_cast invSqrtCard_sq_mul_card' Q
  simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [mul_comm, hN, one_smul]

omit [DecidableEq Q] in
theorem channelOf_stackRows_smul (W : Q → Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    channelOf (stackRows fun l => (invSqrtCard Q : ℂ) • W l) =
      ∑ l, (Fintype.card Q : ℂ)⁻¹ • adConj (W l) := by
  rw [channelOf_stackRows]
  simp only [SharedMeasurement.adConj_smul, normSq_invSqrtCard]

theorem operationalChannel_eq_channelOf_outcomeDilation :
    (quasigroupProtocol q V hV P g φ).operationalChannel =
      channelOf (outcomeDilation q V P g) := by
  rw [operationalChannel_quasigroupProtocol, outcomeDilation, channelOf_stackRows_smul]

omit [DecidableEq Q] in
theorem adConj_eq_channelOf_targetDilation :
    adConj (controlledGate P fun i => V (g i)) = channelOf (targetDilation V P g) := by
  rw [targetDilation, channelOf_stackRows_smul, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hN : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_inv_cancel₀ hN, one_smul]

/-- The deviation `E_{kl} = V_l† V_{l * k} - V_k` [Yu, `eqn15`]. -/
noncomputable def deviation (k l : Q) : Matrix ιB ιB ℂ := star (V l) * V (q.mul l k) - V k

include hV in
omit [Fintype Q] [DecidableEq Q] [Nonempty Q] in
/-- `‖E_{kl}‖ = ‖V_{l(j,k)} V_k - V_j‖` at `j = l * k` [Yu, before `eqn17`]. -/
theorem opNorm_deviation (k l : Q) :
    opNorm (deviation q V k l) = opNorm (V (q.ldiv (q.mul l k) k) * V k - V (q.mul l k)) := by
  have hl := hV l
  have hl' : IsIsometry (V l) := SharedMeasurement.isIsometry_of_mem_unitaryGroup hl
  have hls : IsIsometry (star (V l)) :=
    SharedMeasurement.isIsometry_of_mem_unitaryGroup (Unitary.star_mem hl)
  have hVX : V l * deviation q V k l = -(V l * V k - V (q.mul l k)) := by
    rw [deviation, Matrix.mul_sub, ← Matrix.mul_assoc, mem_unitaryGroup_iff.mp hl,
      Matrix.one_mul]
    abel
  rw [q.mul_ldiv]
  apply le_antisymm
  · have h := opNorm_isometry_mul_le hls (V l * deviation q V k l)
    rw [← Matrix.mul_assoc, mem_unitaryGroup_iff'.mp hl, Matrix.one_mul, hVX] at h
    simpa only [opNorm_eq_l2_opNorm, norm_neg] using h
  · have h := opNorm_isometry_mul_le hl' (deviation q V k l)
    rw [hVX] at h
    simpa only [opNorm_eq_l2_opNorm, norm_neg] using h

include hV in
omit [DecidableEq Q] [Nonempty Q] in
/-- **The counting estimate** [Yu, `eqn28`]: `∑_l ‖E_{kl}‖² ≤ N(η² + 4δ)`. -/
theorem sum_opNorm_deviation_sq_le {η δ : ℝ} (hrep : IsApproxUnitaryRep q V η δ) (k : Q) :
    ∑ l, opNorm (deviation q V k l) ^ 2 ≤ Fintype.card Q * (η ^ 2 + 4 * δ) := by
  set f : Q → ℝ := fun j => opNorm (V (q.ldiv j k) * V k - V j)
  have hsum : ∑ l, opNorm (deviation q V k l) ^ 2 = ∑ j, f j ^ 2 := by
    rw [← Equiv.sum_comp (q.mulRight k) (fun j => f j ^ 2)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [opNorm_deviation q V hV, RightQuasigroup.mulRight_apply]
  have hf2 : ∀ j, f j ≤ 2 := fun j => by
    have h1 : IsIsometry (V (q.ldiv j k) * V k) :=
      SharedMeasurement.isIsometry_of_mem_unitaryGroup (mul_mem (hV _) (hV _))
    have h2 : IsIsometry (V j) := SharedMeasurement.isIsometry_of_mem_unitaryGroup (hV j)
    have h1' := h1.opNorm_le_one
    have h2' := h2.opNorm_le_one
    simp only [f, opNorm_eq_l2_opNorm] at h1' h2' ⊢
    calc ‖V (q.ldiv j k) * V k - V j‖ ≤ ‖V (q.ldiv j k) * V k‖ + ‖V j‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  set S := Finset.univ.filter fun j => f j < η
  have hS := hrep k
  have hcard : (S.card : ℝ) + ((Finset.univ.filter fun j => ¬ f j < η).card : ℝ) =
      Fintype.card Q := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hSle : (S.card : ℝ) ≤ Fintype.card Q := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_univ.le)
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun j => f j < η]
  have hgood : ∑ j ∈ S, f j ^ 2 ≤ S.card * η ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : f j < η := (Finset.mem_filter.mp hj).2
    exact pow_le_pow_left₀ (opNorm_nonneg _) hj'.le 2
  have hbad : ∑ j ∈ Finset.univ.filter (fun j => ¬ f j < η), f j ^ 2 ≤
      ((Finset.univ.filter fun j => ¬ f j < η).card : ℝ) * 4 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j _ => ?_
    have h0 : 0 ≤ f j := opNorm_nonneg _
    nlinarith [hf2 j]
  have hη : 0 ≤ η ^ 2 := sq_nonneg η
  nlinarith

include hV in
omit [DecidableEq Q] in
/-- The two dilations differ by at most `√(η² + 4δ)` in operator norm [Yu, `eqn26`–`eqn29`]. -/
theorem opNorm_outcomeDilation_sub_le {η δ : ℝ} (hrep : IsApproxUnitaryRep q V η δ) :
    opNorm (outcomeDilation q V P g - targetDilation V P g) ≤ √(η ^ 2 + 4 * δ) := by
  have hδ : 0 ≤ δ := by
    obtain ⟨k⟩ := ‹Nonempty Q›
    have h := hrep k
    have hle : ((Finset.univ.filter fun j => opNorm (V (q.ldiv j k) * V k - V j) < η).card : ℝ)
        ≤ Fintype.card Q := by
      exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_univ.le
    have hN : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
    nlinarith
  have hc : 0 ≤ η ^ 2 + 4 * δ := by positivity
  set D := outcomeDilation q V P g - targetDilation V P g
  have hD : D = stackRows fun l =>
      (invSqrtCard Q : ℂ) • controlledGate P fun i => deviation q V (g i) l := by
    show outcomeDilation q V P g - targetDilation V P g = _
    rw [outcomeDilation, targetDilation, stackRows_sub]
    congr 1
    funext l
    rw [← smul_sub, outcomeUnitary, controlledGate_sub]
    rfl
  have hgram : Dᴴ * D = controlledGate P fun i =>
      ∑ l, ((invSqrtCard Q : ℂ) ^ 2) • ((deviation q V (g i) l)ᴴ * deviation q V (g i) l) := by
    rw [hD, stackRows_conjTranspose_mul_self, ← sum_controlledGate]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      controlledGate_conjTranspose_mul_controlledGate, smul_smul, smul_controlledGate,
      Complex.star_def, Complex.conj_ofReal, sq]
  have hblock : ∀ i, opNorm (∑ l, ((invSqrtCard Q : ℂ) ^ 2) •
      ((deviation q V (g i) l)ᴴ * deviation q V (g i) l)) ≤ η ^ 2 + 4 * δ := by
    intro i
    have hsum := sum_opNorm_deviation_sq_le q V hV hrep (g i)
    have hN := invSqrtCard_sq_mul_card' Q
    rw [opNorm_eq_l2_opNorm]
    calc ‖∑ l, ((invSqrtCard Q : ℂ) ^ 2) • ((deviation q V (g i) l)ᴴ * deviation q V (g i) l)‖
        ≤ ∑ l, ‖((invSqrtCard Q : ℂ) ^ 2) •
            ((deviation q V (g i) l)ᴴ * deviation q V (g i) l)‖ := norm_sum_le _ _
      _ = ∑ l, invSqrtCard Q ^ 2 * opNorm (deviation q V (g i) l) ^ 2 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [norm_smul, ← opNorm_eq_l2_opNorm ((deviation q V (g i) l)ᴴ * _),
            opNorm_adjoint_mul_self, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ = invSqrtCard Q ^ 2 * ∑ l, opNorm (deviation q V (g i) l) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ invSqrtCard Q ^ 2 * (Fintype.card Q * (η ^ 2 + 4 * δ)) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = η ^ 2 + 4 * δ := by rw [← mul_assoc, hN, one_mul]
  have hDD : opNorm (Dᴴ * D) ≤ η ^ 2 + 4 * δ := by
    rw [hgram, controlledGate]
    exact ProjectiveResolution.opNorm_sum_kronecker_le P _ hc hblock
  rw [opNorm_adjoint_mul_self] at hDD
  calc opNorm D = √(opNorm D ^ 2) := (Real.sqrt_sq (opNorm_nonneg _)).symm
    _ ≤ √(η ^ 2 + 4 * δ) := Real.sqrt_le_sqrt hDD

/-- **[Yu, Theorem 1]** If `V` is an `(η, δ)`-approximate unitary representation of the right
quasigroup `Q`, the protocol of Fig. 2 implements `𝒰 = ∑ᵢ Pᵢ ⊗ V (gᵢ)` with normalized
diamond error at most `√(η² + 4δ)` (full diamond norm `≤ 2√(η² + 4δ)`). -/
theorem diamondError_quasigroupProtocol_le {η δ : ℝ} (hrep : IsApproxUnitaryRep q V η δ) :
    diamondError (quasigroupProtocol q V hV P g φ).operationalChannel
      (adConj (controlledGate P fun i => V (g i))) ≤ √(η ^ 2 + 4 * δ) := by
  rw [operationalChannel_eq_channelOf_outcomeDilation, adConj_eq_channelOf_targetDilation]
  have hO : IsIsometry (outcomeDilation q V P g) := by
    rw [outcomeDilation]
    exact isIsometry_stackRows_smul fun l => SharedMeasurement.isIsometry_of_mem_unitaryGroup
      (outcomeUnitary_mem_unitaryGroup q V hV P g l)
  have hT : IsIsometry (targetDilation V P g) := by
    rw [targetDilation]
    exact isIsometry_stackRows_smul fun _ => SharedMeasurement.isIsometry_of_mem_unitaryGroup
      (controlledGate_mem_unitaryGroup P fun i => hV (g i))
  exact (diamondError_channelOf_le hO hT).trans (opNorm_outcomeDilation_sub_le q V hV P g hrep)

/-- [Yu, `eqn32`] in the paper's normalization: `‖ℰ - ℰ_𝒰‖⋄ ≤ 2√(η² + 4δ)`. -/
theorem diamondNorm_quasigroupProtocol_sub_le {η δ : ℝ} (hrep : IsApproxUnitaryRep q V η δ) :
    diamondNorm ((quasigroupProtocol q V hV P g φ).operationalChannel -
      adConj (controlledGate P fun i => V (g i))) ≤ 2 * √(η ^ 2 + 4 * δ) := by
  rw [fullDiamondError_le_iff, mul_div_cancel_left₀ _ two_ne_zero]
  exact diamondError_quasigroupProtocol_le q V hV P g φ hrep

include hV in
/-- **Approximate LOSCC from an approximate right-quasigroup representation**
[Yu, Theorem 1]: normalized error `√(η² + 4δ)` with a maximally entangled resource of Schmidt
rank `|Q|`. -/
theorem hasApproxLOSCC_controlledQuasigroup {η δ : ℝ} (hrep : IsApproxUnitaryRep q V η δ) :
    HasApproxLOSCC (controlledGate P fun i => V (g i)) (Fintype.card Q) (√(η ^ 2 + 4 * δ)) :=
  ⟨Q, Q, Q, Fin (Fintype.card Q), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    quasigroupProtocol q V hV P g (FlatReadout.fourier (Fintype.equivFin Q)),
    diamondError_quasigroupProtocol_le q V hV P g _ hrep,
    hasQuantumFootprint_quasigroupProtocol q V hV P g _⟩

end Quasigroup

end NLQC.Core
