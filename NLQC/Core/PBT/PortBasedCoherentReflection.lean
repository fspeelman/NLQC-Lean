module

public import NLQC.Core.PBT.PortBasedSwapSumEmbed
public import NLQC.Core.Localization.MeasureDistance
public import NLQC.Core.Protocols.FiniteTable
public import NLQC.Math.CoherentSwapTest
public import NLQC.Math.UnitaryExtension
public import NLQC.Core.Rigidity.FrozenDilation
public import NLQC.Core.Models.UnitaryScore

@[expose] public section

/-!
# The swap-sum reflection by coherent eigenvalue extraction
-/

namespace NLQC.Core.PortBased

open Matrix Equiv Finset NLQC.Math NLQC
open scoped ComplexOrder

variable {m N : ℕ}

/-! ### The two transposition representations -/

/-- Permutations of the ports acting on the encoded registers (`K_N` is its transposition
sum). -/
abbrev portRep (m N : ℕ) : Perm (Fin N) →* Matrix (EncodedRegs m N) (EncodedRegs m N) ℂ :=
  (encPerm m N).comp (portPermHom m N)

theorem conjTranspose_portRep (σ : Perm (Fin N)) :
    (portRep m N σ)ᴴ = portRep m N σ⁻¹ := by
  simp only [MonoidHom.comp_apply, map_inv]
  exact conjTranspose_tensorPerm _

theorem conjTranspose_encPerm (σ : Perm (Fin (m + N))) :
    (encPerm m N σ)ᴴ = encPerm m N σ⁻¹ :=
  conjTranspose_tensorPerm σ

/-! ### The coherent extraction of `(k_N, k_M)` -/

/-- The records: `L_N` port tests, then `L_M` tests on all registers. -/
abbrev ReflRecord (m N LN LM : ℕ) : Type :=
  (Fin LN → Bool × (Fin N × Fin N)) × (Fin LM → Bool × (Fin (m + N) × Fin (m + N)))

/-- The labels `(k̂_N, k̂_M)`. -/
abbrev ReflLabel (m N : ℕ) : Type := SwapLabel N × SwapLabel (m + N)

instance (m N LN LM : ℕ) : Fintype (ReflRecord m N LN LM) := inferInstance
instance (m N LN LM : ℕ) : DecidableEq (ReflRecord m N LN LM) := inferInstance
instance (m N : ℕ) : Fintype (ReflLabel m N) := inferInstance
instance (m N : ℕ) : DecidableEq (ReflLabel m N) := inferInstance

/-- The Kraus operator of a record: the port tests act first. -/
noncomputable def reflKraus (m N LN LM : ℕ) (q : ReflRecord m N LN LM) :
    Matrix (EncodedRegs m N) (EncodedRegs m N) ℂ :=
  krausProd (swapTestKraus (encPerm m N)) LM q.2 * krausProd (swapTestKraus (portRep m N)) LN q.1

/-- The estimates `(round k̂_N, round k̂_M)`. -/
noncomputable def reflEstimate (m N LN LM : ℕ) (q : ReflRecord m N LN LM) : ReflLabel m N :=
  (swapLabelEstimate N LN q.1, swapLabelEstimate (m + N) LM q.2)

/-- The joint spectral projections `P^N_a P^M_b` of `K_N` and `K_M`. -/
noncomputable def reflProj (m N : ℕ) (l : ReflLabel m N) :
    Matrix (EncodedRegs m N) (EncodedRegs m N) ℂ :=
  swapSumProj (portRep m N) l.1 * swapSumProj (encPerm m N) l.2

/-- **The coherent extraction isometry** `V` of [AN, Claim `claim:estimate`] for `K_N` and
`K_M`, with all records retained. -/
noncomputable def swapSumExtract (m N LN LM : ℕ) :
    Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) (EncodedRegs m N) ℂ :=
  coherentExtract (reflKraus m N LN LM) (reflEstimate m N LN LM)

theorem isSelfAdjoint_swapSumPorts : IsSelfAdjoint (swapSumPorts m N) :=
  swapSumPorts_isHermitian

theorem isSelfAdjoint_swapSumAll : IsSelfAdjoint (swapSumAll m N) :=
  swapSumAll_isHermitian

theorem commute_portRep_swapSumAll (σ : Perm (Fin N)) :
    Commute (portRep m N σ) (swapSumAll m N) :=
  (commute_transpositionSum (encPerm m N) _).symm

theorem commute_swapSumProj_ports_all (a : SwapLabel N) (b : SwapLabel (m + N)) :
    Commute (swapSumProj (portRep m N) a) (swapSumProj (encPerm m N) b) :=
  commute_eigenProj isSelfAdjoint_swapSumAll
    (commute_eigenProj isSelfAdjoint_swapSumPorts commute_swapSumPorts_swapSumAll.symm _).symm _

theorem commute_portKraus_swapSumProj_all (LN : ℕ) (v : Fin LN → Bool × (Fin N × Fin N))
    (b : SwapLabel (m + N)) :
    Commute (krausProd (swapTestKraus (portRep m N)) LN v) (swapSumProj (encPerm m N) b) :=
  commute_krausProd (fun q => commute_eigenProj isSelfAdjoint_swapSumAll
    (commute_swapTestKraus (fun _ _ => commute_portRep_swapSumAll _) q) _) LN v

/-- The joint spectral projections form a PVM. -/
theorem isPVM_reflProj (hN : 1 ≤ N) : IsPVM (reflProj m N) :=
  (isPVM_swapSumProj conjTranspose_portRep hN).prod_of_commute
    (isPVM_swapSumProj conjTranspose_encPerm (by omega)) commute_swapSumProj_ports_all

theorem sum_reflKraus (hN : 2 ≤ N) (LN LM : ℕ) :
    ∑ q, (reflKraus m N LN LM q)ᴴ * reflKraus m N LN LM q = 1 := by
  have hNs := sum_conjTranspose_krausProd_mul
    (sum_swapTestKraus (conjTranspose_portRep (m := m)) hN) LN
  have hMs := sum_conjTranspose_krausProd_mul
    (sum_swapTestKraus (conjTranspose_encPerm (m := m) (N := N)) (by omega)) LM
  rw [Fintype.sum_prod_type]
  simp only [reflKraus, conjTranspose_mul]
  calc ∑ v, ∑ w, (krausProd (swapTestKraus (portRep m N)) LN v)ᴴ *
        (krausProd (swapTestKraus (encPerm m N)) LM w)ᴴ *
        (krausProd (swapTestKraus (encPerm m N)) LM w *
          krausProd (swapTestKraus (portRep m N)) LN v)
      = ∑ v, (krausProd (swapTestKraus (portRep m N)) LN v)ᴴ *
          (∑ w, (krausProd (swapTestKraus (encPerm m N)) LM w)ᴴ *
            krausProd (swapTestKraus (encPerm m N)) LM w) *
          krausProd (swapTestKraus (portRep m N)) LN v := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = 1 := by simp only [hMs, Matrix.mul_one, hNs]

/-- `V` is an isometry. -/
theorem conjTranspose_swapSumExtract_mul_self (hN : 2 ≤ N) (LN LM : ℕ) :
    (swapSumExtract m N LN LM)ᴴ * swapSumExtract m N LN LM = 1 :=
  conjTranspose_coherentExtract_mul_self (sum_reflKraus hN LN LM)

/-- **Distance of the joint coherent extraction from the ideal joint-label isometry with the
same records** ([AN, Claim `claim:estimate`] for `K_N` and `K_M`):
`‖(V - V₀) x‖² ≤ 4(p_N + p_M) ‖x‖²` with `p_r = 2 exp(-L_r/(8B_r²))`. -/
theorem extractErr_reflKraus_le (hN : 2 ≤ N) (LN LM : ℕ) (x : EncodedRegs m N → ℂ) :
    extractErr (reflKraus m N LN LM) (reflEstimate m N LN LM) (reflProj m N) x ≤
      4 * (swapFailBound N LN + swapFailBound (m + N) LM) * vecNormSq x := by
  have h := extractErr_comp_le
    (sum_conjTranspose_krausProd_mul (sum_swapTestKraus conjTranspose_portRep hN) LN)
    (sum_conjTranspose_krausProd_mul
      (sum_swapTestKraus (conjTranspose_encPerm (m := m) (N := N)) (by omega)) LM)
    (isPVM_swapSumProj conjTranspose_encPerm (by omega)) (commute_portKraus_swapSumProj_all LN)
    commute_swapSumProj_ports_all
    (extractErr_swapTest_le conjTranspose_portRep hN LN)
    (extractErr_swapTest_le (conjTranspose_encPerm (m := m) (N := N)) (by omega) LM) x
  have e : 2 * (2 * swapFailBound N LN + 2 * swapFailBound (m + N) LM) =
      4 * (swapFailBound N LN + swapFailBound (m + N) LM) := by ring
  rw [e] at h
  exact h

/-! ### The phase on exact labels is `phase(X)` -/

/-- **The phase rule of [AN, Figure 3]** on the labels: `+1` if `N - (m choose 2) + a - b > 0`,
`-1` otherwise. -/
noncomputable def reflPhase (m N : ℕ) (l : ReflLabel m N) : ℂ :=
  ((posPhase ((N : ℝ) - (m.choose 2 : ℕ) + ((l.1 : ℤ) : ℝ) - ((l.2 : ℤ) : ℝ)) : ℝ) : ℂ)

theorem star_reflPhase_mul_self (l : ReflLabel m N) :
    star (reflPhase m N l) * reflPhase m N l = 1 := by
  unfold reflPhase posPhase
  split_ifs <;> simp

theorem swapSumOperator_mul_reflProj (l : ReflLabel m N) :
    swapSumOperator m N * reflProj m N l =
      ((N : ℝ) - (m.choose 2 : ℕ) + ((l.1 : ℤ) : ℝ) - ((l.2 : ℤ) : ℝ)) • reflProj m N l := by
  have hN : swapSumPorts m N * swapSumProj (portRep m N) l.1 =
      ((l.1 : ℤ) : ℝ) • swapSumProj (portRep m N) l.1 :=
    mul_eigenProj isSelfAdjoint_swapSumPorts _
  have hM : swapSumAll m N * swapSumProj (encPerm m N) l.2 =
      ((l.2 : ℤ) : ℝ) • swapSumProj (encPerm m N) l.2 :=
    mul_eigenProj isSelfAdjoint_swapSumAll _
  have hc : Commute (swapSumAll m N) (swapSumProj (portRep m N) l.1) :=
    commute_eigenProj isSelfAdjoint_swapSumPorts commute_swapSumPorts_swapSumAll.symm _
  have e1 : swapSumPorts m N * reflProj m N l = ((l.1 : ℤ) : ℝ) • reflProj m N l := by
    rw [reflProj, ← Matrix.mul_assoc, hN, Matrix.smul_mul]
  have e2 : swapSumAll m N * reflProj m N l = ((l.2 : ℤ) : ℝ) • reflProj m N l := by
    rw [reflProj, ← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc, hM, Matrix.mul_smul]
  rw [swapSumOperator, Matrix.sub_mul, Matrix.add_mul, e1, e2, Matrix.smul_mul, Matrix.one_mul]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  push_cast
  simp only [sub_smul, add_smul]

/-- On a joint eigenspace, `phase(X)` acts by the phase of the label. -/
theorem cfc_posPhase_swapSumOperator_mul_reflProj (l : ReflLabel m N) :
    cfc posPhase (swapSumOperator m N) * reflProj m N l = reflPhase m N l • reflProj m N l := by
  set c : ℝ := (N : ℝ) - (m.choose 2 : ℕ) + ((l.1 : ℤ) : ℝ) - ((l.2 : ℤ) : ℝ)
  have hB : IsSelfAdjoint (algebraMap ℝ (Matrix (EncodedRegs m N) (EncodedRegs m N) ℂ) c) :=
    IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all c)
  have h : swapSumOperator m N * reflProj m N l =
      reflProj m N l * algebraMap ℝ (Matrix (EncodedRegs m N) (EncodedRegs m N) ℂ) c := by
    rw [swapSumOperator_mul_reflProj, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.mul_one]
  rw [cfc_mul_of_mul_eq_mul swapSumOperator_isHermitian hB h, cfc_algebraMap,
    Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, reflPhase,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- **Exact labels give the reflection**: `∑_{a,b} g(a,b) P^N_a P^M_b = phase(X)`. -/
theorem pvmSum_reflProj_reflPhase (hN : 1 ≤ N) :
    pvmSum (reflProj m N) (reflPhase m N) = cfc posPhase (swapSumOperator m N) := by
  rw [← Matrix.mul_one (cfc posPhase (swapSumOperator m N)), ← (isPVM_reflProj hN).sum_eq,
    Matrix.mul_sum, pvmSum]
  exact Finset.sum_congr rfl fun l _ => (cfc_posPhase_swapSumOperator_mul_reflProj l).symm

/-! ### Extract, phase, uncompute -/

/-- The ancilla start: `x ↦ x ⊗ |e₀⟩` for a basis state `e₀` of records and label. -/
noncomputable def reflAncilla (m N LN LM : ℕ) (e₀ : ReflRecord m N LN LM × ReflLabel m N) :
    Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) (EncodedRegs m N) ℂ :=
  insertVector (EncodedRegs m N) (Pi.single e₀ 1)

theorem isUnitVector_single {ε : Type*} [Fintype ε] [DecidableEq ε] (e₀ : ε) :
    IsUnitVector (Pi.single e₀ (1 : ℂ)) := by
  simp [IsUnitVector, Pi.single_apply]

/-- **A unitary extension of the extraction exists** (any isometry extends). -/
theorem exists_unitary_swapSumExtract (hN : 2 ≤ N) (LN LM : ℕ)
    (e₀ : ReflRecord m N LN LM × ReflLabel m N) :
    ∃ U : Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))
        (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) ℂ,
      Uᴴ * U = 1 ∧ U * reflAncilla m N LN LM e₀ = swapSumExtract m N LN LM := by
  obtain ⟨U, hU, hUV⟩ := exists_unitary_extension (swapSumExtract m N LN LM)
    (conjTranspose_swapSumExtract_mul_self hN LN LM)
    ⟨fun i => (i, e₀), fun i j h => (Prod.mk.inj h).1⟩
  refine ⟨U, hU, ?_⟩
  ext a k
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k, Finset.sum_eq_single e₀]
  · simp only [reflAncilla, insertVector_apply, ite_true, Pi.single_eq_same, mul_one]
    exact hUV a k
  · intro e _ he; simp [reflAncilla, he]
  · simp
  · intro i _ hi; simp [reflAncilla, hi]
  · simp

/-- **The implemented reflection** `T = U† G U J₀`: extract `(k̂_N, k̂_M)` with records, apply the
phase of the label, uncompute. -/
noncomputable def reflCircuit (m N LN LM : ℕ)
    (U : Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))
      (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) ℂ)
    (e₀ : ReflRecord m N LN LM × ReflLabel m N) :
    Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) (EncodedRegs m N) ℂ :=
  Uᴴ * labelPhase (reflPhase m N) * U * reflAncilla m N LN LM e₀

/-- **Vector form of the reflection error**: for every unitary `U` with `U J₀ = V`,
`‖(T - J₀ phase(X)) x‖² ≤ 16(p_N + p_M) ‖x‖²`. -/
theorem vecNormSq_reflCircuit_sub_le (hN : 2 ≤ N) (LN LM : ℕ)
    (e₀ : ReflRecord m N LN LM × ReflLabel m N)
    {U : Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))
      (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) ℂ}
    (hU : Uᴴ * U = 1) (hUJ : U * reflAncilla m N LN LM e₀ = swapSumExtract m N LN LM)
    (x : EncodedRegs m N → ℂ) :
    vecNormSq ((reflCircuit m N LN LM U e₀ -
        reflAncilla m N LN LM e₀ * cfc posPhase (swapSumOperator m N)) *ᵥ x) ≤
      16 * (swapFailBound N LN + swapFailBound (m + N) LM) * vecNormSq x := by
  have h := vecNormSq_extractPhase_sub_le (isPVM_reflProj (m := m) (by omega))
    star_reflPhase_mul_self hU hUJ (extractErr_reflKraus_le hN LN LM) x
  rw [pvmSum_reflProj_reflPhase (by omega)] at h
  unfold reflCircuit
  linarith

theorem isIsometry_reflAncilla (LN LM : ℕ) (e₀ : ReflRecord m N LN LM × ReflLabel m N) :
    IsIsometry (reflAncilla m N LN LM e₀) :=
  isIsometry_insertVector _ (isUnitVector_single e₀)

theorem isIsometry_reflCircuit (LN LM : ℕ) (e₀ : ReflRecord m N LN LM × ReflLabel m N)
    {U : Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))
      (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) ℂ}
    (hU : Uᴴ * U = 1) : IsIsometry (reflCircuit m N LN LM U e₀) := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hG := conjTranspose_labelPhase_mul_self (n := EncodedRegs m N)
    (R := ReflRecord m N LN LM) (star_reflPhase_mul_self (m := m) (N := N))
  have hJ := (isIsometry_reflAncilla (m := m) (N := N) LN LM e₀).conjTranspose_mul_self
  unfold IsIsometry reflCircuit
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul, ← Matrix.mul_assoc (labelPhase _)ᴴ, hG,
    Matrix.one_mul, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul, hJ]

/-- `phase(X)` is unitary (`posPhase² = 1`). -/
theorem isIsometry_cfc_posPhase_swapSumOperator :
    IsIsometry (cfc posPhase (swapSumOperator m N)) := by
  unfold IsIsometry
  rw [← star_eq_conjTranspose, ← cfc_star, ← cfc_mul _ _ _
    ((swapSumOperator m N).finite_real_spectrum.continuousOn _)
    ((swapSumOperator m N).finite_real_spectrum.continuousOn _),
    ← cfc_one ℝ (swapSumOperator m N) swapSumOperator_isHermitian]
  congr 1
  funext x
  unfold posPhase
  split_ifs <;> simp

/-- **Operator-norm form**: `‖T - J₀ phase(X)‖ ≤ 4 √(p_N + p_M)`. -/
theorem opNorm_reflCircuit_sub_le (hN : 2 ≤ N) (LN LM : ℕ)
    (e₀ : ReflRecord m N LN LM × ReflLabel m N)
    {U : Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))
      (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) ℂ}
    (hU : Uᴴ * U = 1) (hUJ : U * reflAncilla m N LN LM e₀ = swapSumExtract m N LN LM) :
    opNorm (reflCircuit m N LN LM U e₀ -
        reflAncilla m N LN LM e₀ * cfc posPhase (swapSumOperator m N)) ≤
      4 * √(swapFailBound N LN + swapFailBound (m + N) LM) := by
  have hp := add_nonneg (swapFailBound_nonneg N LN) (swapFailBound_nonneg (m + N) LM)
  refine opNorm_le_of_conjTranspose_mul_self_le _ (by positivity)
    (posSemidef_smul_one_sub_of_vecNormSq_le fun x => ?_)
  rw [mul_pow, Real.sq_sqrt hp]
  have := vecNormSq_reflCircuit_sub_le hN LN LM e₀ hU hUJ x
  linarith

/-- **The reference-safe channel error of the implemented reflection** ([AN, Lemma 4] without
the circuit model): with the ancilla traced out, the channel of `T = U† G U J₀` is within
`diamondError ≤ 4 √(p_N + p_M)` of `Ad_{phase(X)}`, for every unitary `U` extending `V`. -/
theorem diamondError_reflCircuit_le (hN : 2 ≤ N) (LN LM : ℕ)
    (e₀ : ReflRecord m N LN LM × ReflLabel m N)
    {U : Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))
      (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) ℂ}
    (hU : Uᴴ * U = 1) (hUJ : U * reflAncilla m N LN LM e₀ = swapSumExtract m N LN LM) :
    diamondError (channelOf (reflCircuit m N LN LM U e₀))
        (adConj (cfc posPhase (swapSumOperator m N))) ≤
      4 * √(swapFailBound N LN + swapFailBound (m + N) LM) := by
  rw [← channelOf_insertVector_mul (isUnitVector_single e₀)]
  have hJR : IsIsometry (reflAncilla m N LN LM e₀ * cfc posPhase (swapSumOperator m N)) := by
    unfold IsIsometry
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (reflAncilla m N LN LM e₀),
      (isIsometry_reflAncilla LN LM e₀).conjTranspose_mul_self, Matrix.one_mul,
      isIsometry_cfc_posPhase_swapSumOperator.conjTranspose_mul_self]
  exact (diamondError_channelOf_le (isIsometry_reflCircuit LN LM e₀ hU) hJR).trans
    (opNorm_reflCircuit_sub_le hN LN LM e₀ hU hUJ)

/-- **Against the reflection of `PortBasedReflection`**: on Section 2's reduced model embedded by
`W J` (`swapEncode * flagInclusion`, `d ∣ N`, `D = d + N/d`), the implemented circuit is within
`diamondError ≤ 4 √(p_N + p_M)` of `Ad_{W J R_f^{red}}`, where `R_f^{red}` is the support
reflection used by `reflectionInstrument` ([AN, Lemma 3]). -/
theorem diamondError_reflCircuit_encoded_le {d : ℕ} (hd : 0 < d) (hN : 2 ≤ N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) (LN LM : ℕ)
    (e₀ : ReflRecord m N LN LM × ReflLabel m N)
    {U : Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))
      (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) ℂ}
    (hU : Uᴴ * U = 1) (hUJ : U * reflAncilla m N LN LM e₀ = swapSumExtract m N LN LM) :
    diamondError (channelOf (reflCircuit m N LN LM U e₀ * (swapEncode m N * flagInclusion hdD N)))
        (adConj (swapEncode m N * flagInclusion hdD N *
          suppReflection (flaggedGram (bellFrame (Fin d) N) (reflectionWeight (Fin d) N)))) ≤
      4 * √(swapFailBound N LN + swapFailBound (m + N) LM) := by
  set WJ := swapEncode m N * flagInclusion hdD N
  set Rred := suppReflection (flaggedGram (bellFrame (Fin d) N) (reflectionWeight (Fin d) N))
  have hWJ : WJᴴ * WJ = 1 :=
    conjTranspose_swapEncode_flagInclusion_mul_self hd (by omega) hdN hD hdD
  have hX : cfc posPhase (swapSumOperator m N) * WJ = WJ * Rred :=
    cfc_swapSumOperator_mul_swapEncode_flagInclusion hd (by omega) hdN hD hdD fun _ => rfl
  rw [← channelOf_insertVector_mul (isUnitVector_single e₀)]
  have hF : IsIsometry (reflCircuit m N LN LM U e₀ * WJ) := by
    unfold IsIsometry
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (reflCircuit m N LN LM U e₀),
      (isIsometry_reflCircuit LN LM e₀ hU).conjTranspose_mul_self, Matrix.one_mul, hWJ]
  have hG : IsIsometry (insertVector (EncodedRegs m N) (Pi.single e₀ (1 : ℂ)) * (WJ * Rred)) := by
    unfold IsIsometry
    rw [← hX, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (insertVector _ _),
      (isIsometry_insertVector _ (isUnitVector_single e₀)).conjTranspose_mul_self,
      Matrix.one_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (cfc _ _),
      isIsometry_cfc_posPhase_swapSumOperator.conjTranspose_mul_self, Matrix.one_mul, hWJ]
  refine (diamondError_channelOf_le hF hG).trans ?_
  have hp := add_nonneg (swapFailBound_nonneg N LN) (swapFailBound_nonneg (m + N) LM)
  refine opNorm_le_of_conjTranspose_mul_self_le _ (by positivity)
    (posSemidef_smul_one_sub_of_vecNormSq_le fun y => ?_)
  rw [mul_pow, Real.sq_sqrt hp]
  have e : reflCircuit m N LN LM U e₀ * WJ -
      insertVector (EncodedRegs m N) (Pi.single e₀ (1 : ℂ)) * (WJ * Rred) =
      (reflCircuit m N LN LM U e₀ -
        reflAncilla m N LN LM e₀ * cfc posPhase (swapSumOperator m N)) * WJ := by
    rw [Matrix.sub_mul, Matrix.mul_assoc (reflAncilla m N LN LM e₀), hX]
    rfl
  rw [e, ← mulVec_mulVec]
  have := vecNormSq_reflCircuit_sub_le hN LN LM e₀ hU hUJ (WJ *ᵥ y)
  rw [vecNormSq_mulVec_of_isometry hWJ] at this
  linarith

/-- **Sample count** ([AN, Claim `claim:estimate`, Lemma 4]): `L_r ≥ 8B_r² log(64/ε²)` random
SWAP tests for `r = N` and `r = M = m + N` give an implemented reflection with
`diamondError ≤ ε` (full diamond norm `≤ 2ε`). -/
theorem diamondError_reflCircuit_le_of_le (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) {LN LM : ℕ}
    (hLN : 8 * ((N : ℝ) * (N - 1) / 2) ^ 2 * Real.log (64 / ε ^ 2) ≤ LN)
    (hLM : 8 * (((m + N : ℕ) : ℝ) * ((m + N : ℕ) - 1) / 2) ^ 2 * Real.log (64 / ε ^ 2) ≤ LM)
    (e₀ : ReflRecord m N LN LM × ReflLabel m N)
    {U : Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))
      (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) ℂ}
    (hU : Uᴴ * U = 1) (hUJ : U * reflAncilla m N LN LM e₀ = swapSumExtract m N LN LM) :
    diamondError (channelOf (reflCircuit m N LN LM U e₀))
        (adConj (cfc posPhase (swapSumOperator m N))) ≤ ε := by
  have hδ : (0 : ℝ) < ε ^ 2 / 32 := by positivity
  have e : 2 / (ε ^ 2 / 32) = 64 / ε ^ 2 := by field_simp; norm_num
  have h1 := swapFailBound_le hN hδ (by rwa [e])
  have h2 := swapFailBound_le (r := m + N) (by omega) hδ (by rwa [e])
  refine (diamondError_reflCircuit_le hN LN LM e₀ hU hUJ).trans ?_
  have hs : √(swapFailBound N LN + swapFailBound (m + N) LM) ≤ √(ε ^ 2 / 16) :=
    Real.sqrt_le_sqrt (by linarith)
  have hε4 : √(ε ^ 2 / 16) = ε / 4 := by
    rw [show ε ^ 2 / 16 = (ε / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  linarith

end NLQC.Core.PortBased
