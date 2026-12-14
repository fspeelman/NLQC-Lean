module

public import NLQC.Core.PBT.PortBasedCoherentReflection

@[expose] public section

/-!
# Port-based teleportation with the coherently extracted reflection
-/

namespace NLQC.Core.PortBased

open Matrix Finset NLQC.Math NLQC ClassicalCommunication
open scoped ComplexOrder Kronecker

/-! ### Continuity of general port-based teleportation in the instrument -/

section GenDistance

variable {α : Type} [Fintype α] [DecidableEq α] {N : ℕ} {κ ω : Type} [Fintype κ] [Fintype ω]

/-- **Vector form**: if `∑_{i,k} ‖(K_{i,k} - K'_{i,k}) y‖² ≤ η ‖y‖²` on Alice's registers, the
Stinespring matrices of the two port-based protocols satisfy the same bound, for every
normalized resource `ψ`. -/
theorem vecNormSq_genStine_sub_le {ψ : (Fin N → α) × (Fin N → α) → ℂ} (hψ : IsUnitVector ψ)
    (I I' : FiniteKrausInstrument (Alice α N) ω (Fin N) κ) {η : ℝ}
    (h : ∀ y : Alice α N → ℂ,
      ∑ i, ∑ k, vecNormSq ((I.operator i k - I'.operator i k) *ᵥ y) ≤ η * vecNormSq y)
    (v : α → ℂ) : vecNormSq ((genStine ψ I - genStine ψ I') *ᵥ v) ≤ η * vecNormSq v := by
  set u : (Fin N → α) → Alice α N → ℂ := fun z q => v q.1 * ψ (q.2, z)
  set D : Fin N → κ → Matrix ω (Alice α N) ℂ := fun i k => I.operator i k - I'.operator i k
  have hentry : ∀ i (ko : κ × ω) (z : Fin N → α),
      ((genStine ψ I - genStine ψ I') *ᵥ v) (z i, (⟨i, rest i z⟩, ko)) =
        (D i ko.1 *ᵥ u z) ko.2 := by
    intro i ko z
    simp only [mulVec, dotProduct, genStine_apply_join, D, u,
      Matrix.sub_apply, Fintype.sum_prod_type, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
    congr 1 <;>
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
  have hu : ∑ z, vecNormSq (u z) = vecNormSq v := by
    have h1 := hψ
    unfold IsUnitVector at h1
    rw [Fintype.sum_prod_type] at h1
    simp only [vecNormSq_eq_sum_normSq, u, Fintype.sum_prod_type, Complex.normSq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm, h1, mul_one]
  rw [vecNormSq_eq_sum_normSq, sum_genLabel (M := ℝ)]
  simp only [hentry]
  calc ∑ i, ∑ ko : κ × ω, ∑ z, Complex.normSq ((D i ko.1 *ᵥ u z) ko.2)
      = ∑ i, ∑ z, ∑ ko : κ × ω, Complex.normSq ((D i ko.1 *ᵥ u z) ko.2) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ z, ∑ i, ∑ ko : κ × ω, Complex.normSq ((D i ko.1 *ᵥ u z) ko.2) := Finset.sum_comm
    _ = ∑ z, ∑ i, ∑ k, vecNormSq (D i k *ᵥ u z) := by
        simp only [Fintype.sum_prod_type, vecNormSq_eq_sum_normSq]
    _ ≤ ∑ z, η * vecNormSq (u z) := Finset.sum_le_sum fun z _ => h (u z)
    _ = η * vecNormSq v := by rw [← Finset.mul_sum, hu]

/-- **Close instruments give close port-based protocols**: `diamondError ≤ √η`. -/
theorem diamondError_genChannel_le {ψ : (Fin N → α) × (Fin N → α) → ℂ} (hψ : IsUnitVector ψ)
    (I I' : FiniteKrausInstrument (Alice α N) ω (Fin N) κ) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ y : Alice α N → ℂ,
      ∑ i, ∑ k, vecNormSq ((I.operator i k - I'.operator i k) *ᵥ y) ≤ η * vecNormSq y) :
    diamondError (genChannel ψ I) (genChannel ψ I') ≤ √η := by
  classical
  refine (diamondError_channelOf_le (isIsometry_genStine hψ I) (isIsometry_genStine hψ I')).trans
    (opNorm_le_of_conjTranspose_mul_self_le _ (Real.sqrt_nonneg _)
      (posSemidef_smul_one_sub_of_vecNormSq_le fun v => ?_))
  rw [Real.sq_sqrt hη]
  exact vecNormSq_genStine_sub_le hψ I I' h v

end GenDistance

/-! ### The readout after compression -/

theorem kronecker_one_mul_insertVector_comm {κ κ' ε : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] [Fintype ε] [DecidableEq ε] (A : Matrix κ' κ ℂ) (γ : ε → ℂ) :
    (A ⊗ₖ (1 : Matrix ε ε ℂ)) * insertVector κ γ = insertVector κ' γ * A := by
  ext ⟨x, e⟩ k
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, insertVector_apply]
  simp [mul_comm]

variable {m N d : ℕ} [NeZero N]

/-- **Alice's data embedding** `W J J_data` of her input and port halves into the full enlarged
registers. -/
noncomputable def encodedData (hdD : d ≤ m + 1) (N : ℕ) :
    Matrix (EncodedRegs m N) (Alice (Fin d) N) ℂ :=
  swapEncode m N * flagInclusion hdD N * flaggedEmbed (Alice (Fin d) N) (PortFlag (Fin d) N)

omit [NeZero N] in
theorem conjTranspose_encodedData_mul_self (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) :
    (encodedData (m := m) hdD N)ᴴ * encodedData hdD N = 1 := by
  rw [encodedData, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (swapEncode m N * _),
    conjTranspose_swapEncode_flagInclusion_mul_self hd hN hdN hD hdD, Matrix.one_mul,
    conjTranspose_flaggedEmbed_mul_self]

/-- **The readout of the flagged port on the full registers** (with the ancilla kept):
compress by `W J`, read the flag of Section 2; the complement goes to port `0`. -/
noncomputable def coherentReadout (hdD : d ≤ m + 1) (LN LM : ℕ) (i : Fin N) :
    Matrix (((Alice (Fin d) N ⊕ PortFlag (Fin d) N) × (ReflRecord m N LN LM × ReflLabel m N)) ⊕
      (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)))
      (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) ℂ :=
  compressReadout (swapEncode m N * flagInclusion hdD N)
    (flaggedReadout (Alice (Fin d) N) Sigma.fst 0) 0 (ReflRecord m N LN LM × ReflLabel m N) i

theorem sum_coherentReadout (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N) (hD : m + 1 = d + N / d)
    (hdD : d ≤ m + 1) (LN LM : ℕ) :
    ∑ i : Fin N, (coherentReadout hdD LN LM i)ᴴ * coherentReadout hdD LN LM i = 1 :=
  sum_conjTranspose_compressReadout_mul
    (conjTranspose_swapEncode_flagInclusion_mul_self hd hN hdN hD hdD)
    (fun i => (flaggedReadout_isHermitian _ _ i).eq) (flaggedReadout_mul_self _ _)
    (sum_flaggedReadout _ _) (0 : Fin N)

/-- The port-based instrument of an Alice operation `A` into the full registers with ancilla,
followed by `coherentReadout`. -/
noncomputable def readoutInstrument (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) (LN LM : ℕ)
    (A : Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) (Alice (Fin d) N) ℂ)
    (hA : Aᴴ * A = 1) :
    FiniteKrausInstrument (Alice (Fin d) N)
      (((Alice (Fin d) N ⊕ PortFlag (Fin d) N) × (ReflRecord m N LN LM × ReflLabel m N)) ⊕
        (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))) (Fin N) Unit where
  operator i _ := coherentReadout hdD LN LM i * A
  normalized := by
    calc ∑ i : Fin N, ∑ _u : Unit, (coherentReadout hdD LN LM i * A)ᴴ *
          (coherentReadout hdD LN LM i * A)
        = Aᴴ * (∑ i : Fin N, (coherentReadout hdD LN LM i)ᴴ * coherentReadout hdD LN LM i) * A := by
          simp only [Fintype.sum_unique, conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
            Matrix.mul_assoc]
      _ = 1 := by rw [sum_coherentReadout hd hN hdN hD hdD LN LM, Matrix.mul_one, hA]

/-- **Alice's operation with the exact reflection**: `J₀ (W J) R_f^{red} J_data`. -/
noncomputable def idealReflOp (hdD : d ≤ m + 1) (LN LM : ℕ)
    (e₀ : ReflRecord m N LN LM × ReflLabel m N) :
    Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) (Alice (Fin d) N) ℂ :=
  reflAncilla m N LN LM e₀ *
    (swapEncode m N * flagInclusion hdD N *
      flaggedIsometry (bellFrame (Fin d) N) (reflectionWeight (Fin d) N))

omit [NeZero N] in
theorem conjTranspose_idealReflOp_mul_self (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) (LN LM : ℕ)
    (e₀ : ReflRecord m N LN LM × ReflLabel m N) :
    (idealReflOp hdD LN LM e₀)ᴴ * idealReflOp hdD LN LM e₀ = 1 := by
  rw [idealReflOp, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (reflAncilla _ _ _ _ _),
    (isIsometry_reflAncilla LN LM e₀).conjTranspose_mul_self, Matrix.one_mul, conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ (swapEncode m N * flagInclusion hdD N),
    conjTranspose_swapEncode_flagInclusion_mul_self hd hN hdN hD hdD, Matrix.one_mul,
    conjTranspose_flaggedIsometry_mul_self]

/-- **Alice's operation with the implemented reflection**: `T (W J J_data)`. -/
noncomputable def coherentReflOp (hdD : d ≤ m + 1) (LN LM : ℕ)
    (U : Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))
      (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) ℂ)
    (e₀ : ReflRecord m N LN LM × ReflLabel m N) :
    Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) (Alice (Fin d) N) ℂ :=
  reflCircuit m N LN LM U e₀ * encodedData hdD N

omit [NeZero N] in
theorem conjTranspose_coherentReflOp_mul_self (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) (LN LM : ℕ)
    {U : Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))
      (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) ℂ}
    (hU : Uᴴ * U = 1) (e₀ : ReflRecord m N LN LM × ReflLabel m N) :
    (coherentReflOp hdD LN LM U e₀)ᴴ * coherentReflOp hdD LN LM U e₀ = 1 := by
  rw [coherentReflOp, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (reflCircuit m N LN LM U e₀),
    (isIsometry_reflCircuit LN LM e₀ hU).conjTranspose_mul_self, Matrix.one_mul,
    conjTranspose_encodedData_mul_self hd hN hdN hD hdD]

/-- The instrument of the ideal (exact-reflection) protocol on the full registers. -/
noncomputable def idealReflInstrument (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) (LN LM : ℕ)
    (e₀ : ReflRecord m N LN LM × ReflLabel m N) :
    FiniteKrausInstrument (Alice (Fin d) N)
      (((Alice (Fin d) N ⊕ PortFlag (Fin d) N) × (ReflRecord m N LN LM × ReflLabel m N)) ⊕
        (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))) (Fin N) Unit :=
  readoutInstrument hd hN hdN hD hdD LN LM (idealReflOp hdD LN LM e₀)
    (conjTranspose_idealReflOp_mul_self hd hN hdN hD hdD LN LM e₀)

/-- **The instrument of Alice in the coherent protocol**: encode, implemented reflection,
compressed readout. -/
noncomputable def coherentPBTInstrument (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) (LN LM : ℕ)
    {U : Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))
      (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) ℂ}
    (hU : Uᴴ * U = 1) (e₀ : ReflRecord m N LN LM × ReflLabel m N) :
    FiniteKrausInstrument (Alice (Fin d) N)
      (((Alice (Fin d) N ⊕ PortFlag (Fin d) N) × (ReflRecord m N LN LM × ReflLabel m N)) ⊕
        (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))) (Fin N) Unit :=
  readoutInstrument hd hN hdN hD hdD LN LM (coherentReflOp hdD LN LM U e₀)
    (conjTranspose_coherentReflOp_mul_self hd hN hdN hD hdD LN LM hU e₀)

/-- With the exact reflection the compressed readout has the effects of
`reflectionInstrument`. -/
theorem instrEffect_idealReflInstrument (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) (LN LM : ℕ)
    (e₀ : ReflRecord m N LN LM × ReflLabel m N) (i : Fin N) :
    instrEffect (idealReflInstrument hd hN hdN hD hdD LN LM e₀) i =
      reflectionEffect (Fin d) N i := by
  set W := swapEncode m N * flagInclusion hdD N
  set F := flaggedIsometry (bellFrame (Fin d) N) (reflectionWeight (Fin d) N)
  set Q := flaggedReadout (Alice (Fin d) N) (Sigma.fst : PortFlag (Fin d) N → Fin N) 0
  have hW : Wᴴ * W = 1 := conjTranspose_swapEncode_flagInclusion_mul_self hd hN hdN hD hdD
  have hJ := isIsometry_insertVector (κ := Alice (Fin d) N ⊕ PortFlag (Fin d) N) _
    (isUnitVector_single e₀)
  have h1 : (Q i * Wᴴ) ⊗ₖ (1 : Matrix (ReflRecord m N LN LM × ReflLabel m N)
      (ReflRecord m N LN LM × ReflLabel m N) ℂ) * idealReflOp hdD LN LM e₀ =
      insertVector (Alice (Fin d) N ⊕ PortFlag (Fin d) N) (Pi.single e₀ 1) * (Q i * F) := by
    rw [idealReflOp, reflAncilla, ← Matrix.mul_assoc, kronecker_one_mul_insertVector_comm,
      Matrix.mul_assoc, Matrix.mul_assoc (Q i), ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
  have h2 : (if i = 0 then (1 - W * Wᴴ) ⊗ₖ (1 : Matrix (ReflRecord m N LN LM × ReflLabel m N)
      (ReflRecord m N LN LM × ReflLabel m N) ℂ) else 0) * idealReflOp hdD LN LM e₀ = 0 := by
    split_ifs
    · rw [idealReflOp, reflAncilla, ← Matrix.mul_assoc, kronecker_one_mul_insertVector_comm,
        Matrix.mul_assoc, ← Matrix.mul_assoc (1 - W * Wᴴ), Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_assoc W, hW, Matrix.mul_one, sub_self, Matrix.zero_mul, Matrix.mul_zero]
    · exact Matrix.zero_mul _
  simp only [instrEffect, idealReflInstrument, readoutInstrument, coherentReadout,
    compressReadout, Fintype.sum_unique]
  rw [fromRows_mul, h1, h2, conjTranspose_fromRows_mul_fromRows, Matrix.mul_zero, add_zero,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (insertVector _ _),
    hJ.conjTranspose_mul_self, Matrix.one_mul, conjTranspose_mul,
    (flaggedReadout_isHermitian _ _ i).eq, Matrix.mul_assoc, ← Matrix.mul_assoc (Q i),
    flaggedReadout_mul_self, reflectionEffect, flaggedEffect, Matrix.mul_assoc]

/-- **The exact reflection reproduces Section 2's protocol**: the ideal instrument on the full
registers generates `reflectionChannel`. -/
theorem genChannel_idealReflInstrument (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) (LN LM : ℕ)
    (e₀ : ReflRecord m N LN LM × ReflLabel m N) :
    genChannel (maxEntangled (Fin N → Fin d)) (idealReflInstrument hd hN hdN hD hdD LN LM e₀) =
      reflectionChannel (Fin d) N := by
  rw [reflectionChannel]
  refine genChannel_eq_of_effects _ _ _ fun i => ?_
  rw [instrEffect_idealReflInstrument, instrEffect_reflectionInstrument]

/-- **The coherent protocol is close to Section 2's protocol**:
`diamondError(𝓣_coh, 𝓣_f) ≤ 4 √(p_N + p_M)` for every unitary `U` extending the coherent
extraction. -/
theorem diamondError_coherentPBT_reflectionChannel_le (hd : 0 < d) (hN : 2 ≤ N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) (LN LM : ℕ)
    (e₀ : ReflRecord m N LN LM × ReflLabel m N)
    {U : Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))
      (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) ℂ}
    (hU : Uᴴ * U = 1) (hUJ : U * reflAncilla m N LN LM e₀ = swapSumExtract m N LN LM) :
    diamondError
        (genChannel (maxEntangled (Fin N → Fin d))
          (coherentPBTInstrument hd (by omega) hdN hD hdD LN LM hU e₀))
        (reflectionChannel (Fin d) N) ≤
      4 * √(swapFailBound N LN + swapFailBound (m + N) LM) := by
  have hp := add_nonneg (swapFailBound_nonneg N LN) (swapFailBound_nonneg (m + N) LM)
  have hd' : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [← genChannel_idealReflInstrument hd (by omega) hdN hD hdD LN LM e₀]
  have hsq : 4 * √(swapFailBound N LN + swapFailBound (m + N) LM) =
      √(16 * (swapFailBound N LN + swapFailBound (m + N) LM)) := by
    rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsq]
  refine diamondError_genChannel_le isUnitVector_maxEntangled _ _ (by positivity) fun y => ?_
  have hX : cfc posPhase (swapSumOperator m N) * (swapEncode m N * flagInclusion hdD N) =
      swapEncode m N * flagInclusion hdD N *
        suppReflection (flaggedGram (bellFrame (Fin d) N) (reflectionWeight (Fin d) N)) :=
    cfc_swapSumOperator_mul_swapEncode_flagInclusion hd (by omega) hdN hD hdD fun _ => rfl
  have hdiff : coherentReflOp hdD LN LM U e₀ - idealReflOp hdD LN LM e₀ =
      (reflCircuit m N LN LM U e₀ -
        reflAncilla m N LN LM e₀ * cfc posPhase (swapSumOperator m N)) * encodedData hdD N := by
    rw [coherentReflOp, idealReflOp, Matrix.sub_mul, encodedData, flaggedIsometry,
      ← Matrix.mul_assoc _ (suppReflection _), ← hX]
    simp only [Matrix.mul_assoc]
  have hsum : ∑ i, ∑ k : Unit,
      vecNormSq (((coherentPBTInstrument hd (by omega) hdN hD hdD LN LM hU e₀).operator i k -
        (idealReflInstrument hd (by omega) hdN hD hdD LN LM e₀).operator i k) *ᵥ y) =
      vecNormSq ((coherentReflOp hdD LN LM U e₀ - idealReflOp hdD LN LM e₀) *ᵥ y) := by
    simp only [coherentPBTInstrument, idealReflInstrument, readoutInstrument, Fintype.sum_unique,
      ← Matrix.mul_sub, ← mulVec_mulVec]
    exact sum_vecNormSq_mulVec_of_sum_eq_one
      (sum_coherentReadout hd (by omega) hdN hD hdD LN LM) _
  rw [hsum, hdiff, ← mulVec_mulVec]
  have h := vecNormSq_reflCircuit_sub_le hN LN LM e₀ hU hUJ (encodedData hdD N *ᵥ y)
  rwa [vecNormSq_mulVec_of_isometry (conjTranspose_encodedData_mul_self hd (by omega) hdN hD hdD)]
    at h

/-- **[AN, Theorem 1], accuracy, without the circuit model**: port-based teleportation with the
EPR flag of Section 3 (`d ∣ N`, `D = d + N/d`) and the coherently extracted reflection satisfies
`diamondError(𝓣_coh, id) ≤ (d² - 1)/N + 4 √(p_N + p_M)`, `p_r = 2 exp(-L_r/(8B_r²))`, on arbitrary
references, for every unitary `U` extending the coherent extraction. -/
theorem diamondError_coherentPBT_le (hd : 1 < d) (hN : 2 ≤ N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) (LN LM : ℕ)
    (e₀ : ReflRecord m N LN LM × ReflLabel m N)
    {U : Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))
      (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) ℂ}
    (hU : Uᴴ * U = 1) (hUJ : U * reflAncilla m N LN LM e₀ = swapSumExtract m N LN LM) :
    diamondError
        (genChannel (maxEntangled (Fin N → Fin d))
          (coherentPBTInstrument (by omega) (by omega) hdN hD hdD LN LM hU e₀))
        (adConj (1 : Matrix (Fin d) (Fin d) ℂ)) ≤
      ((d : ℝ) ^ 2 - 1) / N + 4 * √(swapFailBound N LN + swapFailBound (m + N) LM) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have h1 := diamondError_coherentPBT_reflectionChannel_le (by omega) hN hdN hD hdD LN LM e₀ hU hUJ
  have h2 := diamondError_reflectionChannel_le (α := Fin d) (by simpa using hd)
    (by omega : 0 < N)
  rw [Fintype.card_fin] at h2
  have h3 := diamondError_triangle (genChannel (maxEntangled (Fin N → Fin d))
      (coherentPBTInstrument (by omega) (by omega) hdN hD hdD LN LM hU e₀))
    (reflectionChannel (Fin d) N) (adConj (1 : Matrix (Fin d) (Fin d) ℂ))
  linarith

/-- **Sample count**: `L_r ≥ 8B_r² log(64/ε²)` for `r = N, M` gives
`diamondError(𝓣_coh, id) ≤ (d² - 1)/N + ε`. -/
theorem diamondError_coherentPBT_le_of_le (hd : 1 < d) (hN : 2 ≤ N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) {ε : ℝ} (hε : 0 < ε) {LN LM : ℕ}
    (hLN : 8 * ((N : ℝ) * (N - 1) / 2) ^ 2 * Real.log (64 / ε ^ 2) ≤ LN)
    (hLM : 8 * (((m + N : ℕ) : ℝ) * ((m + N : ℕ) - 1) / 2) ^ 2 * Real.log (64 / ε ^ 2) ≤ LM)
    (e₀ : ReflRecord m N LN LM × ReflLabel m N)
    {U : Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))
      (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) ℂ}
    (hU : Uᴴ * U = 1) (hUJ : U * reflAncilla m N LN LM e₀ = swapSumExtract m N LN LM) :
    diamondError
        (genChannel (maxEntangled (Fin N → Fin d))
          (coherentPBTInstrument (by omega) (by omega) hdN hD hdD LN LM hU e₀))
        (adConj (1 : Matrix (Fin d) (Fin d) ℂ)) ≤ ((d : ℝ) ^ 2 - 1) / N + ε := by
  have hδ : (0 : ℝ) < ε ^ 2 / 32 := by positivity
  have e : 2 / (ε ^ 2 / 32) = 64 / ε ^ 2 := by field_simp; norm_num
  have h1 := swapFailBound_le hN hδ (by rwa [e])
  have h2 := swapFailBound_le (r := m + N) (by omega) hδ (by rwa [e])
  refine (diamondError_coherentPBT_le hd hN hdN hD hdD LN LM e₀ hU hUJ).trans ?_
  have hs : √(swapFailBound N LN + swapFailBound (m + N) LM) ≤ √(ε ^ 2 / 16) :=
    Real.sqrt_le_sqrt (by linarith)
  have hε4 : √(ε ^ 2 / 16) = ε / 4 := by
    rw [show ε ^ 2 / 16 = (ε / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  linarith

end NLQC.Core.PortBased
