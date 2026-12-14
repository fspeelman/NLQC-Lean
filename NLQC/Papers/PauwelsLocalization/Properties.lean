module

public import NLQC.Papers.PauwelsLocalization.Classification

@[expose] public section

/-!
# Pauwels et al.: properties of the localizable measurements
-/

namespace NLQC.Papers.PauwelsLocalization

open Matrix NLQC.Math NLQC.Core
open scoped Kronecker

local notation "Q2" => Fin 2 × Fin 2

/-! ### Exact overlaps -/

theorem overlapA_smul_cpx {n : ℕ} (hn : 0 < n) (R : Matrix Q2 Q2 ZOmega) (j k : Q2) :
    overlapA (((Real.sqrt n)⁻¹ : ℂ) • cpx R) j k = ZOmega.toC (overlapAZ R j k) / (n : ℂ) ^ 2 := by
  have hr : star ((Real.sqrt n)⁻¹ : ℂ) = ((Real.sqrt n)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv]; exact Complex.conj_ofReal _
  have hc : ((Real.sqrt n)⁻¹ : ℂ) * ((Real.sqrt n)⁻¹ : ℂ) = (n : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast; rfl
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [overlapA, redA, redA, coeffMat_colOf_smul_cpx, coeffMat_colOf_smul_cpx, overlapAZ,
    cpx_trace, cpx_mul, cpx_mul, cpx_mul, cpx_ct, cpx_ct]
  simp only [conjTranspose_smul, hr, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
    smul_eq_mul]
  rw [hc]
  field_simp

theorem overlapB_smul_cpx {n : ℕ} (hn : 0 < n) (R : Matrix Q2 Q2 ZOmega) (j k : Q2) :
    overlapB (((Real.sqrt n)⁻¹ : ℂ) • cpx R) j k = ZOmega.toC (overlapBZ R j k) / (n : ℂ) ^ 2 := by
  have hr : star ((Real.sqrt n)⁻¹ : ℂ) = ((Real.sqrt n)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv]; exact Complex.conj_ofReal _
  have hc : ((Real.sqrt n)⁻¹ : ℂ) * ((Real.sqrt n)⁻¹ : ℂ) = (n : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast; rfl
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [overlapB, redB, redB, coeffMat_colOf_smul_cpx, coeffMat_colOf_smul_cpx, overlapBZ,
    cpx_trace, cpx_mul, cpx_mul, cpx_mul, cpx_ct, cpx_ct]
  have ht : ∀ A : Matrix (Fin 2) (Fin 2) ZOmega, cpx Aᵀ = (cpx A)ᵀ := fun A => rfl
  simp only [ht, transpose_smul, conjTranspose_smul, hr, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, trace_smul, smul_eq_mul]
  rw [hc]
  field_simp

/-! ### Tangles and iso-entanglement -/

/-- The tangle `t = 2 (1 - tr ρ_A²)` of the basis vector `j` (footnote of `eq:EJM`). -/
noncomputable def tangle (M : Matrix Q2 Q2 ℂ) (j : Q2) : ℂ := 2 * (1 - overlapA M j j)

/-- All basis vectors have the same tangle. -/
def IsIsoEntangled (M : Matrix Q2 Q2 ℂ) : Prop := ∀ j k, tangle M j = tangle M k

/-- `tr ρ_A² = tr ρ_B²` for a pure state. -/
theorem overlapB_self (M : Matrix Q2 Q2 ℂ) (j : Q2) : overlapB M j j = overlapA M j j := by
  simp only [overlapB, overlapA, redA, redB, coeffMat, colOf, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two, transpose_apply, conjTranspose_apply, of_apply, Matrix.diag_apply]
  ring

/-- **Tangles are invariants** of `def:equivalence`, up to relabelling. -/
theorem tangle_eq_of_basisEquiv {M M' : Matrix Q2 Q2 ℂ} (h : BasisEquiv M M') :
    ∃ f : Equiv.Perm Q2, ∀ j, tangle M' j = tangle M (f j) := by
  obtain ⟨UA, UB, s, Q, hA, hB, hQ, rfl⟩ := h
  obtain ⟨f, hf⟩ := hQ.exists_perm
  refine ⟨f, fun j => ?_⟩
  simp only [tangle]
  rw [overlapA_monomial hf, Matrix.mul_assoc, overlapA_kronecker hA hB]
  cases s
  · simp [swapIf]
  · simp only [swapIf, ↓reduceIte, overlapA_swap, overlapB_self]

theorem isIsoEntangled_of_basisEquiv {M M' : Matrix Q2 Q2 ℂ} (h : BasisEquiv M M')
    (hM : IsIsoEntangled M) : IsIsoEntangled M' := by
  obtain ⟨f, hf⟩ := tangle_eq_of_basisEquiv h
  intro j k
  rw [hf, hf, hM]

theorem isIsoEntangled_iff_of_basisEquiv {M M' : Matrix Q2 Q2 ℂ} (h : BasisEquiv M M') :
    IsIsoEntangled M ↔ IsIsoEntangled M' :=
  ⟨isIsoEntangled_of_basisEquiv h, isIsoEntangled_of_basisEquiv h.symm⟩

/-- `tr ρ_A(ψ_j)²` of `repHat i`, unnormalized. -/
def purityNumerators : List (List ℤ) :=
  [[1, 1, 1, 1], [2, 2, 2, 2], [4, 4, 4, 4], [2, 2, 4, 4], [14, 14, 14, 14], [12, 12, 12, 12],
    [12, 12, 12, 12], [56, 56, 56, 56]]

/-- The tangles of the representatives. -/
def tangleValues : List (List ℚ) :=
  [[0, 0, 0, 0], [1, 1, 1, 1], [0, 0, 0, 0], [1, 1, 0, 0], [1 / 4, 1 / 4, 1 / 4, 1 / 4],
    [1 / 2, 1 / 2, 1 / 2, 1 / 2], [1 / 2, 1 / 2, 1 / 2, 1 / 2], [1 / 4, 1 / 4, 1 / 4, 1 / 4]]

/-- The tangle of basis vector `j` of `rep i`. -/
def tangleValue (i : ℕ) (j : Q2) : ℚ := (tangleValues.getD i []).getD (q2idx j) 0

theorem purity_exact : ∀ i < 8, ∀ j : Q2,
    overlapAZ (repHat i) j j = (((purityNumerators.getD i []).getD (q2idx j) 0 : ℤ) : ZOmega) ∧
    tangleValue i j =
      2 * (1 - ((purityNumerators.getD i []).getD (q2idx j) 0 : ℚ) / (repNorm i : ℚ) ^ 2) := by
  decide +kernel

/-- **The tangles of the eight representatives** (`sec:classification`). -/
theorem tangle_rep {i : ℕ} (hi : i < 8) (j : Q2) : tangle (rep i) j = (tangleValue i j : ℂ) := by
  obtain ⟨h1, h2⟩ := purity_exact i hi j
  rw [tangle, rep, repC, overlapA_smul_cpx (repNorm_pos i hi), h1, h2, ZOmega.toC_intCast]
  push_cast
  rfl

theorem tangleValue_iso : ∀ i < 8, ((∀ j k : Q2, tangleValue i j = tangleValue i k) ↔ i ≠ 3) := by
  decide +kernel

/-- **Every representative except pBSM is iso-entangled.** -/
theorem rep_isIsoEntangled_iff {i : ℕ} (hi : i < 8) : IsIsoEntangled (rep i) ↔ i ≠ 3 := by
  rw [← tangleValue_iso i hi, IsIsoEntangled]
  simp only [tangle_rep hi, Rat.cast_inj]

/-- **[PPDG, `sec:classification`]** A basis in the three-ebit family is iso-entangled iff it
is not equivalent to the partial Bell state measurement. -/
theorem isoEntangled_iff_of_family {M : Matrix Q2 Q2 ℂ} (hM : InVaidmanFamily 2 M) :
    IsIsoEntangled M ↔ ¬ BasisEquiv (rep 3) M := by
  obtain ⟨i, hi, he⟩ := (theorem_two.1 M).mp hM
  rw [← isIsoEntangled_iff_of_basisEquiv he, rep_isIsoEntangled_iff hi]
  constructor
  · intro h3 h
    exact h3 (theorem_two.2 i hi 3 (by norm_num) (he.trans h.symm))
  · rintro h rfl
    exact h he

/-! ### The matrices of `app:properties` -/

/-- `M_{E₂}` of `app:properties`, times `2`. -/
def e2AppHat : Matrix Q2 Q2 ZOmega := matOfList
  [[0, ⟨0, 1, 0, -1⟩, ⟨0, -1, 0, 1⟩, 0], [1, -1, -1, 1], [1, 1, 1, 1],
    [⟨0, 1, 0, -1⟩, 0, 0, ⟨0, -1, 0, 1⟩]]

/-- `M_{tBSM}` of `app:properties`, times `2`. -/
def tbsmAppHat : Matrix Q2 Q2 ZOmega := matOfList
  [[1, 1, 1, 1], [1, -1, -1, 1], [0, ⟨0, 1, 0, -1⟩, ⟨0, -1, 0, 1⟩, 0],
    [⟨0, -1, 0, 1⟩, 0, 0, ⟨0, 1, 0, -1⟩]]

/-- The form of tBSM in `app:twistedbell`, times `2`. -/
def tbsmTwistHat : Matrix Q2 Q2 ZOmega := matOfList
  [[1, 1, 1, 1], [⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, -1, 0⟩],
    [⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩],
    [⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 1, 0⟩]]

/-- `√2 CRot_{π/2}`: the controlled `Y` rotation `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ R_Y(π/2)` of
`eq:twisted`, `eq:tbsm`. -/
def cRotHat : Matrix Q2 Q2 ZOmega := matOfList
  [[⟨0, 1, 0, -1⟩, 0, 0, 0], [0, ⟨0, 1, 0, -1⟩, 0, 0], [0, 0, 1, -1], [0, 0, 1, 1]]

/-- `CRot_{π/2}`. -/
noncomputable def cRotC : Matrix Q2 Q2 ℂ := ((Real.sqrt (2 : ℕ))⁻¹ : ℂ) • cpx cRotHat

/-- The printed matrices of `app:properties`: `0` EJM, `1` `E₂`, `2` tBSM, `3` `B₂`, and `4`
the form of tBSM in `app:twistedbell` (unnormalized). The EJM and `B₂` matrices are
`repHat 7` and `repHat 6`. -/
def appHat : ℕ → Matrix Q2 Q2 ZOmega
  | 0 => repHat 7
  | 1 => e2AppHat
  | 2 => tbsmAppHat
  | 3 => repHat 6
  | 4 => tbsmTwistHat
  | 5 => cRotHat * repHat 1
  | _ => cRotHat * repHat 0

/-- The representative of the class of `appHat k`. -/
def appRep (k : ℕ) : ℕ := [7, 4, 5, 6, 5, 5, 2].getD k 0

/-- The normalized printed matrices. -/
noncomputable def appC (k : ℕ) : Matrix Q2 Q2 ℂ :=
  ((Real.sqrt (repNorm (appRep k)))⁻¹ : ℂ) • cpx (appHat k)

theorem appC_zero : appC 0 = rep 7 := rfl

theorem appC_three : appC 3 = rep 6 := rfl

/-- The printed matrices as exact bases. -/
def appExact (k : ℕ) : ExactBasis ZOmega := ⟨repNorm (appRep k), appHat k⟩

theorem appC_eq_exact (k : ℕ) : appC k = (appExact k).M ZOmega.embedding := by
  simp [appC, appExact, ExactBasis.M, ZOmega.embedding, cpx, Complex.ofReal_inv]

theorem appExact_valid : ∀ k < 7, (appExact k).UnitaryR ZOmega.conj ∧
    (appExact k).LevelTwoR ZOmega.conj := by decide +kernel

theorem appC_mem_vaidman_two {k : ℕ} (hk : k < 7) : appC k ∈ vaidman pauliBasis 2 := by
  rw [appC_eq_exact]
  exact (appExact k).vaidmanTwo ZOmega.embedding (appExact_valid k hk).1 (appExact_valid k hk).2

theorem blochSumZ_app : ∀ k < 7, ∀ p ∈ [2, 3, 4],
    blochSumZ (appHat k) p = blochSumZ (repHat (appRep k)) p := by decide +kernel

theorem appRep_lt : ∀ k < 7, appRep k < 8 := by decide

theorem blochPowerSum_app {k : ℕ} (hk : k < 7) {p : ℕ} (hp : p ∈ [2, 3, 4]) :
    blochPowerSum (appC k) p = blochPowerSum (rep (appRep k)) p := by
  have hn := repNorm_pos _ (appRep_lt k hk)
  rw [appC, rep, repC, blochPowerSum_smul_cpx hn, blochPowerSum_smul_cpx hn,
    blochSumZ_app k hk p hp]

/-- **The printed `app:properties` matrices are in `V₂`, in the classes of EJM, `E₂`, tBSM and
`B₂`; the `app:twistedbell` form of tBSM is in `V₂` and equivalent to tBSM.** -/
theorem app_equiv {k : ℕ} (hk : k < 7) : BasisEquiv (rep (appRep k)) (appC k) := by
  obtain ⟨i, hi, he⟩ := (theorem_two.1 _).mp (inVaidmanFamily_of_mem (appC_mem_vaidman_two hk))
  have hr := appRep_lt k hk
  suffices i = appRep k by subst this; exact he
  apply blochValues_injective i hi _ hr
  have e : ∀ p ∈ [2, 3, 4], blochPowerSum (rep i) p = blochPowerSum (rep (appRep k)) p :=
    fun p hp => by rw [← he.blochPowerSum_eq p, blochPowerSum_app hk hp]
  obtain ⟨a2, a3, a4⟩ := blochPowerSum_rep hi
  obtain ⟨b2, b3, b4⟩ := blochPowerSum_rep hr
  have e2 := e 2 (by simp)
  have e3 := e 3 (by simp)
  have e4 := e 4 (by simp)
  rw [a2, b2] at e2
  rw [a3, b3] at e3
  rw [a4, b4] at e4
  exact Prod.ext (Rat.cast_injective e2) (Prod.ext (Rat.cast_injective e3)
    (Rat.cast_injective e4))

theorem smul_cpx_mul_smul_cpx (m n : ℕ) (A B : Matrix Q2 Q2 ZOmega) :
    (((Real.sqrt m)⁻¹ : ℂ) • cpx A) * (((Real.sqrt n)⁻¹ : ℂ) • cpx B) =
      ((Real.sqrt ((m * n : ℕ) : ℝ))⁻¹ : ℂ) • cpx (A * B) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, cpx_mul, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_inv]

/-- **[PPDG, `eq:twisted`]** The `π/2`-twisted basis is `CRot_{π/2}` applied to the product
basis (up to equivalence). -/
theorem twisted_equiv_cRot : BasisEquiv (rep 2) (cRotC * rep 0) := by
  have e : cRotC * rep 0 = appC 6 := by
    rw [cRotC, rep, repC, smul_cpx_mul_smul_cpx, appC, show appRep 6 = 2 from rfl,
      show appHat 6 = cRotHat * repHat 0 from rfl, show 2 * repNorm 0 = repNorm 2 from rfl]
  have h := app_equiv (k := 6) (by norm_num)
  rw [show appRep 6 = 2 from rfl] at h
  rw [e]
  exact h

/-- **[PPDG, `eq:tbsm`]** The twisted Bell measurement is `CRot_{π/2}` applied to the Bell
measurement (up to equivalence). -/
theorem tbsm_equiv_cRot : BasisEquiv (rep 5) (cRotC * rep 1) := by
  have e : cRotC * rep 1 = appC 5 := by
    rw [cRotC, rep, repC, smul_cpx_mul_smul_cpx, appC, show appRep 5 = 5 from rfl,
      show appHat 5 = cRotHat * repHat 1 from rfl, show 2 * repNorm 1 = repNorm 5 from rfl]
  have h := app_equiv (k := 5) (by norm_num)
  rw [show appRep 5 = 5 from rfl] at h
  rw [e]
  exact h

/-! ### Bloch-vector autocorrelations -/

/-- `mm_A(j,k) = m_A(j) · m_A(k) = 2 tr ρ_A(ψ_j) ρ_A(ψ_k) - 1` (unit vectors). -/
noncomputable def blochGramA (M : Matrix Q2 Q2 ℂ) (j k : Q2) : ℂ := 2 * overlapA M j k - 1

/-- `mm_B(j,k) = m_B(j) · m_B(k)`. -/
noncomputable def blochGramB (M : Matrix Q2 Q2 ℂ) (j k : Q2) : ℂ := 2 * overlapB M j k - 1

/-- `d⁻¹ T` as a matrix over `Q2`. -/
def matQ (T : List (List ℤ)) (d : ℕ) : Matrix Q2 Q2 ℚ :=
  of fun j k => ((T.getD (q2idx j) []).getD (q2idx k) 0 : ℚ) / d

/-- The autocorrelation tables `(mm_A, mm_B, d)` of `app:properties`, times `d`, for EJM, `E₂`
(with the erratum at `mm_A(4,1)` corrected), tBSM and `B₂`. -/
def gramTables : List (List (List ℤ) × List (List ℤ) × ℕ) :=
  [([[3, -1, -1, -1], [-1, 3, -1, -1], [-1, -1, 3, -1], [-1, -1, -1, 3]],
      [[3, -1, -1, -1], [-1, 3, -1, -1], [-1, -1, 3, -1], [-1, -1, -1, 3]], 4),
    ([[3, 1, -3, -1], [1, 3, -1, -3], [-3, -1, 3, 1], [-1, -3, 1, 3]],
      [[3, -3, 1, -1], [-3, 3, -1, 1], [1, -1, 3, -3], [-1, 1, -3, 3]], 4),
    ([[1, -1, 1, -1], [-1, 1, -1, 1], [1, -1, 1, -1], [-1, 1, -1, 1]],
      [[1, -1, -1, 1], [-1, 1, 1, -1], [-1, 1, 1, -1], [1, -1, -1, 1]], 2),
    ([[1, -1, 0, 0], [-1, 1, 0, 0], [0, 0, 1, -1], [0, 0, -1, 1]],
      [[1, 1, -1, -1], [1, 1, -1, -1], [-1, -1, 1, 1], [-1, -1, 1, 1]], 2)]

/-- `mm_A` of the `k`-th printed matrix. -/
def gramA (k : ℕ) : Matrix Q2 Q2 ℚ :=
  matQ (gramTables.getD k ([], [], 1)).1 (gramTables.getD k ([], [], 1)).2.2

/-- `mm_B` of the `k`-th printed matrix. -/
def gramB (k : ℕ) : Matrix Q2 Q2 ℚ :=
  matQ (gramTables.getD k ([], [], 1)).2.1 (gramTables.getD k ([], [], 1)).2.2

/-- `2 d · overlap = n² (d · mm + d)`. -/
def gramNum (T : List (List ℤ)) (d n : ℕ) (j k : Q2) : ℤ :=
  (n : ℤ) ^ 2 * ((T.getD (q2idx j) []).getD (q2idx k) 0 + d)

theorem gram_exact : ∀ k < 4, ∀ j j' : Q2,
    (((2 * (gramTables.getD k ([], [], 1)).2.2 : ℕ) : ZOmega) * overlapAZ (appHat k) j j' =
      ((gramNum (gramTables.getD k ([], [], 1)).1 (gramTables.getD k ([], [], 1)).2.2
        (repNorm (appRep k)) j j' : ℤ) : ZOmega)) ∧
    (((2 * (gramTables.getD k ([], [], 1)).2.2 : ℕ) : ZOmega) * overlapBZ (appHat k) j j' =
      ((gramNum (gramTables.getD k ([], [], 1)).2.1 (gramTables.getD k ([], [], 1)).2.2
        (repNorm (appRep k)) j j' : ℤ) : ZOmega)) ∧
    0 < (gramTables.getD k ([], [], 1)).2.2 := by
  decide +kernel

theorem gram_of_exact {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {o : ℂ} {T : List (List ℤ)}
    {j k : Q2} (h : ((2 * d : ℕ) : ℂ) * o = (gramNum T d n j k : ℂ)) :
    2 * (o / (n : ℂ) ^ 2) - 1 = (matQ T d j k : ℂ) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [gramNum, matQ, of_apply] at h ⊢
  push_cast at h ⊢
  field_simp
  linear_combination h

/-- **[PPDG, `app:properties`]** The Bloch-vector autocorrelations of the printed EJM, `E₂`,
tBSM and `B₂` matrices (with the `E₂` erratum corrected). -/
theorem app_gram {k : ℕ} (hk : k < 4) (j j' : Q2) :
    blochGramA (appC k) j j' = (gramA k j j' : ℂ) ∧
      blochGramB (appC k) j j' = (gramB k j j' : ℂ) := by
  obtain ⟨hA, hB, hd⟩ := gram_exact k hk j j'
  have hn := repNorm_pos _ (appRep_lt k (by omega))
  have cA := congrArg ZOmega.toC hA
  have cB := congrArg ZOmega.toC hB
  rw [ZOmega.toC_mul, ZOmega.toC_natCast, ZOmega.toC_intCast] at cA cB
  refine ⟨?_, ?_⟩
  · rw [blochGramA, appC, overlapA_smul_cpx hn]
    exact gram_of_exact hd hn cA
  · rw [blochGramB, appC, overlapB_smul_cpx hn]
    exact gram_of_exact hd hn cB

/-- The erratum in the printed `mm_A` of `E₂`: the entry `(4,1)` is `-1/4`, not `1/4`. -/
theorem e2_gram_erratum : blochGramA (appC 1) (1, 1) (0, 0) = -1 / 4 ∧
    blochGramA (appC 1) (0, 0) (1, 1) = -1 / 4 := by
  rw [(app_gram (by norm_num) _ _).1, (app_gram (by norm_num) _ _).1]
  simp [gramA, matQ, gramTables, q2idx]

end NLQC.Papers.PauwelsLocalization
