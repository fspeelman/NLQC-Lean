module

public import NLQC.Math.SwapTestCircuit
public import NLQC.Math.CoherentEstimation
public import NLQC.Core.PBT.PortBasedCoherentProtocol

@[expose] public section

/-!
# The swap-sum reflection as an explicit register circuit
-/

namespace NLQC.Core.PortBased

open Matrix Equiv Finset NLQC.Math NLQC
open scoped ComplexOrder Kronecker

variable {m N : ℕ}

/-! ### The two stages -/

/-- The test exponents of the two stages: `false` = ports, `true` = all registers. -/
def pbtH (hN hM : ℕ) : Bool → ℕ
  | false => hN
  | true => hM

/-- The number of permuted registers of the two stages. -/
def pbtR (m N : ℕ) : Bool → ℕ
  | false => N
  | true => m + N

/-- The data permutations of the two stages. -/
def pbtAct (m N : ℕ) : (s : Bool) → Perm (Fin (pbtR m N s)) →* Perm (EncodedRegs m N)
  | false => tensorPermAct.comp (portPermHom m N)
  | true => tensorPermAct

theorem regBasisPermHom_comp_pbtAct_false :
    (regBasisPermHom.comp (pbtAct m N false) : Perm (Fin N) →* _) = portRep m N := by
  ext1 σ
  exact DFunLike.congr_fun regBasisPermHom_comp_tensorPermAct (portPermHom m N σ)

theorem regBasisPermHom_comp_pbtAct_true :
    (regBasisPermHom.comp (pbtAct m N true) : Perm (Fin (m + N)) →* _) = encPerm m N :=
  regBasisPermHom_comp_tensorPermAct

/-- **The gate parameters**: the data permutations, pair-state preparations `prepN`, `prepM`,
and the phase rule of [AN, Figure 3] on the two labels. -/
noncomputable def pbtParams (m N : ℕ) (prepN : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (prepM : Matrix (Fin (m + N) × Fin (m + N)) (Fin (m + N) × Fin (m + N)) ℂ) :
    SwapGateParams (EncodedRegs m N) (pbtR m N) where
  act := pbtAct m N
  prep s := match s with
    | false => prepN
    | true => prepM
  phase l := reflPhase m N (l false, l true)

theorem pbtParams_isUnitary {prepN : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    {prepM : Matrix (Fin (m + N) × Fin (m + N)) (Fin (m + N) × Fin (m + N)) ℂ}
    (hN : prepNᴴ * prepN = 1) (hM : prepMᴴ * prepM = 1) : (pbtParams m N prepN prepM).IsUnitary :=
  ⟨fun s => by cases s <;> assumption, fun l => star_reflPhase_mul_self _⟩

/-- **Pair-state preparations exist**: for every `r ≥ 2` and initial pair `p₀` there is a unitary
`P` with `P|p₀⟩ = (r(r-1))^{-1/2} ∑_{a ≠ b} |a, b⟩`. -/
theorem exists_pairPrep {r : ℕ} (hr : 2 ≤ r) (p₀ : Fin r × Fin r) :
    ∃ P : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ, Pᴴ * P = 1 ∧ ∀ τ, P τ p₀ = pairAmp r τ := by
  have hB : ((r * (r - 1) : ℕ) : ℂ) ≠ 0 := by
    have : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  have hc : star (((√((r * (r - 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
      (((√((r * (r - 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = ((r * (r - 1) : ℕ) : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  have hnorm : ∑ τ : Fin r × Fin r, star (pairAmp r τ) * pairAmp r τ = 1 := by
    calc ∑ τ : Fin r × Fin r, star (pairAmp r τ) * pairAmp r τ
        = ∑ a : Fin r, ∑ b : Fin r, (if a ≠ b then (1 : ℂ) else 0) *
            ((r * (r - 1) : ℕ) : ℂ)⁻¹ := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases hab : a = b
          · simp [pairAmp, hab]
          · simp only [pairAmp, ne_eq, hab, not_false_eq_true, ite_true, one_mul]
            exact hc
      _ = 1 := by
          simp only [← Finset.sum_mul]
          rw [sum_offDiag_one, mul_inv_cancel₀ hB]
  obtain ⟨U, hU, hUV⟩ := exists_unitary_extension (of fun τ (_ : Unit) => pairAmp r τ)
    (by
      ext a b
      simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply, Subsingleton.elim a b,
        ite_true]
      exact hnorm) ⟨fun _ => p₀, fun _ _ _ => rfl⟩
  exact ⟨U, hU, fun τ => hUV τ ()⟩

/-! ### The circuits -/

/-- **The extraction circuit**: the port stage, then the stage on all registers. -/
def pbtExtractCircuit (hN hM : ℕ) : List (List (SwapGate Bool (pbtH hN hM) × Bool)) :=
  swapStageCircuit false ++ swapStageCircuit true

/-- **The reflection circuit** ([AN, Figure 3] without `E`): extract, phase, uncompute. -/
def pbtReflCircuit (hN hM : ℕ) : List (List (SwapGate Bool (pbtH hN hM) × Bool)) :=
  pbtExtractCircuit hN hM ++ [[(.phase, false)]] ++ circuitInv (pbtExtractCircuit hN hM)

/-- **Depth** of the reflection circuit: `4(h_N + h_M) + 25` register-level layers. -/
theorem circuitDepth_pbtReflCircuit (hN hM : ℕ) :
    circuitDepth (pbtReflCircuit hN hM) = 4 * (hN + hM) + 25 := by
  simp only [pbtReflCircuit, pbtExtractCircuit, circuitDepth_append, circuitDepth_circuitInv,
    circuitDepth_singleton, circuitDepth_swapStageCircuit]
  simp only [pbtH]
  ring

/-- **Size** of the reflection circuit: `12(L_N + L_M) + 1` register-level gates. -/
theorem circuitSize_pbtReflCircuit (hN hM : ℕ) :
    circuitSize (pbtReflCircuit hN hM) = 12 * (2 ^ hN + 2 ^ hM) + 1 := by
  simp only [pbtReflCircuit, pbtExtractCircuit, circuitSize_append, circuitSize_circuitInv,
    circuitSize_singleton, circuitSize_swapStageCircuit, List.length_singleton]
  simp only [pbtH]
  ring

/-- **Every layer acts on disjoint registers.** -/
theorem isRegCircuit_pbtReflCircuit (hN hM : ℕ) :
    IsRegCircuit swapFlagSupp (pbtReflCircuit hN hM) := by
  have hE : IsRegCircuit swapFlagSupp (pbtExtractCircuit hN hM) :=
    (isRegCircuit_append _).2 ⟨isRegCircuit_swapStageCircuit _, isRegCircuit_swapStageCircuit _⟩
  refine (isRegCircuit_append _).2 ⟨(isRegCircuit_append _).2 ⟨hE, ?_⟩,
    isRegCircuit_circuitInv swapGateSupp hE⟩
  intro l hl
  simp only [List.mem_singleton] at hl
  subst hl
  exact List.pairwise_singleton _ _

/-- **Width**: `3(L_N + L_M) + 1` registers (the data register, `L` tests, `2L - 1` tree nodes and
a label per stage). -/
theorem card_pbtReg (hN hM : ℕ) :
    Fintype.card (SwapReg Bool (pbtH hN hM)) = 3 * (2 ^ hN + 2 ^ hM) + 1 := by
  rw [Fintype.card_congr SwapReg.equivSum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sigma, Fintype.card_sigma, Fintype.card_unit, Fintype.card_bool,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]
  show 1 + (2 ^ hM + 2 ^ hN + (2 ^ (hM + 1) - 1 + (2 ^ (hN + 1) - 1) + 2)) = _
  have h1 := Nat.one_le_two_pow (n := hN)
  have h2 := Nat.one_le_two_pow (n := hM)
  rw [pow_succ, pow_succ]
  omega

/-! ### Registers as records, labels and workspace -/

/-- The tree workspace of the two stages. -/
abbrev PBTWork (m N hN hM : ℕ) : Type :=
  (Fin (2 ^ (hN + 1) - 1) → Perm (Fin N)) × (Fin (2 ^ (hM + 1) - 1) → Perm (Fin (m + N)))

instance (m N hN hM : ℕ) : Fintype (PBTWork m N hN hM) := inferInstance
instance (m N hN hM : ℕ) : DecidableEq (PBTWork m N hN hM) := inferInstance

/-- The basis states of the registers. -/
abbrev PBTBasis (m N hN hM : ℕ) : Type :=
  SwapBasis (pbtH hN hM) (EncodedRegs m N) (pbtR m N)

/-- The records and labels of `PortBasedCoherentReflection`. -/
abbrev PBTEnv (m N hN hM : ℕ) : Type := ReflRecord m N (2 ^ hN) (2 ^ hM) × ReflLabel m N

/-- **The registers as data, records, labels and workspace.** -/
def pbtEquiv (m N hN hM : ℕ) :
    PBTBasis m N hN hM ≃ (EncodedRegs m N × PBTEnv m N hN hM) × PBTWork m N hN hM where
  toFun x := ((x .data, ((fun j => x (.test false j), fun j => x (.test true j)),
    (x (.label false), x (.label true)))), (fun k => x (.node false k), fun k => x (.node true k)))
  invFun p := fun i => match i with
    | .data => p.1.1
    | .test false j => p.1.2.1.1 j
    | .test true j => p.1.2.1.2 j
    | .node false k => p.2.1 k
    | .node true k => p.2.2 k
    | .label false => p.1.2.2.1
    | .label true => p.1.2.2.2
  left_inv x := by
    funext i
    rcases i with _ | ⟨_ | _, j⟩ | ⟨_ | _, k⟩ | (_ | _) <;> rfl
  right_inv p := rfl

/-- The workspace at the identity. -/
def pbtWork₀ (m N hN hM : ℕ) : PBTWork m N hN hM := (fun _ => 1, fun _ => 1)

/-- The initial records and labels: tests at `(true, p₀)`, labels `0`. -/
def pbtEnv₀ (hN hM : ℕ) (pN : Fin N × Fin N) (pM : Fin (m + N) × Fin (m + N)) :
    PBTEnv m N hN hM :=
  ((fun _ => (true, pN), fun _ => (true, pM)), (swapLabelZero N, swapLabelZero (m + N)))

/-- A matrix on the registers, as a matrix on data, records, labels and workspace. -/
def pbtMatrix (hN hM : ℕ) (M : Matrix (PBTBasis m N hN hM) (PBTBasis m N hN hM) ℂ) :
    Matrix ((EncodedRegs m N × PBTEnv m N hN hM) × PBTWork m N hN hM)
      ((EncodedRegs m N × PBTEnv m N hN hM) × PBTWork m N hN hM) ℂ :=
  M.submatrix (pbtEquiv m N hN hM).symm (pbtEquiv m N hN hM).symm

theorem pbtMatrix_mul (hN hM : ℕ) (A B : Matrix (PBTBasis m N hN hM) (PBTBasis m N hN hM) ℂ) :
    pbtMatrix hN hM (A * B) = pbtMatrix hN hM A * pbtMatrix hN hM B :=
  (submatrix_mul_equiv A B _ _ _).symm

theorem pbtMatrix_conjTranspose (hN hM : ℕ) (A : Matrix (PBTBasis m N hN hM) _ ℂ) :
    pbtMatrix hN hM Aᴴ = (pbtMatrix hN hM A)ᴴ := by
  ext; simp [pbtMatrix]

/-- Basis states with different workspace differ on some tree register. -/
theorem not_regAgreeOn_allNodes {hN hM : ℕ} {a b : EncodedRegs m N × PBTEnv m N hN hM}
    {w w' : PBTWork m N hN hM} (hw : w ≠ w') :
    ¬ RegAgreeOn (allNodes (pbtH hN hM)) ((pbtEquiv m N hN hM).symm (a, w))
      ((pbtEquiv m N hN hM).symm (b, w')) := by
  intro h
  apply hw
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · exact h _ (node_mem_allNodes false k)
  · exact h _ (node_mem_allNodes true k)

theorem isWorkspaceDiag_pbtMatrix {hN hM : ℕ} {M : Matrix (PBTBasis m N hN hM) _ ℂ}
    (hM' : RegFixes (allNodes (pbtH hN hM)) M) : IsWorkspaceDiag (pbtMatrix hN hM M) :=
  fun _ _ _ _ hw => hM' _ _ (not_regAgreeOn_allNodes hw)

/-! ### The extraction unitary -/

variable {hN hM : ℕ} {prepN : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
  {prepM : Matrix (Fin (m + N) × Fin (m + N)) (Fin (m + N) × Fin (m + N)) ℂ}

/-- The operator of the extraction circuit. -/
noncomputable def pbtExtractOp (hN hM : ℕ) (prepN : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (prepM : Matrix (Fin (m + N) × Fin (m + N)) (Fin (m + N) × Fin (m + N)) ℂ) :
    Matrix (PBTBasis m N hN hM) (PBTBasis m N hN hM) ℂ :=
  circuitOp (swapOp (pbtParams m N prepN prepM)) (pbtExtractCircuit hN hM)

theorem pbtExtractOp_eq :
    pbtExtractOp hN hM prepN prepM = swapStageOp (pbtParams m N prepN prepM) true *
      swapStageOp (pbtParams m N prepN prepM) false := by
  rw [pbtExtractOp, pbtExtractCircuit, circuitOp_append]
  rfl

theorem regFixes_pbtExtractOp :
    RegFixes (allNodes (pbtH hN hM)) (pbtExtractOp hN hM prepN prepM) := by
  rw [pbtExtractOp_eq]
  exact (swapStageOp_regFixes _ _).mul (swapStageOp_regFixes _ _)

theorem isWorkspaceDiag_pbtExtract :
    IsWorkspaceDiag (pbtMatrix hN hM (pbtExtractOp hN hM prepN prepM)) :=
  isWorkspaceDiag_pbtMatrix regFixes_pbtExtractOp

/-- **The extraction circuit on the identity workspace**, a matrix on data, records and labels
(the circuit preserves the workspace, `isWorkspaceDiag_pbtExtract`). -/
noncomputable def pbtExtractUnitary (hN hM : ℕ) (prepN : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (prepM : Matrix (Fin (m + N) × Fin (m + N)) (Fin (m + N) × Fin (m + N)) ℂ) :
    Matrix (EncodedRegs m N × PBTEnv m N hN hM) (EncodedRegs m N × PBTEnv m N hN hM) ℂ :=
  workspaceBlock (pbtMatrix hN hM (pbtExtractOp hN hM prepN prepM)) (pbtWork₀ m N hN hM)

theorem pbtExtractOp_unitary (hpN : prepNᴴ * prepN = 1) (hpM : prepMᴴ * prepM = 1) :
    (pbtExtractOp hN hM prepN prepM)ᴴ * pbtExtractOp hN hM prepN prepM = 1 :=
  circuitOp_unitary _ (daggerOp_unitary _ (swapGateOp_unitary (pbtParams_isUnitary hpN hpM))) _

/-- **The extraction unitary is unitary.** -/
theorem pbtExtractUnitary_unitary (hpN : prepNᴴ * prepN = 1) (hpM : prepMᴴ * prepM = 1) :
    (pbtExtractUnitary hN hM prepN prepM)ᴴ * pbtExtractUnitary hN hM prepN prepM = 1 := by
  refine workspaceBlock_unitary isWorkspaceDiag_pbtExtract ?_ _
  rw [← pbtMatrix_conjTranspose, ← pbtMatrix_mul, pbtExtractOp_unitary hpN hpM]
  ext p q
  simp [pbtMatrix, Matrix.one_apply]

theorem mul_reflAncilla_apply {LN LM : ℕ} {e₀ : ReflRecord m N LN LM × ReflLabel m N}
    (U : Matrix (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N))
      (EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) ℂ)
    (p : EncodedRegs m N × (ReflRecord m N LN LM × ReflLabel m N)) (b : EncodedRegs m N) :
    (U * reflAncilla m N LN LM e₀) p b = U p (b, e₀) := by
  rw [reflAncilla, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single e₀]
    · simp
    · intro e _ he; simp [he]
    · simp
  · intro c _ hc
    exact Finset.sum_eq_zero fun e _ => by simp [hc]
  · simp

/-- **On initial ancillas the explicit circuit is the coherent extraction isometry** of
`PortBasedCoherentReflection`: `U J₀ = V` with all records retained. -/
theorem pbtExtractUnitary_mul_reflAncilla {pN : Fin N × Fin N}
    {pM : Fin (m + N) × Fin (m + N)} (hpN : ∀ τ, prepN τ pN = pairAmp N τ)
    (hpM : ∀ τ, prepM τ pM = pairAmp (m + N) τ) :
    pbtExtractUnitary hN hM prepN prepM * reflAncilla m N (2 ^ hN) (2 ^ hM) (pbtEnv₀ hN hM pN pM) =
      swapSumExtract m N (2 ^ hN) (2 ^ hM) := by
  ext ⟨a, q, l⟩ b
  rw [mul_reflAncilla_apply]
  simp only [pbtExtractUnitary, workspaceBlock, pbtMatrix, of_apply, submatrix_apply]
  rw [pbtExtractOp_eq]
  set P := pbtParams m N prepN prepM
  have hx₁ : IsStageInit (h := pbtH hN hM) false pN
      ((pbtEquiv m N hN hM).symm ((b, pbtEnv₀ hN hM pN pM), pbtWork₀ m N hN hM)) :=
    ⟨fun _ => rfl, fun _ => rfl, rfl⟩
  have hx₂ : IsStageInit (h := pbtH hN hM) true pM
      ((pbtEquiv m N hN hM).symm ((b, pbtEnv₀ hN hM pN pM), pbtWork₀ m N hN hM)) :=
    ⟨fun _ => rfl, fun _ => rfl, rfl⟩
  rw [swapStageOp_mul_apply_init P (s₁ := false) (s₂ := true) (by decide) (p₁ := pN) (p₂ := pM)
    hpN hpM hx₁ hx₂]
  have hoff : RegAgreeOff (stageOutSet (pbtH hN hM) false ∪ stageOutSet (pbtH hN hM) true)
      ((pbtEquiv m N hN hM).symm ((a, q, l), pbtWork₀ m N hN hM))
      ((pbtEquiv m N hN hM).symm ((b, pbtEnv₀ hN hM pN pM), pbtWork₀ m N hN hM)) := by
    intro i hi
    rcases i with _ | ⟨s, j⟩ | ⟨_ | _, k⟩ | s
    · exact absurd (Finset.mem_union_left _ (by simp [stageOutSet])) hi
    · exact absurd (by cases s <;> simp [stageOutSet, testSet]) hi
    · rfl
    · rfl
    · exact absurd (by cases s <;> simp [stageOutSet]) hi
  simp only [hoff, true_and, swapSumExtract, coherentExtract, of_apply, reflEstimate]
  have hk : (stageKraus (pbtH hN hM) P true fun j =>
        testVal (pbtH hN hM) (EncodedRegs m N) (pbtR m N)
          ((pbtEquiv m N hN hM).symm ((a, q, l), pbtWork₀ m N hN hM)) true j) *
      stageKraus (pbtH hN hM) P false (fun j =>
        testVal (pbtH hN hM) (EncodedRegs m N) (pbtR m N)
          ((pbtEquiv m N hN hM).symm ((a, q, l), pbtWork₀ m N hN hM)) false j) =
      reflKraus m N (2 ^ hN) (2 ^ hM) q := by
    simp only [stageKraus, reflKraus]
    have e1 : regBasisPermHom.comp (P.act true) = encPerm m N :=
      regBasisPermHom_comp_pbtAct_true
    have e2 : regBasisPermHom.comp (P.act false) = portRep m N :=
      regBasisPermHom_comp_pbtAct_false
    rw [e1, e2]
    rfl
  rw [hk]
  have hlab : (labelVal (pbtH hN hM) (EncodedRegs m N) (pbtR m N)
        ((pbtEquiv m N hN hM).symm ((a, q, l), pbtWork₀ m N hN hM)) false =
      stageEstimate (pbtH hN hM) (EncodedRegs m N) (pbtR m N) false
        ((pbtEquiv m N hN hM).symm ((a, q, l), pbtWork₀ m N hN hM)) ∧
      labelVal (pbtH hN hM) (EncodedRegs m N) (pbtR m N)
        ((pbtEquiv m N hN hM).symm ((a, q, l), pbtWork₀ m N hN hM)) true =
      stageEstimate (pbtH hN hM) (EncodedRegs m N) (pbtR m N) true
        ((pbtEquiv m N hN hM).symm ((a, q, l), pbtWork₀ m N hN hM))) ↔
      (swapLabelEstimate N (2 ^ hN) q.1, swapLabelEstimate (m + N) (2 ^ hM) q.2) = l := by
    rw [Prod.ext_iff]
    exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  simp only [hlab]
  rfl

/-! ### The reflection circuit -/

/-- The operator of the reflection circuit. -/
noncomputable def pbtReflOp (hN hM : ℕ) (prepN : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (prepM : Matrix (Fin (m + N) × Fin (m + N)) (Fin (m + N) × Fin (m + N)) ℂ) :
    Matrix (PBTBasis m N hN hM) (PBTBasis m N hN hM) ℂ :=
  circuitOp (swapOp (pbtParams m N prepN prepM)) (pbtReflCircuit hN hM)

/-- The phase gate on the labels. -/
theorem circuitOp_phase :
    circuitOp (swapOp (pbtParams m N prepN prepM)) [[(SwapGate.phase, false)]] =
      diagonal fun x : PBTBasis m N hN hM =>
        reflPhase m N (labelVal _ _ _ x false, labelVal _ _ _ x true) := by
  simp [layerOp, swapOp, daggerOp, swapGateOp, pbtParams]

theorem pbtReflOp_eq :
    pbtReflOp hN hM prepN prepM = (pbtExtractOp hN hM prepN prepM)ᴴ *
      diagonal (fun x : PBTBasis m N hN hM =>
        reflPhase m N (labelVal _ _ _ x false, labelVal _ _ _ x true)) *
      pbtExtractOp hN hM prepN prepM := by
  simp only [pbtReflOp, pbtReflCircuit, circuitOp_append, circuitOp_circuitInv, circuitOp_phase,
    pbtExtractOp, Matrix.mul_assoc]

theorem pbtMatrix_phase :
    pbtMatrix hN hM (diagonal fun x : PBTBasis m N hN hM =>
        reflPhase m N (labelVal _ _ _ x false, labelVal _ _ _ x true)) =
      diagonal fun p : (EncodedRegs m N × PBTEnv m N hN hM) × PBTWork m N hN hM =>
        reflPhase m N p.1.2.2 := by
  ext p q
  simp only [pbtMatrix, submatrix_apply]
  by_cases hpq : p = q
  · subst hpq; simp only [diagonal_apply_eq]; rfl
  · rw [diagonal_apply_ne _ hpq,
      diagonal_apply_ne _ fun e => hpq ((pbtEquiv m N hN hM).symm.injective e)]

theorem workspaceBlock_pbtPhase :
    workspaceBlock (diagonal fun p : (EncodedRegs m N × PBTEnv m N hN hM) × PBTWork m N hN hM =>
        reflPhase m N p.1.2.2) (pbtWork₀ m N hN hM) =
      labelPhase (R := ReflRecord m N (2 ^ hN) (2 ^ hM)) (reflPhase m N) := by
  ext p q
  simp only [workspaceBlock, of_apply, labelPhase]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [diagonal_apply_ne _ hpq, diagonal_apply_ne _ fun e => hpq (Prod.mk.inj e).1]

theorem isWorkspaceDiag_diagonal {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W]
    [DecidableEq W] (g : X × W → ℂ) : IsWorkspaceDiag (diagonal g) := fun a b w w' hw => by
  have : (a, w) ≠ (b, w') := fun e => hw (Prod.mk.inj e).2
  simp [diagonal_apply_ne _ this]

/-- **The reflection circuit on the identity workspace is `U† G U`** for the extraction unitary. -/
theorem workspaceBlock_pbtReflOp :
    workspaceBlock (pbtMatrix hN hM (pbtReflOp hN hM prepN prepM)) (pbtWork₀ m N hN hM) =
      (pbtExtractUnitary hN hM prepN prepM)ᴴ * labelPhase (reflPhase m N) *
        pbtExtractUnitary hN hM prepN prepM := by
  rw [pbtReflOp_eq, pbtMatrix_mul, pbtMatrix_mul, pbtMatrix_conjTranspose, pbtMatrix_phase,
    workspaceBlock_mul ((isWorkspaceDiag_pbtExtract.conjTranspose).mul
      (isWorkspaceDiag_diagonal _)), workspaceBlock_mul isWorkspaceDiag_pbtExtract.conjTranspose,
    workspaceBlock_conjTranspose, workspaceBlock_pbtPhase]
  rfl

theorem isWorkspaceDiag_pbtRefl :
    IsWorkspaceDiag (pbtMatrix hN hM (pbtReflOp hN hM prepN prepM)) := by
  rw [pbtReflOp_eq, pbtMatrix_mul, pbtMatrix_mul, pbtMatrix_conjTranspose, pbtMatrix_phase]
  exact (isWorkspaceDiag_pbtExtract.conjTranspose.mul (isWorkspaceDiag_diagonal _)).mul
    isWorkspaceDiag_pbtExtract

/-- **The reflection circuit with every ancilla kept**: input `|b⟩` on the data register, all
ancillas initial; output on the data, the records and labels, and the tree workspace. -/
noncomputable def pbtReflStine (hN hM : ℕ) (prepN : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (prepM : Matrix (Fin (m + N) × Fin (m + N)) (Fin (m + N) × Fin (m + N)) ℂ)
    (pN : Fin N × Fin N) (pM : Fin (m + N) × Fin (m + N)) :
    Matrix (EncodedRegs m N × (PBTEnv m N hN hM × PBTWork m N hN hM)) (EncodedRegs m N) ℂ :=
  of fun p b => pbtReflOp hN hM prepN prepM ((pbtEquiv m N hN hM).symm ((p.1, p.2.1), p.2.2))
    ((pbtEquiv m N hN hM).symm ((b, pbtEnv₀ hN hM pN pM), pbtWork₀ m N hN hM))

/-- **The explicit circuit is the reflection of `PortBasedCoherentReflection`**: the workspace
returns to the identity and the rest is `reflCircuit` with `U = pbtExtractUnitary`. -/
theorem pbtReflStine_apply (pN : Fin N × Fin N) (pM : Fin (m + N) × Fin (m + N))
    (p : EncodedRegs m N × (PBTEnv m N hN hM × PBTWork m N hN hM)) (b : EncodedRegs m N) :
    pbtReflStine hN hM prepN prepM pN pM p b =
      if p.2.2 = pbtWork₀ m N hN hM then
        reflCircuit m N (2 ^ hN) (2 ^ hM) (pbtExtractUnitary hN hM prepN prepM)
          (pbtEnv₀ hN hM pN pM) (p.1, p.2.1) b
      else 0 := by
  rcases p with ⟨a, env, w⟩
  simp only [pbtReflStine, of_apply]
  by_cases hw : w = pbtWork₀ m N hN hM
  · subst hw
    rw [ite_eq_left rfl, reflCircuit, mul_reflAncilla_apply, ← workspaceBlock_pbtReflOp]
    rfl
  · rw [ite_eq_right hw]
    exact isWorkspaceDiag_pbtRefl (a, env) (b, pbtEnv₀ hN hM pN pM) w _ hw

/-- A pure extra environment does not change the channel. -/
theorem channelOf_of_extra_env {κ ι ε W : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] [Fintype ε] [DecidableEq ε] [Fintype W] [DecidableEq W]
    {F : Matrix (κ × (ε × W)) ι ℂ} {G : Matrix (κ × ε) ι ℂ} {w₀ : W}
    (hF : ∀ k e w i, F (k, (e, w)) i = if w = w₀ then G (k, e) i else 0) :
    channelOf F = channelOf G := by
  refine LinearMap.ext fun ρ => ?_
  ext k k'
  simp only [channelOf_apply, ptraceB, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single w₀]
  · simp only [Matrix.mul_apply, conjTranspose_apply, hF, ite_true]
  · intro w _ hw
    simp only [Matrix.mul_apply, conjTranspose_apply, hF, ite_eq_right hw, zero_mul,
      Finset.sum_const_zero, star_zero, mul_zero]
  · simp

theorem channelOf_pbtReflStine (pN : Fin N × Fin N) (pM : Fin (m + N) × Fin (m + N)) :
    channelOf (pbtReflStine hN hM prepN prepM pN pM) =
      channelOf (reflCircuit m N (2 ^ hN) (2 ^ hM) (pbtExtractUnitary hN hM prepN prepM)
        (pbtEnv₀ hN hM pN pM)) :=
  channelOf_of_extra_env fun k e w i => pbtReflStine_apply pN pM (k, (e, w)) i

/-- **[AN, Lemma 4] for the explicit circuit (without `E`)**: the channel of the reflection
circuit, all ancillas traced out, is within `diamondError ≤ 4 √(p_N + p_M)` of the exact
reflection `Ad_{phase(X)}`, `p_r = 2 exp(-L_r/(8B_r²))`, for any pair-state preparations. -/
theorem diamondError_pbtReflStine_le (hN2 : 2 ≤ N) (hpN' : prepNᴴ * prepN = 1)
    (hpM' : prepMᴴ * prepM = 1) {pN : Fin N × Fin N} {pM : Fin (m + N) × Fin (m + N)}
    (hpN : ∀ τ, prepN τ pN = pairAmp N τ) (hpM : ∀ τ, prepM τ pM = pairAmp (m + N) τ) :
    diamondError (channelOf (pbtReflStine hN hM prepN prepM pN pM))
        (adConj (cfc posPhase (swapSumOperator m N))) ≤
      4 * √(swapFailBound N (2 ^ hN) + swapFailBound (m + N) (2 ^ hM)) := by
  rw [channelOf_pbtReflStine]
  exact diamondError_reflCircuit_le hN2 _ _ _ (pbtExtractUnitary_unitary hpN' hpM')
    (pbtExtractUnitary_mul_reflAncilla hpN hpM)

/-- **Sample count**: `L_r = 2^{h_r} ≥ 8B_r² log(64/ε²)` gives `diamondError ≤ ε`. -/
theorem diamondError_pbtReflStine_le_of_le (hN2 : 2 ≤ N) {ε : ℝ} (hε : 0 < ε)
    (hLN : 8 * ((N : ℝ) * (N - 1) / 2) ^ 2 * Real.log (64 / ε ^ 2) ≤ ((2 ^ hN : ℕ) : ℝ))
    (hLM : 8 * (((m + N : ℕ) : ℝ) * ((m + N : ℕ) - 1) / 2) ^ 2 * Real.log (64 / ε ^ 2) ≤
      ((2 ^ hM : ℕ) : ℝ))
    (hpN' : prepNᴴ * prepN = 1) (hpM' : prepMᴴ * prepM = 1) {pN : Fin N × Fin N}
    {pM : Fin (m + N) × Fin (m + N)} (hpN : ∀ τ, prepN τ pN = pairAmp N τ)
    (hpM : ∀ τ, prepM τ pM = pairAmp (m + N) τ) :
    diamondError (channelOf (pbtReflStine hN hM prepN prepM pN pM))
        (adConj (cfc posPhase (swapSumOperator m N))) ≤ ε := by
  rw [channelOf_pbtReflStine]
  exact diamondError_reflCircuit_le_of_le hN2 hε hLN hLM _ (pbtExtractUnitary_unitary hpN' hpM')
    (pbtExtractUnitary_mul_reflAncilla hpN hpM)

/-- **[AN, Theorem 1], accuracy, with the explicit reflection circuit**: port-based
teleportation with the EPR flag (`d ∣ N`, `D = m + 1 = d + N/d`) whose reflection is the
register circuit `pbtReflCircuit` (on its identity workspace) satisfies
`diamondError(𝓣, id) ≤ (d² - 1)/N + 4 √(p_N + p_M)` on arbitrary references. -/
theorem diamondError_pbtCircuitPBT_le {d : ℕ} (hd : 1 < d) (hN2 : 2 ≤ N) [NeZero N]
    (hdN : d ∣ N) (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) (hpN' : prepNᴴ * prepN = 1)
    (hpM' : prepMᴴ * prepM = 1) {pN : Fin N × Fin N} {pM : Fin (m + N) × Fin (m + N)}
    (hpN : ∀ τ, prepN τ pN = pairAmp N τ) (hpM : ∀ τ, prepM τ pM = pairAmp (m + N) τ) :
    diamondError
        (genChannel (maxEntangled (Fin N → Fin d))
          (coherentPBTInstrument (by omega) (by omega) hdN hD hdD (2 ^ hN) (2 ^ hM)
            (pbtExtractUnitary_unitary (hN := hN) (hM := hM) hpN' hpM') (pbtEnv₀ hN hM pN pM)))
        (adConj (1 : Matrix (Fin d) (Fin d) ℂ)) ≤
      ((d : ℝ) ^ 2 - 1) / N + 4 * √(swapFailBound N (2 ^ hN) + swapFailBound (m + N) (2 ^ hM)) :=
  diamondError_coherentPBT_le hd hN2 hdN hD hdD _ _ _ _
    (pbtExtractUnitary_mul_reflAncilla hpN hpM)

/-! ### Gate costs and the choice of the number of tests -/

/-- **Cost depth of the reflection circuit**: with `cost` the depth of an implementation of each
primitive, the implementation has depth `2(T_N + T_M) + c_phase`, where
`T_s = c_hp + 2(c_leaf + h_s c_mul) + c_apply + c_hh + c_est`. -/
theorem circuitCostDepth_pbtReflCircuit (c : SwapGateCost Bool) :
    circuitCostDepth (swapGateCost c) (pbtReflCircuit hN hM) =
      2 * ((c.hp false + 2 * (c.leaf false + hN * c.mul false) + c.apply false + c.hh false +
          c.est false) +
        (c.hp true + 2 * (c.leaf true + hM * c.mul true) + c.apply true + c.hh true +
          c.est true)) + c.phase := by
  have hinv := circuitCostDepth_circuitInv
    (fun g : SwapGate Bool (pbtH hN hM) => swapGateCost c (g, false)) (pbtExtractCircuit hN hM)
  have e : (fun p : SwapGate Bool (pbtH hN hM) × Bool => swapGateCost c (p.1, false)) =
      swapGateCost c := by
    funext p; rfl
  rw [e] at hinv
  simp only [pbtReflCircuit, circuitCostDepth_append, hinv]
  simp only [pbtExtractCircuit, circuitCostDepth_append, circuitCostDepth_swapStageCircuit]
  simp only [circuitCostDepth, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    List.sum_cons, List.sum_nil, add_zero, swapGateCost, max_eq_left (Nat.zero_le _), pbtH]
  ring

/-- **Polylogarithmic depth from polylogarithmic primitives**: if every primitive has an
implementation of depth at most `K`, the reflection circuit has one of depth at most
`K (4(h_N + h_M) + 25)`. -/
theorem circuitCostDepth_pbtReflCircuit_le (c : SwapGateCost Bool) {K : ℕ}
    (hK : ∀ p : SwapGate Bool (pbtH hN hM) × Bool, swapGateCost c p ≤ K) :
    circuitCostDepth (swapGateCost c) (pbtReflCircuit hN hM) ≤ K * (4 * (hN + hM) + 25) := by
  rw [← circuitDepth_pbtReflCircuit]
  exact circuitCostDepth_le fun _ _ p _ => hK p

/-- **The number of tests**: `h_r = ⌈log₂ ⌈8B_r² log(64/ε²)⌉⌉`, `B_r = r(r-1)/2`. -/
noncomputable def pbtSampleExp (r : ℕ) (ε : ℝ) : ℕ :=
  Nat.clog 2 ⌈8 * ((r : ℝ) * (r - 1) / 2) ^ 2 * Real.log (64 / ε ^ 2)⌉₊

theorem le_two_pow_pbtSampleExp (r : ℕ) (ε : ℝ) :
    8 * ((r : ℝ) * (r - 1) / 2) ^ 2 * Real.log (64 / ε ^ 2) ≤ ((2 ^ pbtSampleExp r ε : ℕ) : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_pow_clog (by norm_num) _))

/-- **The reflection to accuracy `ε` with the explicit sample count.** -/
theorem diamondError_pbtReflStine_le_sampleExp (hN2 : 2 ≤ N) {ε : ℝ} (hε : 0 < ε)
    (hpN' : prepNᴴ * prepN = 1) (hpM' : prepMᴴ * prepM = 1) {pN : Fin N × Fin N}
    {pM : Fin (m + N) × Fin (m + N)} (hpN : ∀ τ, prepN τ pN = pairAmp N τ)
    (hpM : ∀ τ, prepM τ pM = pairAmp (m + N) τ) :
    diamondError (channelOf (pbtReflStine (pbtSampleExp N ε) (pbtSampleExp (m + N) ε) prepN prepM
        pN pM)) (adConj (cfc posPhase (swapSumOperator m N))) ≤ ε :=
  diamondError_pbtReflStine_le_of_le hN2 hε (le_two_pow_pbtSampleExp N ε)
    (le_two_pow_pbtSampleExp (m + N) ε) hpN' hpM' hpN hpM

/-- **Depth with the explicit sample count**: `4(⌈log₂ L_N⌉ + ⌈log₂ L_M⌉) + 25` with
`L_r = ⌈8B_r² log(64/ε²)⌉`; size `12(2^{h_N} + 2^{h_M}) + 1` with `2^{h_r} < 2 L_r`. -/
theorem circuitDepth_pbtReflCircuit_sampleExp (ε : ℝ) :
    circuitDepth (pbtReflCircuit (pbtSampleExp N ε) (pbtSampleExp (m + N) ε)) =
      4 * (pbtSampleExp N ε + pbtSampleExp (m + N) ε) + 25 :=
  circuitDepth_pbtReflCircuit _ _

theorem two_pow_pbtSampleExp_lt (r : ℕ) (ε : ℝ)
    (h1 : 1 < ⌈8 * ((r : ℝ) * (r - 1) / 2) ^ 2 * Real.log (64 / ε ^ 2)⌉₊) :
    2 ^ pbtSampleExp r ε < 2 * ⌈8 * ((r : ℝ) * (r - 1) / 2) ^ 2 * Real.log (64 / ε ^ 2)⌉₊ := by
  have := Nat.pow_pred_clog_lt_self 2 h1
  have hpos : 0 < pbtSampleExp r ε := Nat.clog_pos (by norm_num) h1
  unfold pbtSampleExp at hpos ⊢
  rw [← Nat.succ_pred_eq_of_pos hpos, pow_succ]
  omega

end NLQC.Core.PortBased
