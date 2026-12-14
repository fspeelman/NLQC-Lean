module

public import NLQC.Core.Games.OrthogonalityBroadcasting
public import NLQC.Core.Unitaries.MagicBasis
public import NLQC.Core.Localization.RankOneLocalization
public import NLQC.Core.Games.BroadcastReductions

@[expose] public section

/-!
# A qutrit ensemble separating quantum and classical orthogonality broadcasting
-/


namespace NLQC.Papers.GeorgeOrthogonalityBroadcasting

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core NLQC.Core.Broadcast
open scoped Kronecker ComplexOrder

/-- The sign `±1` of the label. -/
def sgn (i : Fin 2) : ℂ := if i = 0 then 1 else -1

/-- `√2 |±_{01}⟩`, `√2 |±_{02}⟩`, `√2 |±̃_{12}⟩`. -/
def qutritVec : Fin 3 → Fin 2 → Fin 3 → ℂ
  | 0, i => ![1, sgn i, 0]
  | 1, i => ![1, 0, sgn i]
  | 2, i => ![0, 1, sgn i * Complex.I]

/-- The states `|±_{01}⟩`, `|±_{02}⟩`, `|±̃_{12}⟩`. -/
noncomputable def qutritState (θ : Fin 3) (i : Fin 2) : Fin 3 → ℂ :=
  invSqrtTwo • qutritVec θ i

/-- The ensemble of `Thm:classical-broadcasting-separation`. -/
noncomputable def qutritEnsemble (θ : Fin 3) (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  pureState (qutritState θ i)

theorem star_qutritVec_dot (θ : Fin 3) (i : Fin 2) :
    star (qutritVec θ i) ⬝ᵥ qutritVec θ i = 2 := by
  fin_cases θ <;> fin_cases i <;>
    simp [qutritVec, sgn, dotProduct, Fin.sum_univ_three] <;> norm_num

theorem star_qutritState_dot (θ : Fin 3) (i : Fin 2) :
    star (qutritState θ i) ⬝ᵥ qutritState θ i = 1 := by
  rw [qutritState, star_smul, smul_dotProduct, dotProduct_smul, star_qutritVec_dot, smul_eq_mul,
    smul_eq_mul, star_invSqrtTwo, ← mul_assoc, invSqrtTwo_sq]
  norm_num

theorem qutritEnsemble_isDensity (θ : Fin 3) (i : Fin 2) : IsDensity (qutritEnsemble θ i) := by
  refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
  rw [qutritEnsemble, pureState, trace_vecMulVec, dotProduct_comm, star_qutritState_dot]

/-! ### No classical broadcasting -/

/-- The matrix with columns `qutritVec 0 a`, `qutritVec 1 b`, `qutritVec 2 c`. -/
def choiceMat (a b c : Fin 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  of fun r k => ![qutritVec 0 a, qutritVec 1 b, qutritVec 2 c] k r

/-- **Every one-from-each-pair choice spans `ℂ³`**: the eight determinants are `-s₁ - s₀ s₂ i`,
with real part `∓1`. -/
theorem det_choiceMat_ne_zero (a b c : Fin 2) : (choiceMat a b c).det ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [choiceMat, det_fin_three, qutritVec, sgn] at this

/-- A positive effect killing one state from each pair is zero. -/
theorem eq_zero_of_kills {M : Matrix (Fin 3) (Fin 3) ℂ}
    (h : ∀ θ, ∃ i, M *ᵥ qutritVec θ i = 0) : M = 0 := by
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  obtain ⟨c, hc⟩ := h 2
  have hMV : M * choiceMat a b c = 0 := by
    ext r k
    fin_cases k
    · simpa [choiceMat, Matrix.mul_apply, mulVec, dotProduct] using congrFun ha r
    · simpa [choiceMat, Matrix.mul_apply, mulVec, dotProduct] using congrFun hb r
    · simpa [choiceMat, Matrix.mul_apply, mulVec, dotProduct] using congrFun hc r
  have hu : IsUnit (choiceMat a b c).det := isUnit_iff_ne_zero.mpr (det_choiceMat_ne_zero a b c)
  calc M = M * choiceMat a b c * (choiceMat a b c)⁻¹ := by
        rw [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = 0 := by rw [hMV, Matrix.zero_mul]

/-- The classical condition forces every effect to kill one state from each pair. -/
theorem kills_of_separating {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef)
    (h : ∀ θ, trace (M * qutritEnsemble θ 0) * trace (M * qutritEnsemble θ 1) = 0) :
    ∀ θ, ∃ i, M *ᵥ qutritVec θ i = 0 := by
  intro θ
  have hz : ∀ i, trace (M * qutritEnsemble θ i) = 0 → M *ᵥ qutritVec θ i = 0 := by
    intro i hi
    rw [qutritEnsemble, trace_mul_pureState_eq] at hi
    have h1 := (hM.dotProduct_mulVec_zero_iff).mp hi
    rw [qutritState, mulVec_smul] at h1
    have h0 : invSqrtTwo ≠ 0 := by
      intro h0; have := invSqrtTwo_sq; rw [h0, zero_mul] at this; norm_num at this
    exact (smul_eq_zero.mp h1).resolve_left h0
  rcases mul_eq_zero.mp (h θ) with h0 | h1
  · exact ⟨0, hz 0 h0⟩
  · exact ⟨1, hz 1 h1⟩

/-- **No POVM satisfies the classical broadcasting condition** for the qutrit ensemble. -/
theorem not_hasSeparatingPOVM : ¬ HasSeparatingPOVM qutritEnsemble := by
  rintro ⟨X, _, P, hP⟩
  have h0 : ∀ x, P.effect x = 0 := fun x =>
    eq_zero_of_kills (kills_of_separating (P.positive x) fun θ => hP θ x 0 1 (by decide))
  have := congrFun (congrFun P.normalized 0) 0
  simp [h0] at this

/-- **The qutrit ensemble admits no classical orthogonality broadcasting**, with any finite
instrument, readouts and decoders (via the exact criterion). -/
theorem qutrit_not_classicallyBroadcastable : ¬ ClassicallyBroadcastable qutritEnsemble := by
  rw [classicallyBroadcastable_iff qutritEnsemble_isDensity]
  exact not_hasSeparatingPOVM

/-! ### Quantum broadcasting -/

/-- `√2 U|k⟩`: `|00⟩ + |11⟩`, `|00⟩ - |11⟩`, `|01⟩ + |10⟩`. -/
def isoCol : Fin 3 → Fin 2 → Fin 2 → ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![1, 0; 0, -1]
  | 2 => !![0, 1; 1, 0]

/-- The isometry `U : ℂ³ → ℂ² ⊗ ℂ²` (trivial environment). -/
noncomputable def qutritIso : Matrix ((Fin 2 × Fin 2) × Unit) (Fin 3) ℂ :=
  of fun p k => invSqrtTwo * isoCol k p.1.1 p.1.2

theorem qutritIso_isometry : IsIsometry qutritIso := by
  unfold IsIsometry
  ext k l
  have h2 := invSqrtTwo_sq
  fin_cases k <;> fin_cases l <;>
    simp [qutritIso, isoCol, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, star_invSqrtTwo] <;>
    linear_combination 2 * h2

/-- The qubit readout vectors: the `Z`, `X` and `Y` eigenbases. -/
noncomputable def qubitVec : Fin 3 → Fin 2 → Fin 2 → ℂ
  | 0, i => Pi.single i 1
  | 1, i => invSqrtTwo • ![1, sgn i]
  | 2, i => invSqrtTwo • ![1, sgn i * Complex.I]

theorem qutritIso_mulVec (θ : Fin 3) (i : Fin 2) :
    qutritIso *ᵥ qutritState θ i = prodVec (qubitVec θ i) (qubitVec θ i) fun _ => 1 := by
  have h2 := invSqrtTwo_sq
  have hI := Complex.I_sq
  funext ⟨⟨a, b⟩, u⟩
  fin_cases θ <;> fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [qutritIso, isoCol, qutritState, qutritVec, qubitVec, prodVec, sgn, mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    first
      | ring1
      | linear_combination 2 * h2
      | linear_combination (-2) * h2
      | linear_combination (-invSqrtTwo ^ 2) * hI

theorem star_qubitVec_dot (θ : Fin 3) (i : Fin 2) : star (qubitVec θ i) ⬝ᵥ qubitVec θ i = 1 := by
  have h2 := invSqrtTwo_sq
  have hI := Complex.I_sq
  fin_cases θ <;> fin_cases i <;>
    simp [qubitVec, sgn, dotProduct, Fin.sum_univ_two, conj_invSqrtTwo] <;>
    first
      | linear_combination 2 * h2
      | linear_combination 2 * h2 - invSqrtTwo ^ 2 * hI

/-- The projective qubit readout in the basis `θ`. -/
noncomputable def qubitPOVM (θ : Fin 3) : FinitePOVM (Fin 2) (Fin 2) where
  effect i := pureState (qubitVec θ i)
  positive _ := posSemidef_vecMulVec_self_star _
  normalized := by
    have h2 := invSqrtTwo_sq
    have hI := Complex.I_sq
    rw [Fin.sum_univ_two]
    ext a b
    fin_cases θ <;> fin_cases a <;> fin_cases b <;>
      simp [qubitVec, sgn, pureState_apply, conj_invSqrtTwo] <;>
      first
        | linear_combination 2 * h2
        | linear_combination (-2) * h2
        | linear_combination 2 * h2 - invSqrtTwo ^ 2 * hI
        | linear_combination 2 * h2 + invSqrtTwo ^ 2 * hI
        | linear_combination (-2) * h2 + invSqrtTwo ^ 2 * hI
        | linear_combination (-2) * h2 - invSqrtTwo ^ 2 * hI
        | linear_combination 2 * h2 - 2 * invSqrtTwo ^ 2 * hI

/-- The broadcasting strategy: apply `U`, then both recipients measure in the basis `θ`. -/
noncomputable def qutritStrategy : QStrategy (Fin 3) (Fin 2) (Fin 2) Unit (Fin 3) (Fin 2) where
  iso := qutritIso
  isometry := qutritIso_isometry
  alice := qubitPOVM
  bob := qubitPOVM

theorem qutritStrategy_isPerfect : qutritStrategy.IsPerfect qutritEnsemble := by
  intro θ i
  have hu : star (fun _ : Unit => (1 : ℂ)) ⬝ᵥ (fun _ : Unit => (1 : ℂ)) = 1 := by
    simp [dotProduct]
  constructor
  · show (trace (pureState (qubitVec θ i) *
      ptraceB _ _ (channelOf qutritIso (pureState (qutritState θ i))))).re = 1
    rw [trace_mul_ptraceB_channelOf_prod _ _ (qutritIso_mulVec θ i)]
    simp only [ pureState_mulVec, star_qubitVec_dot, one_smul, hu,
      mul_one, Complex.one_re]
  · show (trace (pureState (qubitVec θ i) *
      ptraceA _ _ (channelOf qutritIso (pureState (qutritState θ i))))).re = 1
    rw [trace_mul_ptraceA_channelOf_prod _ _ (qutritIso_mulVec θ i)]
    simp only [ pureState_mulVec, star_qubitVec_dot, one_smul, hu,
      mul_one, Complex.one_re]

/-- **The qutrit ensemble admits perfect (quantum) orthogonality broadcasting.** -/
theorem qutrit_broadcastable : Broadcastable qutritEnsemble :=
  ⟨Fin 2, Fin 2, Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, qutritStrategy, qutritStrategy_isPerfect⟩

/-- **`Thm:classical-broadcasting-separation`**: the three orthogonal qutrit pairs
`|±_{01}⟩`, `|±_{02}⟩`, `|±̃_{12}⟩` admit perfect orthogonality broadcasting, but no perfect
classical orthogonality broadcasting. -/
theorem classical_broadcasting_separation :
    Broadcastable qutritEnsemble ∧ ¬ ClassicallyBroadcastable qutritEnsemble :=
  ⟨qutrit_broadcastable, qutrit_not_classicallyBroadcastable⟩

/-- **`P_bc = 1`** for the qutrit ensemble, for every normalized prior. -/
theorem qutrit_bcValue_eq_one {p : Fin 3 → Fin 2 → ℝ} (hp0 : ∀ θ i, 0 ≤ p θ i)
    (hp1 : ∑ θ, ∑ i, p θ i = 1) : bcValue p qutritEnsemble = 1 :=
  bcValue_eq_one hp0 hp1 qutritEnsemble_isDensity qutrit_broadcastable

end NLQC.Papers.GeorgeOrthogonalityBroadcasting
