module

public import NLQC.Core.Games.SeparableBroadcast
public import NLQC.Papers.GeorgeOrthogonalityBroadcasting.QutritSeparation

@[expose] public section

/-!
# Orthogonality broadcasting that needs entangled outputs
-/

namespace NLQC.Papers.GeorgeOrthogonalityBroadcasting

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core NLQC.Core.Broadcast
open scoped Kronecker ComplexOrder

/-- The basis vector `|k⟩` of `ℂ⁴`. -/
def ket4 (k : Fin 4) : Fin 4 → ℂ := Pi.single k 1

/-- The eight states of `Thm:no-sep-comm`. -/
noncomputable def sepVec : Fin 4 → Fin 2 → Fin 4 → ℂ
  | 0, 0 => ket4 0
  | 0, 1 => ket4 1
  | 1, i => invSqrtTwo • (ket4 1 + sgn i • ket4 2)
  | 2, i => invSqrtTwo • (ket4 1 + sgn i • ket4 3)
  | 3, i => invSqrtTwo • (ket4 2 + (sgn i * Complex.I) • ket4 3)

/-- The ensemble of `Thm:no-sep-comm`. -/
noncomputable def sepEnsemble (θ : Fin 4) (i : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  pureState (sepVec θ i)

theorem star_sepVec_dot (θ : Fin 4) (i : Fin 2) : star (sepVec θ i) ⬝ᵥ sepVec θ i = 1 := by
  have h2 := invSqrtTwo_sq
  have hI := Complex.I_sq
  fin_cases θ <;> fin_cases i <;>
    simp [sepVec, ket4, sgn, dotProduct, Fin.sum_univ_four, Pi.single_apply, conj_invSqrtTwo] <;>
    first
      | linear_combination 2 * h2
      | linear_combination 2 * h2 - invSqrtTwo ^ 2 * hI

theorem sepEnsemble_isDensity (θ : Fin 4) (i : Fin 2) : IsDensity (sepEnsemble θ i) := by
  refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
  rw [sepEnsemble, pureState, trace_vecMulVec, dotProduct_comm, star_sepVec_dot]

/-! ### Every perfect strategy entangles `|1⟩` -/

theorem sgn_sign (s t : ℂ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    s - Complex.I * t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp at this

theorem exists_sign {n : Type} {w z : n → ℂ} (h : w = z ∨ w = -z) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ w = s • z := by
  rcases h with h | h
  · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_smul]⟩

/-- **`Thm:no-sep-comm`, entanglement part**: every perfect orthogonality-broadcasting strategy
for the ensemble maps `|1⟩` (the paper's `|2⟩`) to a state that is not separable. -/
theorem entangled_output {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] (S : QStrategy (Fin 4) A B E (Fin 4) (Fin 2))
    (hS : S.IsPerfect sepEnsemble) :
    ¬ IsSeparable (channelOf S.iso (sepEnsemble 0 1)) := by
  intro hsep
  obtain ⟨n, G, hG, x, y, hbr⟩ := exists_product_branches S hsep
  set S' := S.withEnv hG
  have hS' : S'.IsPerfect sepEnsemble := S.withEnv_isPerfect hG hS
  have hc : invSqrtTwo ≠ 0 := by
    intro h; have := invSqrtTwo_sq; rw [h, zero_mul] at this; norm_num at this
  have hv : ∀ θ i, star (sepVec θ i) ⬝ᵥ sepVec θ i = 1 := star_sepVec_dot
  have ha : ∀ f, br (S'.iso *ᵥ ket4 1) f = prod2 (x f) (y f) := hbr
  -- the pairs `|±_{12}⟩` and `|±_{13}⟩`
  have hs2 : ∀ f, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      br (S'.iso *ᵥ ket4 2) f = s • br (S'.iso *ᵥ ket4 1) f := fun f =>
    exists_sign (branch_sign_of_perfect S' hS' (θ := 1) hc
      (by simp [sepEnsemble, sepVec, sgn]) (by simp [sepEnsemble, sepVec, sgn, sub_eq_add_neg])
      (by simpa [sepVec, sgn] using hv 1 0)
      (by simpa [sepVec, sgn, sub_eq_add_neg] using hv 1 1) ha f)
  have hs3 : ∀ f, ∃ t : ℂ, (t = 1 ∨ t = -1) ∧
      br (S'.iso *ᵥ ket4 3) f = t • br (S'.iso *ᵥ ket4 1) f := fun f =>
    exists_sign (branch_sign_of_perfect S' hS' (θ := 2) hc
      (by simp [sepEnsemble, sepVec, sgn]) (by simp [sepEnsemble, sepVec, sgn, sub_eq_add_neg])
      (by simpa [sepVec, sgn] using hv 2 0)
      (by simpa [sepVec, sgn, sub_eq_add_neg] using hv 2 1) ha f)
  -- the branches of `|±̃_{23}⟩`
  have hbr3 : ∀ (i : Fin 2) f, ∃ α : ℂ, (i = 1 → α ≠ 0) ∧
      br (S'.iso *ᵥ sepVec 3 i) f = α • br (S'.iso *ᵥ ket4 1) f := by
    intro i f
    obtain ⟨s, hs, hs'⟩ := hs2 f
    obtain ⟨t, ht, ht'⟩ := hs3 f
    refine ⟨invSqrtTwo * (s + sgn i * Complex.I * t), fun hi => ?_, ?_⟩
    · subst hi
      refine mul_ne_zero hc ?_
      have := sgn_sign s t hs ht
      simpa [sgn, sub_eq_add_neg] using this
    · simp only [sepVec, mulVec_smul, mulVec_add, br_smul, br_add, hs', ht', smul_smul, ←
        add_smul]
  -- Bob's readout of `|±̃_{23}⟩`
  set Q₀ := (S'.bob 3).effect 0
  have hkill : ∀ f, ((1 : Matrix A A ℂ) ⊗ₖ Q₀) *ᵥ br (S'.iso *ᵥ ket4 1) f = 0 := by
    intro f
    have h := bob_kernel S'.isometry (S'.bob 3) (hv 3 1) (i := 1) (hS' 3 1).2 0 (by decide) f
    obtain ⟨α, hα, hα'⟩ := hbr3 1 f
    rw [hα', mulVec_smul, smul_eq_zero] at h
    exact h.resolve_left (hα rfl)
  have h0 := (hS' 3 0).2
  simp only [QStrategy.probB, sepEnsemble] at h0
  rw [trace_bob_branches] at h0
  have hz : ∑ f, star (br (S'.iso *ᵥ sepVec 3 0) f) ⬝ᵥ
      (((1 : Matrix A A ℂ) ⊗ₖ Q₀) *ᵥ br (S'.iso *ᵥ sepVec 3 0) f) = 0 := by
    refine Finset.sum_eq_zero fun f _ => ?_
    obtain ⟨α, -, hα'⟩ := hbr3 0 f
    rw [hα', mulVec_smul, hkill, smul_zero, dotProduct_zero]
  rw [hz, Complex.zero_re] at h0
  exact zero_ne_one h0

/-- The same in the usual form of separability, `Σ_i P_i ⊗ Q_i` with positive `P_i`, `Q_i`
(`isSeparable_iff_isSeparableOp`): the output of `|1⟩` is entangled. -/
theorem entangled_output' {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] (S : QStrategy (Fin 4) A B E (Fin 4) (Fin 2))
    (hS : S.IsPerfect sepEnsemble) :
    ¬ IsSeparableOp (channelOf S.iso (sepEnsemble 0 1)) := by
  rw [← isSeparable_iff_isSeparableOp]
  exact entangled_output S hS

/-- **`Thm:no-sep-comm`, "Furthermore"**: every broadcasting map with perfect readouts sends at
least one state of the ensemble to an entangled state. -/
theorem exists_entangled_output {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] (S : QStrategy (Fin 4) A B E (Fin 4) (Fin 2))
    (hS : S.IsPerfect sepEnsemble) :
    ∃ θ i, ¬ IsSeparableOp (channelOf S.iso (sepEnsemble θ i)) :=
  ⟨0, 1, entangled_output' S hS⟩

/-! ### Perfect broadcasting -/

/-- The isometry `U : ℂ⁴ → ℂ³ ⊗ ℂ³` of the proof (trivial environment): `U|0⟩ = |00⟩`,
`U|1⟩ = (|11⟩ + |22⟩)/√2`, `U|2⟩ = (|11⟩ - |22⟩)/√2`, `U|3⟩ = (|12⟩ + |21⟩)/√2`. -/
noncomputable def sepIso : Matrix ((Fin 3 × Fin 3) × Unit) (Fin 4) ℂ :=
  of fun p k => ![!![1, 0, 0; 0, 0, 0; 0, 0, 0], invSqrtTwo • !![0, 0, 0; 0, 1, 0; 0, 0, 1],
    invSqrtTwo • !![0, 0, 0; 0, 1, 0; 0, 0, -1], invSqrtTwo • !![0, 0, 0; 0, 0, 1; 0, 1, 0]]
      k p.1.1 p.1.2

theorem sepIso_isometry : IsIsometry sepIso := by
  unfold IsIsometry
  ext k l
  have h2 := invSqrtTwo_sq
  fin_cases k <;> fin_cases l <;>
    simp [sepIso, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, conj_invSqrtTwo] <;>
    linear_combination 2 * h2

/-- The readout bases of `ℂ³`: outcome `0` is the first vector, outcome `1` the other two. -/
noncomputable def readVec : Fin 4 → Fin 3 → Fin 3 → ℂ
  | 0, 0 => ![1, 0, 0]
  | 0, 1 => ![0, 1, 0]
  | 0, 2 => ![0, 0, 1]
  | 1, 0 => ![0, 1, 0]
  | 1, 1 => ![0, 0, 1]
  | 1, 2 => ![1, 0, 0]
  | 2, 0 => invSqrtTwo • ![0, 1, 1]
  | 2, 1 => invSqrtTwo • ![0, 1, -1]
  | 2, 2 => ![1, 0, 0]
  | 3, 0 => invSqrtTwo • ![0, 1, Complex.I]
  | 3, 1 => invSqrtTwo • ![0, 1, -Complex.I]
  | 3, 2 => ![1, 0, 0]

/-- The readout effects for the pair `θ`. -/
noncomputable def readEffect (θ : Fin 4) : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => pureState (readVec θ 0)
  | 1 => pureState (readVec θ 1) + pureState (readVec θ 2)

/-- The projective readout for the pair `θ`. -/
noncomputable def readPOVM (θ : Fin 4) : FinitePOVM (Fin 3) (Fin 2) where
  effect := readEffect θ
  positive
    | 0 => posSemidef_vecMulVec_self_star _
    | 1 => (posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)
  normalized := by
    have h2 := invSqrtTwo_sq
    have hI := Complex.I_sq
    rw [Fin.sum_univ_two]
    ext a b
    fin_cases θ <;> fin_cases a <;> fin_cases b <;>
      simp [readEffect, readVec, pureState_apply, conj_invSqrtTwo] <;>
      first
        | linear_combination 2 * h2
        | linear_combination (-2) * h2
        | linear_combination 2 * h2 - invSqrtTwo ^ 2 * hI
        | linear_combination 2 * h2 + invSqrtTwo ^ 2 * hI
        | (ring_nf; simp only [Complex.I_sq, invSqrtTwo_pow_two]; ring_nf)

/-- The output of every state except `|1⟩` is a product `|r⟩|r⟩` of readout vectors. -/
theorem sepIso_mulVec (θ : Fin 4) (i : Fin 2) (h : (θ, i) ≠ (0, 1)) :
    sepIso *ᵥ sepVec θ i = prodVec (readVec θ i.castSucc) (readVec θ i.castSucc) fun _ => 1 := by
  have h2 := invSqrtTwo_sq
  have hI := Complex.I_sq
  funext ⟨⟨a, b⟩, u⟩
  fin_cases θ <;> fin_cases i <;> (try exact absurd rfl h) <;> fin_cases a <;> fin_cases b <;>
    simp [sepIso, sepVec, ket4, readVec, prodVec, sgn, mulVec, dotProduct, Fin.sum_univ_four,
      Pi.single_apply] <;>
    first
      | ring1
      | linear_combination 2 * h2
      | linear_combination (-2) * h2
      | linear_combination (-invSqrtTwo ^ 2) * hI

/-- The output of `|1⟩`: `(|11⟩ + |22⟩)/√2`. -/
theorem sepIso_mulVec_one : sepIso *ᵥ sepVec 0 1 = invSqrtTwo •
    (prodVec (readVec 0 1) (readVec 0 1) (fun _ => 1) +
      prodVec (readVec 0 2) (readVec 0 2) fun _ => 1) := by
  funext ⟨⟨a, b⟩, u⟩
  fin_cases a <;> fin_cases b <;>
    simp [sepIso, sepVec, ket4, readVec, prodVec, mulVec, dotProduct, Pi.single_apply]

theorem readVec_dot (θ : Fin 4) (i : Fin 2) :
    star (readVec θ i.castSucc) ⬝ᵥ readVec θ i.castSucc = 1 ∧
      star (readVec θ i.castSucc) ⬝ᵥ (readEffect θ i *ᵥ readVec θ i.castSucc) = 1 := by
  have h2 := invSqrtTwo_sq
  have hI := Complex.I_sq
  have h4 : invSqrtTwo ^ 4 = 1 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, invSqrtTwo_pow_two]; norm_num
  fin_cases θ <;> fin_cases i <;>
    simp [readVec, readEffect, pureState_mulVec, dotProduct, Fin.sum_univ_three,
      conj_invSqrtTwo, add_mulVec] <;>
    refine ⟨?_, ?_⟩ <;>
    first
      | (ring_nf; simp only [Complex.I_sq, invSqrtTwo_pow_two, h4, Complex.I_pow_four]; ring_nf)

/-- On `|1⟩` (`θ = 0`), outcome `1` of both readouts acts as the identity on the output. -/
theorem readEffect_mulVec_one (j : Fin 3) (hj : j ≠ 0) :
    readEffect 0 1 *ᵥ readVec 0 j = readVec 0 j := by
  funext a
  fin_cases j
  · exact absurd rfl hj
  all_goals fin_cases a <;> simp [readEffect, readVec, pureState_mulVec, dotProduct,
    Fin.sum_univ_three, add_mulVec]

/-- The broadcasting strategy: apply `U`, then both recipients measure in the basis `θ`. -/
noncomputable def sepStrategy : QStrategy (Fin 4) (Fin 3) (Fin 3) Unit (Fin 4) (Fin 2) where
  iso := sepIso
  isometry := sepIso_isometry
  alice := readPOVM
  bob := readPOVM

theorem sepStrategy_isPerfect : sepStrategy.IsPerfect sepEnsemble := by
  intro θ i
  have hu : star (fun _ : Unit => (1 : ℂ)) ⬝ᵥ (fun _ : Unit => (1 : ℂ)) = 1 := by
    simp [dotProduct]
  have hone : star (sepIso *ᵥ sepVec 0 1) ⬝ᵥ (sepIso *ᵥ sepVec 0 1) = 1 := by
    rw [star_mulVec_dot_of_isometry sepIso_isometry, star_sepVec_dot]
  by_cases h : (θ, i) = (0, 1)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
    constructor
    · show (trace (readEffect 0 1 *
        ptraceB _ _ (channelOf sepIso (pureState (sepVec 0 1))))).re = 1
      rw [trace_mul_ptraceB_channelOf, trace_mul_pureState_eq, ← mulVec_mulVec,
        ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
      rw [sepIso_mulVec_one, mulVec_smul, mulVec_add, kron_mulVec_prodVec,
        kron_mulVec_prodVec, readEffect_mulVec_one 1 (by decide),
        readEffect_mulVec_one 2 (by decide)]
      simp only [one_mulVec]
      rw [← sepIso_mulVec_one, hone, Complex.one_re]
    · show (trace (readEffect 0 1 *
        ptraceA _ _ (channelOf sepIso (pureState (sepVec 0 1))))).re = 1
      rw [trace_mul_ptraceA_channelOf, trace_mul_pureState_eq, ← mulVec_mulVec,
        ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
      rw [sepIso_mulVec_one, mulVec_smul, mulVec_add, kron_mulVec_prodVec,
        kron_mulVec_prodVec, readEffect_mulVec_one 1 (by decide),
        readEffect_mulVec_one 2 (by decide)]
      simp only [one_mulVec]
      rw [← sepIso_mulVec_one, hone, Complex.one_re]
  · obtain ⟨hn, hp⟩ := readVec_dot θ i
    constructor
    · show (trace (readEffect θ i *
        ptraceB _ _ (channelOf sepIso (pureState (sepVec θ i))))).re = 1
      rw [trace_mul_ptraceB_channelOf_prod _ _ (sepIso_mulVec θ i h), hp, hn, hu]
      norm_num
    · show (trace (readEffect θ i *
        ptraceA _ _ (channelOf sepIso (pureState (sepVec θ i))))).re = 1
      rw [trace_mul_ptraceA_channelOf_prod _ _ (sepIso_mulVec θ i h), hp, hn, hu]
      norm_num

/-- **`Thm:no-sep-comm`, `P_bc(S_Θ) = 1`**: the ensemble admits perfect orthogonality
broadcasting. -/
theorem sep_broadcastable : Broadcastable sepEnsemble :=
  ⟨Fin 3, Fin 3, Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, sepStrategy, sepStrategy_isPerfect⟩

/-- **`Thm:no-sep-comm`**: the ensemble admits perfect orthogonality broadcasting, and every
perfect broadcasting strategy maps `|1⟩` (the paper's `|2⟩`) to an entangled state. -/
theorem no_sep_comm :
    Broadcastable sepEnsemble ∧
      ∀ (A B E : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
        [DecidableEq E] (S : QStrategy (Fin 4) A B E (Fin 4) (Fin 2)),
        S.IsPerfect sepEnsemble → ¬ IsSeparableOp (channelOf S.iso (sepEnsemble 0 1)) :=
  ⟨sep_broadcastable, fun _ _ _ _ _ _ _ _ _ S hS => entangled_output' S hS⟩

/-- **`Thm:no-sep-comm`, `P_bc(S_Θ) = 1`** as a value, for every normalized prior. -/
theorem sep_bcValue_eq_one {p : Fin 4 → Fin 2 → ℝ} (hp0 : ∀ θ i, 0 ≤ p θ i)
    (hp1 : ∑ θ, ∑ i, p θ i = 1) : bcValue p sepEnsemble = 1 :=
  bcValue_eq_one hp0 hp1 sepEnsemble_isDensity sep_broadcastable

end NLQC.Papers.GeorgeOrthogonalityBroadcasting
