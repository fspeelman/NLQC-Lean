module

public import NLQC.Papers.GeorgeOrthogonalityBroadcasting.MoEExample

@[expose] public section

/-!
# The QPV-to-MoE reduction
-/

namespace NLQC.Papers.GeorgeOrthogonalityBroadcasting

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core NLQC.Core.Broadcast
  NLQC.Core.MoE
open scoped ComplexOrder Kronecker

variable {ι A B E Θ : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B] [Fintype E]

/-- The QPV states `U_θ|x⟩⟨x|U_θ†`. -/
def qpvStates (U : Θ → Matrix ι ι ℂ) (θ : Θ) (x : ι) : Matrix ι ι ℂ :=
  pureState fun i => U θ i x

/-- The probability that both provers output `x` on `U_θ|x⟩`. -/
noncomputable def probJoint (S : QStrategy ι A B E Θ ι) (U : Θ → Matrix ι ι ℂ)
    (θ : Θ) (x : ι) : ℝ :=
  (trace (((S.alice θ).effect x ⊗ₖ (S.bob θ).effect x) * channelOf S.iso (qpvStates U θ x))).re

/-- **The success probability of a QPV attack**, `θ` and `x` uniform. -/
noncomputable def qpvValue [Fintype Θ] (S : QStrategy ι A B E Θ ι) (U : Θ → Matrix ι ι ℂ) : ℝ :=
  (∑ θ, ∑ x, probJoint S U θ x) / (Fintype.card Θ * Fintype.card ι)

/-- Alice's measurement in the MoE game: `F^θ_x = |ū⟩⟨ū|`, `u = U_θ|x⟩`. -/
noncomputable def moePOVM (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) : FinitePOVM ι ι where
  effect x := pureState (star fun i => U i x)
  positive x := by
    rw [pureState]
    exact posSemidef_vecMulVec_self_star _
  normalized := by
    have h := mem_unitaryGroup_iff.mp hU
    ext i j
    have hji := congrFun (congrFun h j) i
    simp only [Matrix.mul_apply, star_apply] at hji
    rw [Matrix.sum_apply]
    simp only [pureState_apply, Pi.star_apply, star_star]
    calc ∑ c, star (U i c) * U j c = ∑ c, U j c * star (U i c) :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = (1 : Matrix ι ι ℂ) j i := hji
      _ = (1 : Matrix ι ι ℂ) i j := by simp only [Matrix.one_apply, eq_comm]

/-- The MoE game of the reduction: `F^θ_x = Ū_θ|x⟩⟨x|U_θᵀ`. -/
noncomputable def moeGameOf (U : Θ → Matrix ι ι ℂ) (hU : ∀ θ, U θ ∈ unitaryGroup ι ℂ) :
    MoEGame ι Θ ι where
  povm θ := moePOVM (U θ) (hU θ)

/-- The MoE state `(1 ⊗ V)|Ω⟩/√d`, as a matrix whose columns are indexed by the environment of
the broadcasting isometry `V`: the state is `K K†`. -/
noncomputable def moeKet (S : QStrategy ι A B E Θ ι) : Matrix ((ι × A) × B) E ℂ :=
  of fun p e => S.iso ((p.1.2, p.2), e) p.1.1 * ((Real.sqrt (Fintype.card ι))⁻¹ : ℝ)

/-- `|ū⟩ ⊗ 1`, regrouped. -/
def barKet (u : ι → ℂ) : Matrix ((ι × A) × B) (A × B) ℂ :=
  of fun p q => if p.1.2 = q.1 ∧ p.2 = q.2 then star (u p.1.1) else 0

omit [Fintype ι] [DecidableEq ι] in
theorem barKet_kron (u : ι → ℂ) (P : Matrix A A ℂ) (Q : Matrix B B ℂ) :
    pureState (star u) ⊗ₖ P ⊗ₖ Q = barKet u * (P ⊗ₖ Q) * (barKet u)ᴴ := by
  ext ⟨⟨i, a⟩, b⟩ ⟨⟨i', a'⟩, b'⟩
  simp [barKet, Matrix.mul_apply, Fintype.sum_prod_type, apply_ite star, ite_and]
  ring

/-- The output vector `V|u⟩` as a matrix with the environment as columns. -/
def envMat (S : QStrategy ι A B E Θ ι) (u : ι → ℂ) : Matrix (A × B) E ℂ :=
  of fun q e => (S.iso *ᵥ u) (q, e)

theorem ptraceB_pureState_eq (S : QStrategy ι A B E Θ ι) (u : ι → ℂ) :
    ptraceB (A × B) E (pureState (S.iso *ᵥ u)) = envMat S u * (envMat S u)ᴴ := by
  ext q q'
  simp [ptraceB_apply, pureState_apply, envMat, Matrix.mul_apply]

theorem barKet_mul_moeKet (S : QStrategy ι A B E Θ ι) (u : ι → ℂ) :
    (barKet u)ᴴ * moeKet S =
      ((Real.sqrt (Fintype.card ι))⁻¹ : ℂ) • envMat S u := by
  ext ⟨a, b⟩ e
  simp [barKet, moeKet, envMat, Matrix.mul_apply, Fintype.sum_prod_type, apply_ite star, ite_and,
    mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The key identity**: `Tr[(|ū⟩⟨ū| ⊗ P ⊗ Q) (1 ⊗ 𝓔)(|Ψ⁺⟩⟨Ψ⁺|)] = Tr[(P ⊗ Q) 𝓔(|u⟩⟨u|)] / d`
(the transpose trick). -/
theorem trace_moeState (S : QStrategy ι A B E Θ ι) (u : ι → ℂ) (P : Matrix A A ℂ)
    (Q : Matrix B B ℂ) :
    trace ((pureState (star u) ⊗ₖ P ⊗ₖ Q) * (moeKet S * (moeKet S)ᴴ)) =
      trace ((P ⊗ₖ Q) * channelOf S.iso (pureState u)) / Fintype.card ι := by
  rw [channelOf_pureState, ptraceB_pureState_eq, barKet_kron]
  set R := barKet (A := A) (B := B) u
  set K := moeKet S
  have e : trace (R * (P ⊗ₖ Q) * Rᴴ * (K * Kᴴ)) =
      trace ((P ⊗ₖ Q) * ((Rᴴ * K) * (Rᴴ * K)ᴴ)) := by
    rw [show R * (P ⊗ₖ Q) * Rᴴ * (K * Kᴴ) = R * ((P ⊗ₖ Q) * Rᴴ * K * Kᴴ) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e, barKet_mul_moeKet, conjTranspose_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hs : star ((Real.sqrt (Fintype.card ι))⁻¹ : ℂ) * ((Real.sqrt (Fintype.card ι))⁻¹ : ℂ) =
      ((Fintype.card ι : ℂ))⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt hd]
    push_cast
    rfl
  rw [← mul_assoc, hs, div_eq_inv_mul]

theorem trace_moeKet [Nonempty ι] (S : QStrategy ι A B E Θ ι) :
    trace (moeKet S * (moeKet S)ᴴ) = 1 := by
  have hiso := S.isometry
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have key : ∀ i : ι, ∑ q : (A × B) × E, S.iso q i * star (S.iso q i) = 1 := fun i => by
    have := congrFun (congrFun hiso i) i
    simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have key' : ∀ i : ι, ∑ a : A, ∑ b : B, ∑ e : E,
      S.iso ((a, b), e) i * (starRingEnd ℂ) (S.iso ((a, b), e) i) = 1 := fun i => by
    rw [← key i]
    simp only [Fintype.sum_prod_type, Complex.star_def]
  have hc : ((Real.sqrt (Fintype.card ι))⁻¹ : ℂ) * ((Real.sqrt (Fintype.card ι))⁻¹ : ℂ) =
      ((Fintype.card ι : ℂ))⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, moeKet, of_apply,
    Fintype.sum_prod_type, star_mul', Complex.star_def, Complex.ofReal_inv, map_inv₀,
    Complex.conj_ofReal]
  calc _ = ∑ i : ι, (∑ a : A, ∑ b : B, ∑ e : E,
        S.iso ((a, b), e) i * (starRingEnd ℂ) (S.iso ((a, b), e) i)) *
          ((Fintype.card ι : ℂ))⁻¹ := by
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
        rw [← hc]
        ring
    _ = 1 := by
        simp only [key', one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ (by exact_mod_cast hd)

/-- **The MoE strategy of an attack**: the state `(1 ⊗ 𝓔)(|Ψ⁺⟩⟨Ψ⁺|)`, Bob and Charlie measuring
as the two provers. -/
noncomputable def moeStrategyOf [Nonempty ι] (S : QStrategy ι A B E Θ ι) :
    MoEStrategy ι A B Θ ι where
  state := moeKet S * (moeKet S)ᴴ
  state_psd := posSemidef_self_mul_conjTranspose _
  state_trace := trace_moeKet S
  bob := S.alice
  charlie := S.bob

/-- **The QPV-to-MoE reduction**: the success probability of an attack on the QPV protocol
`{θ, U_θ|x⟩}` equals the winning probability of the corresponding MoE strategy. -/
theorem qpvValue_eq_pwin [Nonempty ι] [Fintype Θ] (S : QStrategy ι A B E Θ ι)
    (U : Θ → Matrix ι ι ℂ) (hU : ∀ θ, U θ ∈ unitaryGroup ι ℂ) :
    qpvValue S U = (moeStrategyOf S).pwin (moeGameOf U hU) := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h : ∀ θ, (trace ((moeStrategyOf S).winOp (moeGameOf U hU) θ *
      (moeStrategyOf S).state)).re = (∑ x, probJoint S U θ x) / Fintype.card ι := fun θ => by
    simp only [MoEStrategy.winOp, moeGameOf, moePOVM, moeStrategyOf, Finset.sum_mul,
      trace_sum, Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [trace_moeState, Complex.div_natCast_re]
    rfl
  simp only [MoEStrategy.pwin, h, qpvValue, ← Finset.sum_div, div_div, mul_comm]

/-- **MoE bounds bound QPV attacks**: the operator-norm bound. -/
theorem qpvValue_le_opNorm [Nonempty ι] [Fintype Θ] (S : QStrategy ι A B E Θ ι)
    (U : Θ → Matrix ι ι ℂ) (hU : ∀ θ, U θ ∈ unitaryGroup ι ℂ) :
    qpvValue S U ≤ opNorm (∑ θ, (moeStrategyOf S).winOp (moeGameOf U hU) θ) /
      Fintype.card Θ := by
  rw [qpvValue_eq_pwin S U hU]
  exact MoEStrategy.pwin_le_opNorm _ _

/-- **MoE bounds bound QPV attacks**: Tomamichel–Fehr–Kaniewski–Wehner's bound
(`lem:MoE-op-norm`). -/
theorem qpvValue_le_latin [Nonempty ι] [Fintype Θ] [DecidableEq Θ] (S : QStrategy ι A B E Θ ι)
    (U : Θ → Matrix ι ι ℂ) (hU : ∀ θ, U θ ∈ unitaryGroup ι ℂ) (π : Θ → Equiv.Perm Θ)
    (hπ : ∀ θ, Function.Injective fun k => π k θ) (c : Θ → ℝ)
    (hc : ∀ k θ, opNorm (msqrt ((moeStrategyOf S).winOp (moeGameOf U hU) θ) *
      msqrt ((moeStrategyOf S).winOp (moeGameOf U hU) (π k θ))) ≤ c k) :
    qpvValue S U ≤ (∑ k, c k) / Fintype.card Θ := by
  rw [qpvValue_eq_pwin S U hU]
  exact MoEStrategy.pwin_le_latin _ _ π hπ c hc

end NLQC.Papers.GeorgeOrthogonalityBroadcasting
