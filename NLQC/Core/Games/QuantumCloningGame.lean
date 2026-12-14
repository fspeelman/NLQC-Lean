module

public import NLQC.Core.Games.DecoderScore
public import NLQC.Core.Protocols.PureFidelity

@[expose] public section

/-!
# The two-party quantum cloning game
-/

namespace NLQC.Core.CloningGame

open Matrix NLQC NLQC.Math NLQC.Core.DecoderScore
open scoped ComplexOrder MatrixOrder Kronecker

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-! ### The two target projectors -/

section Projectors

variable (Q) in
/-- `Π_A = Φ⁺_{A'R} ⊗ 1_{B'}` on `(A' × B') × R`. -/
noncomputable def projA : Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ :=
  of fun p q => if p.1.2 = q.1.2 ∧ p.1.1 = p.2 ∧ q.1.1 = q.2 then (Fintype.card Q : ℂ)⁻¹ else 0

variable (Q) in
/-- `Π_B = Φ⁺_{B'R} ⊗ 1_{A'}` on `(A' × B') × R`. -/
noncomputable def projB : Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ :=
  of fun p q => if p.1.1 = q.1.1 ∧ p.1.2 = p.2 ∧ q.1.2 = q.2 then (Fintype.card Q : ℂ)⁻¹ else 0

variable (Q) in
/-- The target projector for `x`: Alice's (`false`) or Bob's (`true`). -/
noncomputable def targetProj : Bool → Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ
  | false => projA Q
  | true => projB Q

@[simp] theorem targetProj_false : targetProj Q false = projA Q := rfl

@[simp] theorem targetProj_true : targetProj Q true = projB Q := rfl

theorem projA_isHermitian : (projA Q).IsHermitian := by
  ext ⟨⟨a, b⟩, r⟩ ⟨⟨a', b'⟩, r'⟩
  simp only [projA, conjTranspose_apply, of_apply]
  split_ifs <;> simp_all [eq_comm]

theorem projB_isHermitian : (projB Q).IsHermitian := by
  ext ⟨⟨a, b⟩, r⟩ ⟨⟨a', b'⟩, r'⟩
  simp only [projB, conjTranspose_apply, of_apply]
  split_ifs <;> simp_all [eq_comm]

theorem projA_mul_self [Nonempty Q] : projA Q * projA Q = projA Q := by
  ext ⟨⟨a, b⟩, r⟩ ⟨⟨a', b'⟩, r'⟩
  simp only [projA, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, ite_and, ite_mul, mul_ite,
    zero_mul, mul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  split_ifs <;> simp_all

theorem projB_mul_self [Nonempty Q] : projB Q * projB Q = projB Q := by
  ext ⟨⟨a, b⟩, r⟩ ⟨⟨a', b'⟩, r'⟩
  simp only [projB, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, ite_and, ite_mul, mul_ite,
    zero_mul, mul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  split_ifs <;> simp_all

theorem isEffect_projA [Nonempty Q] : IsEffect (projA Q) :=
  isEffect_of_projection projA_isHermitian projA_mul_self

theorem isEffect_projB [Nonempty Q] : IsEffect (projB Q) :=
  isEffect_of_projection projB_isHermitian projB_mul_self

theorem isEffect_targetProj [Nonempty Q] (x : Bool) : IsEffect (targetProj Q x) := by
  cases x
  · exact isEffect_projA
  · exact isEffect_projB

/-- `Π_A Π_B = d⁻² |Φ⁺⟩_{A'R} ⟨Φ⁺|_{B'R} ⊗ |·⟩_{B'}⟨·|_{A'}`. -/
theorem projA_mul_projB : projA Q * projB Q = of fun p q =>
    if p.1.1 = p.2 ∧ p.1.2 = q.1.1 ∧ q.1.2 = q.2 then ((Fintype.card Q : ℂ) ^ 2)⁻¹ else 0 := by
  ext ⟨⟨a, b⟩, r⟩ ⟨⟨a', b'⟩, r'⟩
  simp only [projA, projB, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, ite_and, ite_mul,
    mul_ite, zero_mul, mul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  split_ifs <;> simp_all [sq]

theorem projB_mul_projA : projB Q * projA Q = of fun p q =>
    if p.1.2 = p.2 ∧ p.1.1 = q.1.2 ∧ q.1.1 = q.2 then ((Fintype.card Q : ℂ) ^ 2)⁻¹ else 0 := by
  ext ⟨⟨a, b⟩, r⟩ ⟨⟨a', b'⟩, r'⟩
  simp only [projA, projB, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, ite_and, ite_mul,
    mul_ite, zero_mul, mul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  split_ifs <;> simp_all [sq]

/-- `(Π_A Π_B)† (Π_A Π_B) = Π_B Π_A Π_B = d⁻² Π_B`. -/
theorem gram_projA_mul_projB [Nonempty Q] :
    (projA Q * projB Q)ᴴ * (projA Q * projB Q) = ((Fintype.card Q : ℝ)⁻¹ ^ 2) • projB Q := by
  rw [projA_mul_projB]
  ext ⟨⟨a, b⟩, r⟩ ⟨⟨a', b'⟩, r'⟩
  have hd : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : (Fintype.card Q : ℂ) * (((Fintype.card Q : ℂ) ^ 2)⁻¹ * ((Fintype.card Q : ℂ) ^ 2)⁻¹)
      = ((Fintype.card Q : ℂ) ^ 2)⁻¹ * (Fintype.card Q : ℂ)⁻¹ := by
    field_simp
  simp only [projB, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
    ite_and, mul_ite, mul_zero, Matrix.smul_apply]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', apply_ite star, key]
  split_ifs <;> simp_all

/-- `(Π_B Π_A)† (Π_B Π_A) = Π_A Π_B Π_A = d⁻² Π_A`. -/
theorem gram_projB_mul_projA [Nonempty Q] :
    (projB Q * projA Q)ᴴ * (projB Q * projA Q) = ((Fintype.card Q : ℝ)⁻¹ ^ 2) • projA Q := by
  rw [projB_mul_projA]
  ext ⟨⟨a, b⟩, r⟩ ⟨⟨a', b'⟩, r'⟩
  have hd : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : (Fintype.card Q : ℂ) * (((Fintype.card Q : ℂ) ^ 2)⁻¹ * ((Fintype.card Q : ℂ) ^ 2)⁻¹)
      = ((Fintype.card Q : ℂ) ^ 2)⁻¹ * (Fintype.card Q : ℂ)⁻¹ := by
    field_simp
  simp only [projA, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
    ite_and, mul_ite, mul_zero, Matrix.smul_apply]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', apply_ite star, key]
  split_ifs <;> simp_all

theorem opNorm_le_inv_of_gram [Nonempty Q] {X P : Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ}
    (hP : IsEffect P) (h : Xᴴ * X = ((Fintype.card Q : ℝ)⁻¹ ^ 2) • P) :
    opNorm X ≤ (Fintype.card Q : ℝ)⁻¹ := by
  refine NLQC.Core.opNorm_le_of_conjTranspose_mul_self_le X (by positivity) ?_
  rw [h, ← smul_sub]
  exact hP.2.smul (by positivity)

/-- `‖Π_A Π_B‖ ≤ 1/d`. -/
theorem opNorm_projA_mul_projB_le [Nonempty Q] :
    opNorm (projA Q * projB Q) ≤ (Fintype.card Q : ℝ)⁻¹ :=
  opNorm_le_inv_of_gram isEffect_projB gram_projA_mul_projB

/-- `‖Π_B Π_A‖ ≤ 1/d`. -/
theorem opNorm_projB_mul_projA_le [Nonempty Q] :
    opNorm (projB Q * projA Q) ≤ (Fintype.card Q : ℝ)⁻¹ :=
  opNorm_le_inv_of_gram isEffect_projA gram_projB_mul_projA

/-- **The cloning operator norm** (`thm:bound_k_parties` for `k = 2`, upper half):
`‖Φ⁺_{A'R} ⊗ 1 + Φ⁺_{B'R} ⊗ 1‖ ≤ 1 + 1/d`, by Tomamichel's lemma with the two permutations of
`{A, B}` (`NLQC.Core.MoE.opNorm_sum_le_of_latin`). -/
theorem opNorm_projA_add_projB_le [Nonempty Q] :
    opNorm (projA Q + projB Q) ≤ 1 + (Fintype.card Q : ℝ)⁻¹ := by
  have hsum : projA Q + projB Q = ∑ x, targetProj Q x := by
    rw [Fintype.sum_bool, targetProj_true, targetProj_false, add_comm]
  have hsq : ∀ x, msqrt (targetProj Q x) = targetProj Q x := fun x => by
    cases x
    · exact msqrt_eq_self_of_idempotent isEffect_projA.1 projA_mul_self
    · exact msqrt_eq_self_of_idempotent isEffect_projB.1 projB_mul_self
  let π : Bool → Equiv.Perm Bool := fun k => if k then Equiv.swap false true else 1
  have hπ : ∀ i, Function.Injective fun k => π k i := fun i k k' => by
    cases k <;> cases k' <;> cases i <;> simp [π]
  let c : Bool → ℝ := fun k => if k then (Fintype.card Q : ℝ)⁻¹ else 1
  have hc : ∀ k i, opNorm (msqrt (targetProj Q i) * msqrt (targetProj Q (π k i))) ≤ c k := by
    intro k i
    rw [hsq, hsq]
    cases k <;> cases i
    · simpa [π, c, projA_mul_self] using isEffect_projA.opNorm_le_one
    · simpa [π, c, projB_mul_self] using isEffect_projB.opNorm_le_one
    · simpa [π, c] using opNorm_projA_mul_projB_le
    · simpa [π, c] using opNorm_projB_mul_projA_le
  have h := MoE.opNorm_sum_le_of_latin (targetProj Q) (fun x => (isEffect_targetProj x).1) π hπ c
    hc
  rw [Fintype.sum_bool] at h
  rw [hsum]
  simpa [c, add_comm] using h

/-- `Tr[Π_A ((P ⊗ M) ⊗ Z)] = Tr M · d⁻¹ Σ_{s,t} P_{ts} Z_{ts}`. -/
theorem trace_projA_mul_kronecker (P M Z : Matrix Q Q ℂ) :
    trace (projA Q * ((P ⊗ₖ M) ⊗ₖ Z)) =
      trace M * ((Fintype.card Q : ℂ)⁻¹ * ∑ s, ∑ t, P t s * Z t s) := by
  simp only [projA, trace, diag, Matrix.mul_apply, of_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, ite_and, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `Tr[Π_B ((P ⊗ M) ⊗ Z)] = Tr P · d⁻¹ Σ_{s,t} M_{ts} Z_{ts}`. -/
theorem trace_projB_mul_kronecker (P M Z : Matrix Q Q ℂ) :
    trace (projB Q * ((P ⊗ₖ M) ⊗ₖ Z)) =
      trace P * ((Fintype.card Q : ℂ)⁻¹ * ∑ s, ∑ t, M t s * Z t s) := by
  simp only [projB, trace, diag, Matrix.mul_apply, of_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, ite_and, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Projectors

/-! ### The game for fixed recovery channels -/

section Game

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Success on target `x`** (`def:kpartyQCG`, `k = 2`): Alice and Bob apply the recovery
channels `𝒜 : A → R` and `ℬ : B → R` to the pre-decoding state `ρ` on `(A × B) × R`, and the
referee projects onto `Φ⁺` with Alice's output (`x = false`) or Bob's (`x = true`). -/
noncomputable def success (ρ : Matrix ((A × B) × Q) ((A × B) × Q) ℂ)
    (𝒜 : Matrix A A ℂ →ₗ[ℂ] Matrix Q Q ℂ) (ℬ : Matrix B B ℂ →ₗ[ℂ] Matrix Q Q ℂ) (x : Bool) : ℝ :=
  effectScore (targetProj Q x) (kronMap (kronMap 𝒜 ℬ) LinearMap.id ρ)

/-- The linear functional `ρ ↦ Tr[Π_x (𝒜 ⊗ ℬ ⊗ id)(ρ)]`. -/
noncomputable def successFunctional (𝒜 : Matrix A A ℂ →ₗ[ℂ] Matrix Q Q ℂ)
    (ℬ : Matrix B B ℂ →ₗ[ℂ] Matrix Q Q ℂ) (x : Bool) :
    Matrix ((A × B) × Q) ((A × B) × Q) ℂ →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap _ ℂ ℂ) ∘ₗ (LinearMap.mulLeft ℂ (targetProj Q x)) ∘ₗ
    kronMap (kronMap 𝒜 ℬ) LinearMap.id

theorem success_eq_re_functional (ρ : Matrix ((A × B) × Q) ((A × B) × Q) ℂ)
    (𝒜 : Matrix A A ℂ →ₗ[ℂ] Matrix Q Q ℂ) (ℬ : Matrix B B ℂ →ₗ[ℂ] Matrix Q Q ℂ) (x : Bool) :
    success ρ 𝒜 ℬ x = (successFunctional 𝒜 ℬ x ρ).re := rfl

/-- **Alice's success ignores Bob's channel**: only the trace of Bob's output enters. -/
theorem success_false_congr (ρ : Matrix ((A × B) × Q) ((A × B) × Q) ℂ)
    (𝒜 : Matrix A A ℂ →ₗ[ℂ] Matrix Q Q ℂ) {ℬ ℬ' : Matrix B B ℂ →ₗ[ℂ] Matrix Q Q ℂ}
    (hℬ : ∀ X, trace (ℬ X) = trace X) (hℬ' : ∀ X, trace (ℬ' X) = trace X) :
    success ρ 𝒜 ℬ false = success ρ 𝒜 ℬ' false := by
  have h : successFunctional 𝒜 ℬ false = successFunctional 𝒜 ℬ' false :=
    linearMap_ext_kronecker₃ fun X Y Z => by
      simp only [successFunctional, LinearMap.comp_apply, kronMap_kronecker, LinearMap.id_apply,
        LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply, targetProj_false,
        trace_projA_mul_kronecker, hℬ, hℬ']
  rw [success_eq_re_functional, success_eq_re_functional, h]

/-- **Bob's success ignores Alice's channel**. -/
theorem success_true_congr (ρ : Matrix ((A × B) × Q) ((A × B) × Q) ℂ)
    {𝒜 𝒜' : Matrix A A ℂ →ₗ[ℂ] Matrix Q Q ℂ} (ℬ : Matrix B B ℂ →ₗ[ℂ] Matrix Q Q ℂ)
    (h𝒜 : ∀ X, trace (𝒜 X) = trace X) (h𝒜' : ∀ X, trace (𝒜' X) = trace X) :
    success ρ 𝒜 ℬ true = success ρ 𝒜' ℬ true := by
  have h : successFunctional 𝒜 ℬ true = successFunctional 𝒜' ℬ true :=
    linearMap_ext_kronecker₃ fun X Y Z => by
      simp only [successFunctional, LinearMap.comp_apply, kronMap_kronecker, LinearMap.id_apply,
        LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply, targetProj_true,
        trace_projB_mul_kronecker, h𝒜, h𝒜']
  rw [success_eq_re_functional, success_eq_re_functional, h]

theorem isChannel_recovery {𝒜 : Matrix A A ℂ →ₗ[ℂ] Matrix Q Q ℂ}
    {ℬ : Matrix B B ℂ →ₗ[ℂ] Matrix Q Q ℂ} (h𝒜 : IsChannel 𝒜) (hℬ : IsChannel ℬ) :
    IsChannel (kronMap (kronMap 𝒜 ℬ) (LinearMap.id : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ)) :=
  (h𝒜.kronMap hℬ).kronMap isChannel_id

/-- **The two-party cloning bound** (`thm:bound_k_parties` with `thm:w_k_parties_EPR`,
`k = 2`): for every state on `(A × B) × R` and all recovery channels (`𝒜₀, ℬ₀` on target
Alice, `𝒜₁, ℬ₁` on target Bob), the two Bell-test successes sum to at most `1 + 1/d`. The
channels `𝒜₀` and `ℬ₁` act on different laboratories and are absorbed into one state. -/
theorem success_add_success_le [Nonempty Q] {ρ : Matrix ((A × B) × Q) ((A × B) × Q) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) {𝒜₀ 𝒜₁ : Matrix A A ℂ →ₗ[ℂ] Matrix Q Q ℂ}
    {ℬ₀ ℬ₁ : Matrix B B ℂ →ₗ[ℂ] Matrix Q Q ℂ} (h𝒜₀ : IsChannel 𝒜₀) (h𝒜₁ : IsChannel 𝒜₁)
    (hℬ₀ : IsChannel ℬ₀) (hℬ₁ : IsChannel ℬ₁) :
    success ρ 𝒜₀ ℬ₀ false + success ρ 𝒜₁ ℬ₁ true ≤ 1 + (Fintype.card Q : ℝ)⁻¹ := by
  rw [success_false_congr ρ 𝒜₀ hℬ₀.trace_eq hℬ₁.trace_eq,
    success_true_congr ρ ℬ₁ h𝒜₁.trace_eq h𝒜₀.trace_eq]
  have hΦ := isChannel_recovery (Q := Q) h𝒜₀ hℬ₁
  set ω := kronMap (kronMap 𝒜₀ ℬ₁) (LinearMap.id : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ) ρ
  have hω : ω.PosSemidef := hΦ.posSemidef hρ
  have hω1 : trace ω = 1 := by rw [hΦ.trace_eq, hρ1]
  have h := MoE.re_trace_mul_le_opNorm (projA Q + projB Q) hω hω1
  rw [Matrix.add_mul, trace_add, Complex.add_re] at h
  exact h.trans opNorm_projA_add_projB_le

end Game

/-! ### Optimal states and the symmetric cloner -/

section Optimal

/-- `√d (|Φ⁺⟩_{A'R} |s⟩_{B'} + |s⟩_{A'} |Φ⁺⟩_{B'R})`, the unnormalized optimal vector of
`eq:optimal_strategy` (`k = 2`). -/
def cloneVec (s : Q) : (Q × Q) × Q → ℂ := fun p =>
  (if p.1.1 = p.2 ∧ p.1.2 = s then 1 else 0) + (if p.1.1 = s ∧ p.1.2 = p.2 then 1 else 0)

theorem dotProduct_cloneVec_self (s : Q) :
    star (cloneVec s) ⬝ᵥ cloneVec s = 2 * ((Fintype.card Q : ℂ) + 1) := by
  simp only [cloneVec, dotProduct, Pi.star_apply, Fintype.sum_prod_type, ite_and, star_add,
    apply_ite star, star_one, star_zero, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm (a := s)]
  simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
  ring

theorem projA_mulVec_cloneVec [Nonempty Q] (s : Q) :
    projA Q *ᵥ cloneVec s = fun p =>
      (1 + (Fintype.card Q : ℂ)⁻¹) * (if p.1.1 = p.2 ∧ p.1.2 = s then 1 else 0) := by
  have hd : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext ⟨⟨a, b⟩, r⟩
  simp only [projA, cloneVec, mulVec, dotProduct, of_apply, Fintype.sum_prod_type, ite_and,
    mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm (a := s)]
  split_ifs <;> simp_all

theorem projB_mulVec_cloneVec [Nonempty Q] (s : Q) :
    projB Q *ᵥ cloneVec s = fun p =>
      (1 + (Fintype.card Q : ℂ)⁻¹) * (if p.1.1 = s ∧ p.1.2 = p.2 then 1 else 0) := by
  have hd : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext ⟨⟨a, b⟩, r⟩
  simp only [projB, cloneVec, mulVec, dotProduct, of_apply, Fintype.sum_prod_type, ite_and,
    mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm (a := s)]
  split_ifs <;> simp_all [add_comm]

theorem dotProduct_targetProj_cloneVec [Nonempty Q] (x : Bool) (s : Q) :
    star (cloneVec s) ⬝ᵥ (targetProj Q x *ᵥ cloneVec s) =
      (1 + (Fintype.card Q : ℂ)⁻¹) * ((Fintype.card Q : ℂ) + 1) := by
  have hd : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  cases x
  · rw [targetProj_false, projA_mulVec_cloneVec]
    simp only [cloneVec, dotProduct, Pi.star_apply, Fintype.sum_prod_type, ite_and, star_add,
      apply_ite star, star_one, star_zero, add_mul, mul_ite, ite_mul, mul_one, one_mul,
      mul_zero, zero_mul]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm (a := s)]
    simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
    field_simp
  · rw [targetProj_true, projB_mulVec_cloneVec]
    simp only [cloneVec, dotProduct, Pi.star_apply, Fintype.sum_prod_type, ite_and, star_add,
      apply_ite star, star_one, star_zero, add_mul, mul_ite, ite_mul, mul_one, one_mul,
      mul_zero, zero_mul]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm (a := s)]
    simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
    field_simp
    ring

variable (Q) in
/-- The normalization `(2(d + 1))^{-1/2}` of `cloneVec`. -/
noncomputable def cloneCoeff : ℝ :=
  (√(2 * ((Fintype.card Q : ℝ) + 1)))⁻¹

omit [DecidableEq Q] in
theorem cloneCoeff_mul_self :
    (cloneCoeff Q : ℂ) * cloneCoeff Q = (2 * ((Fintype.card Q : ℂ) + 1))⁻¹ := by
  rw [← Complex.ofReal_mul, cloneCoeff, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  push_cast
  ring

/-- **The optimal free-referee state** of `eq:optimal_strategy` for two parties:
`(|Φ⁺⟩_{A'R} |s⟩_{B'} + |s⟩_{A'} |Φ⁺⟩_{B'R}) / √(2(1 + 1/d))`, a unit vector. -/
noncomputable def optVec (s : Q) : (Q × Q) × Q → ℂ :=
  fun p => (cloneCoeff Q : ℂ) * cloneVec s p

theorem optVec_eq_smul (s : Q) : optVec s = (cloneCoeff Q : ℂ) • cloneVec s := rfl

theorem star_optVec (s : Q) : star (optVec s) = (cloneCoeff Q : ℂ) • star (cloneVec s) := by
  rw [optVec_eq_smul, star_smul, Complex.star_def, Complex.conj_ofReal]

theorem dotProduct_optVec_self (s : Q) : star (optVec s) ⬝ᵥ optVec s = 1 := by
  rw [star_optVec, optVec_eq_smul, smul_dotProduct, dotProduct_smul, dotProduct_cloneVec_self,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, cloneCoeff_mul_self]
  exact inv_mul_cancel₀ (by norm_cast)

theorem dotProduct_targetProj_optVec [Nonempty Q] (x : Bool) (s : Q) :
    star (optVec s) ⬝ᵥ (targetProj Q x *ᵥ optVec s) = (1 + (Fintype.card Q : ℂ)⁻¹) / 2 := by
  rw [star_optVec, optVec_eq_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    dotProduct_targetProj_cloneVec, smul_eq_mul, smul_eq_mul, ← mul_assoc, cloneCoeff_mul_self]
  have : (Fintype.card Q : ℂ) + 1 ≠ 0 := by norm_cast
  field_simp

theorem trace_mul_pureState' {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    trace (M * pureState v) = star v ⬝ᵥ (M *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

@[simp] theorem kronMap_kronMap_id :
    kronMap (kronMap (LinearMap.id : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ)
      (LinearMap.id : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ))
      (LinearMap.id : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ) = LinearMap.id := by
  rw [kronMap_id, kronMap_id]

/-- **The optimal free-referee strategy attains `(1 + 1/d)/2` on both targets** (no recovery
needed). Its referee marginal is not maximally mixed (`refMarginal_optVec_self`). -/
theorem success_optVec [Nonempty Q] (s : Q) (x : Bool) :
    success (pureState (optVec s)) LinearMap.id LinearMap.id x =
      (1 + (Fintype.card Q : ℝ)⁻¹) / 2 := by
  rw [success, kronMap_kronMap_id, LinearMap.id_apply, effectScore, trace_mul_pureState',
    dotProduct_targetProj_optVec]
  simp

/-- **The cloning operator norm** (`thm:bound_k_parties` for two parties):
`‖Φ⁺_{A'R} ⊗ 1 + Φ⁺_{B'R} ⊗ 1‖ = 1 + 1/d`, attained on `optVec`. -/
theorem opNorm_projA_add_projB [Nonempty Q] :
    opNorm (projA Q + projB Q) = 1 + (Fintype.card Q : ℝ)⁻¹ := by
  refine le_antisymm opNorm_projA_add_projB_le ?_
  obtain ⟨s⟩ := ‹Nonempty Q›
  have h1 : trace (pureState (optVec s)) = 1 := by
    rw [← Matrix.one_mul (pureState (optVec s)), trace_mul_pureState', Matrix.one_mulVec,
      dotProduct_optVec_self]
  have h := MoE.re_trace_mul_le_opNorm (projA Q + projB Q)
    (show (pureState (optVec s)).PosSemidef from posSemidef_vecMulVec_self_star _) h1
  rw [trace_mul_pureState', Matrix.add_mulVec, dotProduct_add,
    show projA Q = targetProj Q false from rfl, show projB Q = targetProj Q true from rfl,
    dotProduct_targetProj_optVec, dotProduct_targetProj_optVec] at h
  simpa using h

variable (Q) in
/-- **The symmetric cloner**, a Stinespring isometry `R → A' × B'` with environment `Q`:
`|r⟩ ↦ Σ_s (|r s⟩ + |s r⟩) ⊗ |s⟩_E / √(2(d + 1))`, i.e. `ρ ↦ 2/(d+1) Π_sym (ρ ⊗ 1) Π_sym`. -/
noncomputable def cloner : Matrix ((Q × Q) × Q) Q ℂ :=
  of fun p r => optVec p.2 (p.1, r)

theorem isIsometry_cloner : IsIsometry (cloner Q) := by
  have key : ∀ r r' : Q, ∑ a : Q, ∑ b : Q, ∑ s : Q,
      star (cloneVec s ((a, b), r)) * cloneVec s ((a, b), r') =
        2 * ((Fintype.card Q : ℂ) + 1) * (if r = r' then 1 else 0) := by
    intro r r'
    simp only [cloneVec, ite_and, star_add, apply_ite star, star_one, star_zero,
      mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq', eq_comm (a := r)]
    split_ifs <;> simp_all [Finset.sum_add_distrib, Finset.sum_ite_eq']
    ring
  ext r r'
  simp only [cloner, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
    optVec, star_mul', Complex.star_def, Complex.conj_ofReal]
  have h : ∀ a b s, (cloneCoeff Q : ℂ) * (starRingEnd ℂ) (cloneVec s ((a, b), r)) *
      ((cloneCoeff Q : ℂ) * cloneVec s ((a, b), r')) = ((cloneCoeff Q : ℂ) * cloneCoeff Q) *
        (star (cloneVec s ((a, b), r)) * cloneVec s ((a, b), r')) := fun a b s => by
    rw [Complex.star_def]
    ring
  simp only [h, ← Finset.mul_sum]
  rw [key, cloneCoeff_mul_self, ← mul_assoc, inv_mul_cancel₀ (by norm_cast), one_mul,
    Matrix.one_apply]

/-- The Choi state of the symmetric cloner is the uniform mixture of the optimal free-referee
states: `(id ⊗ 𝒞)(Φ⁺) = d⁻¹ Σ_s |ψ_s⟩⟨ψ_s|`. -/
theorem choiMatrix_cloner :
    choiMatrix (channelOf (cloner Q)) = (Fintype.card Q : ℂ)⁻¹ • ∑ s, pureState (optVec s) := by
  ext p q
  rw [choiMatrix_channelOf]
  simp [cloner, pureState_apply, Matrix.sum_apply]

/-- **The symmetric cloner attains `(1 + 1/d)/2` on both targets.** -/
theorem success_cloner [Nonempty Q] (x : Bool) :
    success (choiMatrix (channelOf (cloner Q))) LinearMap.id LinearMap.id x =
      (1 + (Fintype.card Q : ℝ)⁻¹) / 2 := by
  have hd : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [success, kronMap_kronMap_id, LinearMap.id_apply, effectScore, choiMatrix_cloner,
    Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum]
  simp only [trace_mul_pureState', dotProduct_targetProj_optVec, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  simp

/-- **The referee marginal of a Choi state is maximally mixed**: `Tr_out (Φ ⊗ id)(Φ⁺) = 1/d`
for every trace-preserving `Φ`. -/
theorem ptraceA_choiMatrix_of_trace {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : ∀ X, trace (Φ X) = trace X) :
    ptraceA κ ι (choiMatrix Φ) = (Fintype.card ι : ℂ)⁻¹ • 1 := by
  ext i j
  have h : ∑ k, Φ (Matrix.single i j 1) k k = trace (Matrix.single i j (1 : ℂ)) :=
    hΦ (Matrix.single i j 1)
  rw [ptraceA_apply]
  simp only [choiMatrix_apply]
  rw [← Finset.mul_sum, h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [trace_single_eq_same]
    simp
  · rw [trace_single_eq_of_ne _ _ _ hij]
    simp [hij]

/-- The pre-decoding state of the cloning attack has a maximally mixed referee marginal. -/
theorem ptraceA_choiMatrix_cloner :
    ptraceA (Q × Q) Q (choiMatrix (channelOf (cloner Q))) = (Fintype.card Q : ℂ)⁻¹ • 1 :=
  ptraceA_choiMatrix_of_trace (trace_channelOf_isometry isIsometry_cloner)

/-- The optimal free-referee state does not have a maximally mixed referee marginal: its
`(s, s)` entry is `2/(d + 1)` (not `1/d` for `d ≥ 2`). -/
theorem ptraceA_pureState_optVec_self (s : Q) :
    ptraceA (Q × Q) Q (pureState (optVec s)) s s = 2 / ((Fintype.card Q : ℂ) + 1) := by
  have hv : ∀ o : Q × Q, cloneVec s (o, s) * star (cloneVec s (o, s)) =
      if o = (s, s) then 4 else 0 := by
    rintro ⟨a, b⟩
    simp only [cloneVec, Prod.mk.injEq]
    split_ifs <;> simp_all
    norm_num
  have h : ∀ o : Q × Q, optVec s (o, s) * star (optVec s (o, s)) =
      ((cloneCoeff Q : ℂ) * cloneCoeff Q) * (cloneVec s (o, s) * star (cloneVec s (o, s))) :=
    fun o => by
      simp only [optVec, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
  simp only [ptraceA_apply, pureState_apply, h, hv, cloneCoeff_mul_self]
  rw [← Finset.mul_sum, Finset.sum_ite_eq']
  have : (Fintype.card Q : ℂ) + 1 ≠ 0 := by norm_cast
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp
  norm_num

end Optimal

/-! ### The game value -/

section Value

/-- **A strategy for the two-party cloning game** (`def:kpartyQCG`, `k = 2`): a state on
`(A × B) × R` with laboratories of arbitrary finite dimension, and recovery channels
`A → R`, `B → R` for each target `x`. -/
structure Strategy (Q : Type) [Fintype Q] [DecidableEq Q] where
  /-- Alice's laboratory. -/
  A : Type
  /-- Bob's laboratory. -/
  B : Type
  [fintypeA : Fintype A]
  [decEqA : DecidableEq A]
  [fintypeB : Fintype B]
  [decEqB : DecidableEq B]
  /-- The state shared with the referee. -/
  state : Matrix ((A × B) × Q) ((A × B) × Q) ℂ
  posSemidef : state.PosSemidef
  trace_eq : trace state = 1
  /-- Alice's recovery channel on target `x`. -/
  recA : Bool → Matrix A A ℂ →ₗ[ℂ] Matrix Q Q ℂ
  /-- Bob's recovery channel on target `x`. -/
  recB : Bool → Matrix B B ℂ →ₗ[ℂ] Matrix Q Q ℂ
  isChannel_recA : ∀ x, IsChannel (recA x)
  isChannel_recB : ∀ x, IsChannel (recB x)

attribute [instance] Strategy.fintypeA Strategy.decEqA Strategy.fintypeB Strategy.decEqB

/-- The winning probability `ω(QCG₂, S)` with a uniform target. -/
noncomputable def Strategy.value (S : Strategy Q) : ℝ :=
  (success S.state (S.recA false) (S.recB false) false +
    success S.state (S.recA true) (S.recB true) true) / 2

/-- **Upper bound**: every strategy wins with probability at most `(1 + 1/d)/2`. -/
theorem Strategy.value_le [Nonempty Q] (S : Strategy Q) :
    S.value ≤ (1 + (Fintype.card Q : ℝ)⁻¹) / 2 := by
  have := success_add_success_le S.posSemidef S.trace_eq (S.isChannel_recA false)
    (S.isChannel_recA true) (S.isChannel_recB false) (S.isChannel_recB true)
  rw [Strategy.value]
  linarith

/-- The strategy that shares `ω` on `(R × R) × R` and applies no recovery. -/
noncomputable def Strategy.ofState (ω : Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ)
    (hω : ω.PosSemidef) (hω1 : trace ω = 1) : Strategy Q where
  A := Q
  B := Q
  state := ω
  posSemidef := hω
  trace_eq := hω1
  recA _ := LinearMap.id
  recB _ := LinearMap.id
  isChannel_recA _ := isChannel_id
  isChannel_recB _ := isChannel_id

/-- The free-referee optimal strategy (`eq:optimal_strategy`). -/
noncomputable def optStrategy (s : Q) : Strategy Q :=
  Strategy.ofState (pureState (optVec s))
    (show (pureState (optVec s)).PosSemidef from posSemidef_vecMulVec_self_star _) (by
    rw [← Matrix.mul_one (pureState (optVec s)), Matrix.trace_mul_comm, trace_mul_pureState',
      Matrix.one_mulVec, dotProduct_optVec_self])

/-- The symmetric-cloner strategy: the referee holds half of `Φ⁺`, the other half is cloned.
Its referee marginal is maximally mixed (`ptraceA_choiMatrix_of_trace`). -/
noncomputable def clonerStrategy [Nonempty Q] : Strategy Q :=
  Strategy.ofState (choiMatrix (channelOf (cloner Q))) (posSemidef_choiMatrix_channelOf _)
    (trace_choiMatrix_channelOf_eq_one isIsometry_cloner)

theorem Strategy.ofState_value (ω : Matrix ((Q × Q) × Q) ((Q × Q) × Q) ℂ)
    (hω : ω.PosSemidef) (hω1 : trace ω = 1) :
    (Strategy.ofState ω hω hω1).value =
      (success ω LinearMap.id LinearMap.id false + success ω LinearMap.id LinearMap.id true) / 2 :=
  rfl

theorem optStrategy_value [Nonempty Q] (s : Q) :
    (optStrategy s).value = (1 + (Fintype.card Q : ℝ)⁻¹) / 2 := by
  rw [optStrategy, Strategy.ofState_value, success_optVec, success_optVec]
  ring

theorem clonerStrategy_value [Nonempty Q] :
    (clonerStrategy (Q := Q)).value = (1 + (Fintype.card Q : ℝ)⁻¹) / 2 := by
  rw [clonerStrategy, Strategy.ofState_value, success_cloner, success_cloner]
  ring

/-- **The exact value of the two-party cloning game** (`thm:w_k_parties_EPR`, `k = 2`):
`ω*(QCG₂) = (1 + 1/d)/2`, attained, and attained with a maximally mixed referee marginal. -/
theorem isGreatest_value [Nonempty Q] :
    IsGreatest (Set.range (Strategy.value (Q := Q))) ((1 + (Fintype.card Q : ℝ)⁻¹) / 2) :=
  ⟨⟨clonerStrategy, clonerStrategy_value⟩, by
    rintro _ ⟨S, rfl⟩
    exact S.value_le⟩

end Value

/-! ### Optimized scores of a fixed pre-decoding state -/

section Optimized

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

variable (A B Q) in
/-- A pair of recovery channels `A → R`, `B → R`, with arbitrary Stinespring environments. -/
abbrev Recovery : Type :=
  {𝒜 : Matrix A A ℂ →ₗ[ℂ] Matrix Q Q ℂ // IsChannel 𝒜} ×
    {ℬ : Matrix B B ℂ →ₗ[ℂ] Matrix Q Q ℂ // IsChannel ℬ}

/-- The success on target `x` as a decoder test indexed by the recovery channels. -/
noncomputable def successTest (x : Bool) (d : Recovery Q A B)
    (ρ : Matrix ((A × B) × Q) ((A × B) × Q) ℂ) : ℝ :=
  success ρ d.1.1 d.2.1 x

/-- **The optimized score** `s_x(ρ) = sup_{𝒜, ℬ} success`, over all recovery channels. -/
noncomputable def optSuccess (ρ : Matrix ((A × B) × Q) ((A × B) × Q) ℂ) (x : Bool) : ℝ :=
  optScore (successTest x) ρ

theorem isDecoderTest_successTest [Nonempty Q] (x : Bool) :
    IsDecoderTest (successTest (A := A) (B := B) (Q := Q) x) :=
  isDecoderTest_channelScore (isEffect_targetProj x) fun d => isChannel_recovery d.1.2 d.2.2

/-- **The sharp cloning inequality for each fixed pre-decoding state**, dimension-independent:
`s_false(ρ) + s_true(ρ) ≤ 1 + 1/d`, with each score optimized over all recovery channels. -/
theorem optSuccess_add_le [Nonempty Q] {ρ : Matrix ((A × B) × Q) ((A × B) × Q) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    optSuccess ρ false + optSuccess ρ true ≤ 1 + (Fintype.card Q : ℝ)⁻¹ := by
  have h := sum_optScore_le (Z := Bool) (s := fun x => successTest (A := A) (B := B) x)
    (ρ := ρ) (c := 1 + (Fintype.card Q : ℝ)⁻¹) (by positivity) fun g => by
      rw [Fintype.sum_bool, add_comm]
      exact success_add_success_le hρ hρ1 (g false).1.2 (g true).1.2 (g false).2.2 (g true).2.2
  rw [Fintype.sum_bool, add_comm] at h
  exact h

theorem optSuccess_mem_Icc [Nonempty Q] {ρ : Matrix ((A × B) × Q) ((A × B) × Q) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) (x : Bool) :
    optSuccess ρ x ∈ Set.Icc (0 : ℝ) 1 :=
  (isDecoderTest_successTest x).optScore_mem_Icc hρ hρ1

/-- The optimized score is 1-Lipschitz in the trace distance. -/
theorem abs_optSuccess_sub_le [Nonempty Q] {ρ σ : Matrix ((A × B) × Q) ((A × B) × Q) ℂ}
    (htr : trace ρ = trace σ) (x : Bool) :
    |optSuccess ρ x - optSuccess σ x| ≤ Broadcast.traceDist ρ σ :=
  (isDecoderTest_successTest x).abs_optScore_sub_le_traceDist htr

end Optimized

/-! ### Channels: entanglement fidelities of the two marginals -/

section Channels

theorem choiMatrix_eq_sum {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    choiMatrix Φ = ∑ i, ∑ j,
      (Fintype.card ι : ℂ)⁻¹ • (Φ (Matrix.single i j 1) ⊗ₖ Matrix.single i j 1) := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp [Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply, ite_and]

theorem trace_projA_mul_kronecker_single (Z : Matrix (Q × Q) (Q × Q) ℂ) (i j : Q) :
    trace (projA Q * (Z ⊗ₖ Matrix.single i j 1)) =
      (Fintype.card Q : ℂ)⁻¹ * ptraceB Q Q Z i j := by
  simp only [projA, trace, diag, Matrix.mul_apply, of_apply, kroneckerMap_apply,
    Matrix.single_apply, Fintype.sum_prod_type, ite_and, ite_mul, zero_mul, mul_ite, mul_zero,
    ptraceB_apply]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mul_sum]

theorem trace_projB_mul_kronecker_single (Z : Matrix (Q × Q) (Q × Q) ℂ) (i j : Q) :
    trace (projB Q * (Z ⊗ₖ Matrix.single i j 1)) =
      (Fintype.card Q : ℂ)⁻¹ * ptraceA Q Q Z i j := by
  simp only [projB, trace, diag, Matrix.mul_apply, of_apply, kroneckerMap_apply,
    Matrix.single_apply, Fintype.sum_prod_type, ite_and, ite_mul, zero_mul, mul_ite, mul_zero,
    ptraceA_apply]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mul_sum]

theorem scoreU_one_eq_sum (Ψ : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ) :
    scoreU 1 Ψ = ((Fintype.card Q : ℂ)⁻¹ *
      ((Fintype.card Q : ℂ)⁻¹ * ∑ i, ∑ j, Ψ (Matrix.single i j 1) i j)).re := by
  simp [scoreU, Matrix.one_apply, Fintype.sum_prod_type, Finset.mul_sum]

variable {K M : Type} [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]

/-- **Alice's Bell-test success on a Choi state is the entanglement fidelity of her marginal
channel**: for `Φ : R → K × M` and trace-preserving `ℬ`,
`success (Φ ⊗ id)(Φ⁺) 𝒜 ℬ false = F_e(𝒜 ∘ Tr_M ∘ Φ)`. -/
theorem success_choiMatrix_false (Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix (K × M) (K × M) ℂ)
    (𝒜 : Matrix K K ℂ →ₗ[ℂ] Matrix Q Q ℂ) {ℬ : Matrix M M ℂ →ₗ[ℂ] Matrix Q Q ℂ}
    (hℬ : ∀ X, trace (ℬ X) = trace X) :
    success (choiMatrix Φ) 𝒜 ℬ false = scoreU 1 (𝒜 ∘ₗ ptraceB K M ∘ₗ Φ) := by
  have key : ∀ Y, ptraceB Q Q (kronMap 𝒜 ℬ Y) = 𝒜 (ptraceB K M Y) := fun Y =>
    LinearMap.congr_fun (ptraceB_comp_kronMap_of_trace hℬ) Y
  rw [success, effectScore, choiMatrix_eq_sum, scoreU_one_eq_sum]
  simp only [map_sum, map_smul, kronMap_kronecker, LinearMap.id_apply,
    Matrix.mul_smul, trace_sum, trace_smul, targetProj_false, trace_projA_mul_kronecker_single,
    smul_eq_mul, LinearMap.comp_apply, key, Finset.mul_sum]

/-- **Bob's Bell-test success on a Choi state** is the entanglement fidelity of his marginal
channel `ℬ ∘ Tr_K ∘ Φ`, for trace-preserving `𝒜`. -/
theorem success_choiMatrix_true (Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix (K × M) (K × M) ℂ)
    {𝒜 : Matrix K K ℂ →ₗ[ℂ] Matrix Q Q ℂ} (ℬ : Matrix M M ℂ →ₗ[ℂ] Matrix Q Q ℂ)
    (h𝒜 : ∀ X, trace (𝒜 X) = trace X) :
    success (choiMatrix Φ) 𝒜 ℬ true = scoreU 1 (ℬ ∘ₗ ptraceA K M ∘ₗ Φ) := by
  have key : ∀ Y, ptraceA Q Q (kronMap 𝒜 ℬ Y) = ℬ (ptraceA K M Y) := fun Y =>
    LinearMap.congr_fun (ptraceA_comp_kronMap_of_trace h𝒜) Y
  rw [success, effectScore, choiMatrix_eq_sum, scoreU_one_eq_sum]
  simp only [map_sum, map_smul, kronMap_kronecker, LinearMap.id_apply,
    Matrix.mul_smul, trace_sum, trace_smul, targetProj_true, trace_projB_mul_kronecker_single,
    smul_eq_mul, LinearMap.comp_apply, key, Finset.mul_sum]

/-- **The cloning bound for a channel and its two marginals**: for every channel
`Φ : R → K × M` (the joint pre-decoding map) and recovery channels `𝒜 : K → R`, `ℬ : M → R`,
the entanglement fidelities (Bell-test successes) satisfy
`F_e(𝒜 ∘ Tr_M ∘ Φ) + F_e(ℬ ∘ Tr_K ∘ Φ) ≤ 1 + 1/d`. -/
theorem scoreU_add_scoreU_le [Nonempty Q] {Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix (K × M) (K × M) ℂ}
    (hΦ : IsChannel Φ) {𝒜 : Matrix K K ℂ →ₗ[ℂ] Matrix Q Q ℂ}
    {ℬ : Matrix M M ℂ →ₗ[ℂ] Matrix Q Q ℂ} (h𝒜 : IsChannel 𝒜) (hℬ : IsChannel ℬ) :
    scoreU 1 (𝒜 ∘ₗ ptraceB K M ∘ₗ Φ) + scoreU 1 (ℬ ∘ₗ ptraceA K M ∘ₗ Φ) ≤
      1 + (Fintype.card Q : ℝ)⁻¹ := by
  rw [← success_choiMatrix_false Φ 𝒜 hℬ.trace_eq, ← success_choiMatrix_true Φ ℬ h𝒜.trace_eq]
  obtain ⟨n, F, hF, rfl⟩ := hΦ
  exact success_add_success_le (posSemidef_choiMatrix_channelOf F)
    (trace_choiMatrix_channelOf_eq_one hF) h𝒜 h𝒜 hℬ hℬ

/-- **The symmetric cloner as a channel**: Alice's clone has entanglement fidelity
`(1 + 1/d)/2`. -/
theorem scoreU_cloner_left [Nonempty Q] :
    scoreU 1 (ptraceB Q Q ∘ₗ channelOf (cloner Q)) = (1 + (Fintype.card Q : ℝ)⁻¹) / 2 := by
  have h := success_choiMatrix_false (channelOf (cloner Q)) LinearMap.id
    (ℬ := LinearMap.id) fun _ => rfl
  rw [LinearMap.id_comp, success_cloner] at h
  exact h.symm

/-- Bob's clone has entanglement fidelity `(1 + 1/d)/2`. -/
theorem scoreU_cloner_right [Nonempty Q] :
    scoreU 1 (ptraceA Q Q ∘ₗ channelOf (cloner Q)) = (1 + (Fintype.card Q : ℝ)⁻¹) / 2 := by
  have h := success_choiMatrix_true (channelOf (cloner Q)) (𝒜 := LinearMap.id) LinearMap.id
    fun _ => rfl
  rw [LinearMap.id_comp, success_cloner] at h
  exact h.symm

end Channels

end NLQC.Core.CloningGame
