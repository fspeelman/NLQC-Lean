module

public import NLQC.Papers.BluhmComplexity.PauliToCDQS
public import NLQC.Core.Channels.PureStateDistance
public import NLQC.Core.Channels.MixtureLowerBound
public import NLQC.Core.CDQS.CDQSPar

@[expose] public section

/-!
# `thm:PaulitoCDQS`: the environmental-leak example (square-root security is sharp)
-/

namespace NLQC.Papers.BluhmComplexity

open Matrix NLQC NLQC.Core NLQC.Core.ControlledNLQC NLQC.Core.Broadcast
open scoped Kronecker ComplexOrder

/-- The leaked qubit: `|0⟩` for `s = 0`, `c |0⟩ + t |1⟩` for `s = 1` (`c = cos θ`,
`t = sin θ`). -/
noncomputable def leakVec (c t : ℝ) (s : Fin 2) : Fin 2 → ℂ :=
  fun m => if s = 0 then (if m = 0 then 1 else 0) else (if m = 0 then (c : ℂ) else (t : ℂ))

theorem leakVec_overlap {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) (s s' : Fin 2) :
    ∑ m, leakVec c t s m * star (leakVec c t s' m) = if s = s' then 1 else (c : ℂ) := by
  have h : (c : ℂ) * c + t * t = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq, hct]
    simp
  fin_cases s <;> fin_cases s' <;> simp [leakVec, Fin.sum_univ_two, h]

variable {QA QB : Type} [Fintype QA] [Fintype QB] [DecidableEq QA] [DecidableEq QB]

/-- Alice's leaking isometry `|q⟩ ↦ |q⟩ ⊗ |φ_{sec q}⟩`. -/
noncomputable def leakEnc (sec : QA → Fin 2) (c t : ℝ) : Matrix (QA × Fin 2) (QA × Unit) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then leakVec c t (sec q.1) p.2 else 0

theorem isIsometry_leakEnc (sec : QA → Fin 2) {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) :
    IsIsometry (leakEnc sec c t) := by
  ext ⟨q, u⟩ ⟨q', u'⟩
  cases u; cases u'
  simp only [leakEnc, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_zero, Prod.mk.injEq, and_true]
  by_cases h : q = q'
  · subst h
    have := leakVec_overlap hct (sec q) (sec q)
    simp only [↓reduceIte] at this
    simpa [ite_mul, Finset.sum_ite_eq', mul_comm] using this
  · simp [h, ite_mul, Finset.sum_ite_eq', Ne.symm h]

/-- **The leaking protocol.** No resource; Alice keeps her register and sends the leaked qubit
`|φ_{sec q}⟩` to Bob, who keeps his register and discards the qubit. -/
noncomputable abbrev leakProtocol (sec : QA → Fin 2) {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) :
    ControlledNLQC Unit Unit QA QB QA QB where
  RA := Unit
  RB := Unit
  KA := QA
  KB := QB
  MA := Fin 2
  MB := Unit
  EA := Unit
  EB := Fin 2
  resource _ := 1
  resource_unit := by simp [IsUnitVector]
  encA _ := leakEnc sec c t
  encB _ := 1
  decA _ _ := 1
  decB _ _ := 1
  encA_isometry _ := isIsometry_leakEnc sec hct
  encB_isometry _ := isIsometry_one
  decA_isometry _ _ := isIsometry_one
  decB_isometry _ _ := isIsometry_one

/-- The Stinespring isometry of the leaking protocol: `|a, b⟩ ↦ |a, b⟩ ⊗ |φ_{sec a}⟩_{E_B}`. -/
noncomputable def leakStine (sec : QA → Fin 2) (c t : ℝ) :
    Matrix ((QA × QB) × (Unit × Fin 2)) (QA × QB) ℂ :=
  Matrix.of fun p q => if p.1 = q then leakVec c t (sec q.1) p.2.2 else 0

theorem channel_leakProtocol_eq (sec : QA → Fin 2) {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) :
    (leakProtocol (QB := QB) sec hct).channel () () = channelOf (leakStine sec c t) := by
  change channelOf (globalIsometryRegrouped (fun _ : Unit × Unit => (1 : ℂ))
    (leakEnc sec c t) (1 : Matrix (QB × Unit) (QB × Unit) ℂ)
    (1 : Matrix (QA × Unit) (QA × Unit) ℂ) (1 : Matrix (QB × Fin 2) (QB × Fin 2) ℂ)) = _
  congr 1
  ext ⟨⟨a, b⟩, ⟨u, m⟩⟩ ⟨a', b'⟩
  cases u
  simp [globalIsometryRegrouped, globalIsometry, decoder, encodedState, Matrix.mul_apply,
    insertResource_apply, Fintype.sum_prod_type, Matrix.one_apply, exchangeMatrix_apply,
    leakStine, leakEnc, kroneckerMap_apply]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> fin_cases m <;> simp [h1, h2]

/-- The sign `(-1)^{sec a}` on Alice's register. -/
noncomputable def secSign (sec : QA → Fin 2) : Matrix (QA × QB) (QA × QB) ℂ :=
  Matrix.diagonal fun p => if sec p.1 = 0 then 1 else -1

theorem isIsometry_secSign (sec : QA → Fin 2) : IsIsometry (secSign (QB := QB) sec) := by
  ext p q
  by_cases h : p = q
  · subst h
    by_cases hs : sec p.1 = 0 <;> simp [secSign, hs]
  · simp [secSign, h]

/-- **The leaking channel is a dephasing**:
`N = ((1 + c)/2) id + ((1 - c)/2) Ad_Z` with `Z = (-1)^{sec}` on Alice's register. -/
theorem channelOf_leakStine (sec : QA → Fin 2) {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) :
    channelOf (leakStine (QB := QB) sec c t) =
      (((1 + c) / 2 : ℝ) : ℂ) • LinearMap.id + (((1 - c) / 2 : ℝ) : ℂ) • adConj (secSign sec) := by
  ext ρ ⟨a, b⟩ ⟨a', b'⟩
  have h := leakVec_overlap hct (sec a) (sec a')
  simp only [channelOf_apply, ptraceB_apply, leakStine, Matrix.mul_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, apply_ite star, star_zero, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type, Finset.univ_unique,
    Finset.sum_singleton]
  have e : ∑ m, leakVec c t (sec a) m * ρ (a, b) (a', b') * star (leakVec c t (sec a') m) =
      ρ (a, b) (a', b') * ∑ m, leakVec c t (sec a) m * star (leakVec c t (sec a') m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e, h]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Matrix.add_apply,
    Matrix.smul_apply, adConj_apply, secSign, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_conjTranspose, Pi.star_apply, smul_eq_mul]
  push_cast
  rcases Fin.exists_fin_two.mp ⟨sec a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨sec a', rfl⟩ with ha' | ha' <;> simp [ha, ha'] <;> ring

/-- **Dephasing error**: the leaking channel is within diamond error `(1 - c)/2` of the
identity. -/
theorem diamondError_leakStine_le (sec : QA → Fin 2) {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1)
    (hc : c ≤ 1) :
    diamondError (channelOf (leakStine (QB := QB) sec c t)) LinearMap.id ≤ (1 - c) / 2 := by
  have e : channelOf (leakStine (QB := QB) sec c t) - LinearMap.id =
      (((1 - c) / 2 : ℝ) : ℂ) • (adConj (secSign sec) - adConj 1) := by
    rw [channelOf_leakStine sec hct]
    have h1 : adConj (1 : Matrix (QA × QB) (QA × QB) ℂ) = LinearMap.id := by ext X : 1; simp
    rw [h1]
    ext X i j
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      smul_sub]
    push_cast
    ring
  have h2 := diamondError_adConj_le_one (isIsometry_secSign (QB := QB) sec) isIsometry_one
  have hn : ‖(((1 - c) / 2 : ℝ) : ℂ)‖ = (1 - c) / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  unfold diamondError at h2 ⊢
  rw [e, diamondNorm_smul, hn]
  have h0 : 0 ≤ (1 - c) / 2 := by linarith
  calc (1 - c) / 2 * diamondNorm (adConj (secSign sec) - adConj 1) / 2
      = (1 - c) / 2 * (diamondNorm (adConj (secSign sec) - adConj 1) / 2) := by ring
    _ ≤ (1 - c) / 2 * 1 := mul_le_mul_of_nonneg_left h2 h0
    _ = (1 - c) / 2 := mul_one _

/-- The test input `(|q₀, b⟩ + |q₁, b⟩)/√2` with `sec q₀ = 0`, `sec q₁ = 1`. -/
noncomputable def leakTest (q₀ q₁ : QA) (b : QB) : QA × QB → ℂ :=
  fun p => if p = (q₀, b) ∨ p = (q₁, b) then ((Real.sqrt 2)⁻¹ : ℂ) else 0

theorem leakTest_unit {sec : QA → Fin 2} {q₀ q₁ : QA} (h₀ : sec q₀ = 0) (h₁ : sec q₁ = 1)
    (b : QB) : IsUnitVector (leakTest q₀ q₁ b) := by
  have hne : q₀ ≠ q₁ := fun h => by rw [h, h₁] at h₀; exact absurd h₀ (by decide)
  rw [isUnitVector_iff_sum]
  have h2 := sqrt_two_inv_mul_self
  have hs := star_sqrt_two_inv
  simp only [leakTest, apply_ite star, star_zero, hs, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Finset.sum_eq_add (q₀, b) (q₁, b) (by simp [hne]) (fun p _ hp => by simp [hp.1, hp.2])
    (by simp) (by simp)]
  simp only [true_or, or_true, ↓reduceIte, h2]
  norm_num

theorem leakTest_sign_orth {sec : QA → Fin 2} {q₀ q₁ : QA} (h₀ : sec q₀ = 0) (h₁ : sec q₁ = 1)
    (b : QB) : star (leakTest q₀ q₁ b) ⬝ᵥ (secSign sec *ᵥ leakTest q₀ q₁ b) = 0 := by
  have hne : q₀ ≠ q₁ := fun h => by rw [h, h₁] at h₀; exact absurd h₀ (by decide)
  have hs := star_sqrt_two_inv
  simp only [dotProduct, secSign, mulVec_diagonal, leakTest, Pi.star_apply, apply_ite star,
    star_zero, hs, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Finset.sum_eq_add (q₀, b) (q₁, b) (by simp [hne]) (fun p _ hp => by simp [hp.1, hp.2])
    (by simp) (by simp)]
  simp [h₀, h₁]

/-- **The dephasing error is exactly `(1 - c)/2`** when both secret values occur. -/
theorem diamondError_leakStine_eq (sec : QA → Fin 2) {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1)
    (hc : c ≤ 1) {q₀ q₁ : QA} (h₀ : sec q₀ = 0) (h₁ : sec q₁ = 1) (b : QB) :
    diamondError (channelOf (leakStine (QB := QB) sec c t)) LinearMap.id = (1 - c) / 2 := by
  refine le_antisymm (diamondError_leakStine_le sec hct hc) ?_
  set ψ := leakTest q₀ q₁ b
  have hψ : IsUnitVector ψ := leakTest_unit h₀ h₁ b
  have hψ1 := star_dotProduct_self_of_isUnitVector hψ
  have hZ := isIsometry_secSign (QB := QB) sec
  have hZψ : star (secSign (QB := QB) sec *ᵥ ψ) ⬝ᵥ (secSign sec *ᵥ ψ) = 1 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hZ.conjTranspose_mul_self, one_mulVec,
      hψ1]
  have hout : channelOf (leakStine (QB := QB) sec c t) (vecMulVec ψ (star ψ)) =
      (((1 + c) / 2 : ℝ) : ℂ) • vecMulVec ψ (star ψ) + (((1 - c) / 2 : ℝ) : ℂ) •
        vecMulVec (secSign sec *ᵥ ψ) (star (secSign sec *ᵥ ψ)) := by
    rw [channelOf_leakStine sec hct]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, adConj_apply,
      mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
  have hΦ : (channelOf (leakStine (QB := QB) sec c t) (vecMulVec ψ (star ψ))).trace = 1 := by
    rw [hout, trace_add, trace_smul, trace_smul, trace_vecMulVec, trace_vecMulVec,
      dotProduct_comm, hψ1, dotProduct_comm (secSign sec *ᵥ ψ), hZψ]
    push_cast; ring
  have h := one_sub_diamondError_le_re_overlap isIsometry_one hψ hΦ
  have h1 : adConj (1 : Matrix (QA × QB) (QA × QB) ℂ) = LinearMap.id := by ext X : 1; simp
  rw [h1, Matrix.one_mulVec, hout, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add,
    trace_smul, trace_smul, trace_vecMulVec_mul_vecMulVec_self,
    trace_vecMulVec_mul_vecMulVec_self, hψ1, leakTest_sign_orth h₀ h₁ b] at h
  simp only [norm_one, norm_zero, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im] at h
  norm_num at h
  linarith

/-! ### The CDQS' of `thm:PaulitoCDQS` built from the leaking protocol -/

section CDQS

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- **The leaking `Cf-PHASE` protocol** for `f ≡ 0`: Alice's register `|x, s⟩` is kept, the
qubit `|φ_s⟩` is sent to Bob and discarded by his decoder. -/
noncomputable abbrev leakPhaseProtocol {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) :
    ControlledNLQC Unit Unit ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit) ((X × Fin 2) × Unit)
      ((Y × Fin 2) × Unit) :=
  leakProtocol (fun q => q.1.2) hct

omit [Fintype X] [Fintype Y] in
theorem cfPhase_pauliPhase_false :
    cfPhase (pauliPhase (fun (_ : X) (_ : Y) => false)) = 1 := by
  ext ⟨⟨xs, u⟩, ⟨yz, w⟩⟩ ⟨⟨xs', u'⟩, ⟨yz', w'⟩⟩
  cases u; cases u'; cases w; cases w'
  simp [ctrlU, phaseFam, scalarFam, sgnC, pauliPhase, Matrix.one_apply]

/-- The leaking protocol implements `Cf-PHASE` of `f(x, y) ∧ s ∧ z` for `f ≡ 0` with diamond
error `(1 - c)/2`. -/
theorem leakPhase_implements {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) (hc : c ≤ 1) :
    ImplementsUnitary (leakPhaseProtocol (X := X) (Y := Y) hct)
      (cfPhase (pauliPhase fun _ _ => false)) ((1 - c) / 2) := by
  unfold ImplementsUnitary
  rw [cfPhase_pauliPhase_false, channel_leakProtocol_eq]
  have h1 : adConj (1 : Matrix (((X × Fin 2) × Unit) × ((Y × Fin 2) × Unit))
      (((X × Fin 2) × Unit) × ((Y × Fin 2) × Unit)) ℂ) = LinearMap.id := by ext Z : 1; simp
  rw [h1]
  exact diamondError_leakStine_le _ hct hc

theorem leak_stine_apply {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) (x : X) (y : Y) (m : Fin 2)
    (kb : (Y × Fin 2) × Unit) (ka : (X × Fin 2) × Unit) (eb : Unit) (s : Fin 2) :
    (pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)).stine x y ((m, kb), (ka, eb)) s =
      if ka = ((x, s), ()) ∧ kb.1.1 = y then ((Real.sqrt 2)⁻¹ : ℂ) * leakVec c t s m else 0 := by
  refine (CDQS.stine_apply (pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)) x y m kb ka eb
    s).trans ?_
  set C := pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)
  have hA : ∀ g : C.RA → ℂ, ∑ ra, g ra = g () := fun g =>
    Fintype.sum_eq_single _ fun a h => (h (Subsingleton.elim (α := Unit) a ())).elim
  have hB : ∀ g : C.RB → ℂ, ∑ rb, g rb = g () := fun g =>
    Fintype.sum_eq_single _ fun a h => (h (Subsingleton.elim (α := Unit) a ())).elim
  rw [hA, hB]
  change (leakEnc (fun q : (X × Fin 2) × Unit => q.1.2) c t *
      (secretEmb x ⊗ₖ (1 : Matrix Unit Unit ℂ))) (ka, m) (s, ()) *
    ((1 : Matrix (((Y × Fin 2) × Unit) × Unit) (((Y × Fin 2) × Unit) × Unit) ℂ) *
      (plusEmb y ⊗ₖ (1 : Matrix Unit Unit ℂ))) (kb, eb) ((), ()) * 1 = _
  simp [leakEnc, secretEmb, plusEmb, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  obtain ⟨⟨xa, sa⟩, u⟩ := ka
  obtain ⟨⟨yb, zb⟩, w⟩ := kb
  cases u; cases w
  by_cases h1 : xa = x
  · subst h1
    by_cases h2 : yb = y <;> fin_cases s <;> fin_cases sa <;>
      fin_cases zb <;> simp [h2, Finset.sum_ite_eq', mul_comm]
  · by_cases h2 : yb = y <;> fin_cases s <;> fin_cases sa <;>
      fin_cases zb <;> simp [h1, h2, Finset.sum_ite_eq']

/-- The diamond error of the leaking `Cf-PHASE` protocol is exactly `(1 - c)/2`. -/
theorem leakPhase_diamondError_eq [Nonempty X] [Nonempty Y] {c t : ℝ}
    (hct : c ^ 2 + t ^ 2 = 1) (hc : c ≤ 1) :
    diamondError ((leakPhaseProtocol (X := X) (Y := Y) hct).channel () ())
      (adConj (cfPhase (pauliPhase fun _ _ => false))) = (1 - c) / 2 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  rw [cfPhase_pauliPhase_false, channel_leakProtocol_eq]
  have h1 : adConj (1 : Matrix (((X × Fin 2) × Unit) × ((Y × Fin 2) × Unit))
      (((X × Fin 2) × Unit) × ((Y × Fin 2) × Unit)) ℂ) = LinearMap.id := by ext Z : 1; simp
  rw [h1]
  exact diamondError_leakStine_eq _ hct hc (q₀ := ((x, 0), ())) (q₁ := ((x, 1), ())) rfl rfl
    ((y, 0), ())

/-- **Bob's messages carry the leaked qubit**: tracing out his kept register from the CDQS'
message state for the secret `s` leaves `|φ_s⟩⟨φ_s|`. -/
theorem ptraceB_leak_secretState {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) (x : X) (y : Y)
    (s : Fin 2) :
    ptraceB (Fin 2) ((Y × Fin 2) × Unit)
      ((pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)).secretState x y s) =
      vecMulVec (leakVec c t s) (star (leakVec c t s)) := by
  set C := pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)
  ext m m'
  change ∑ kb : (Y × Fin 2) × Unit, C.secretState x y s (m, kb) (m', kb) = _
  have e : ∀ kb : (Y × Fin 2) × Unit, C.secretState x y s (m, kb) (m', kb) =
      ∑ ka : (X × Fin 2) × Unit, ∑ eb : Unit, C.stine x y ((m, kb), (ka, eb)) s *
        star (C.stine x y ((m', kb), (ka, eb)) s) := by
    intro kb
    rw [CDQS.secretState_apply C x y s (m, kb) (m', kb)]
    exact Fintype.sum_prod_type _
  have hs : ∀ (m : Fin 2) (kb : (Y × Fin 2) × Unit) (ka : (X × Fin 2) × Unit) (eb : Unit),
      C.stine x y ((m, kb), (ka, eb)) s = if ka = ((x, s), ()) ∧ kb.1.1 = y then
        ((Real.sqrt 2)⁻¹ : ℂ) * leakVec c t s m else 0 :=
    fun m kb ka eb => leak_stine_apply hct x y m kb ka eb s
  have h2 := sqrt_two_inv_mul_self
  simp only [e, hs, Fintype.sum_prod_type, Fintype.sum_unique, vecMulVec_apply, apply_ite star,
    star_zero, mul_ite, ite_mul, zero_mul, mul_zero, ite_and]
  simp only [Prod.mk.injEq, and_true]
  simp [ite_and, Finset.sum_ite_eq']
  linear_combination (2 * leakVec c t s m * (starRingEnd ℂ) (leakVec c t s m')) * h2

/-- Two states at trace distance `≥ r`: every `σ` is at distance `≥ r/2` from one of them. -/
theorem exists_half_le_traceDist {n : Type} [Fintype n] [DecidableEq n] (ρ : Fin 2 → Matrix n n ℂ)
    (σ : Matrix n n ℂ) {r : ℝ} (h : r ≤ traceDist (ρ 0) (ρ 1)) :
    ∃ s, r / 2 ≤ traceDist σ (ρ s) := by
  have htri := traceDist_triangle (ρ 0) σ (ρ 1)
  have hc := traceDist_comm (ρ 0) σ
  by_cases h0 : r / 2 ≤ traceDist σ (ρ 0)
  · exact ⟨0, h0⟩
  · exact ⟨1, by linarith⟩

theorem leakVec_unit {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) (s : Fin 2) :
    star (leakVec c t s) ⬝ᵥ leakVec c t s = 1 := by
  rw [dotProduct_comm]
  have h := leakVec_overlap hct s s
  simp only [↓reduceIte] at h
  rw [← h]
  rfl

theorem leakVec_inner {c t : ℝ} : star (leakVec c t 0) ⬝ᵥ leakVec c t 1 = (c : ℂ) := by
  simp [dotProduct, leakVec, Fin.sum_univ_two]

/-- **The two message states are far apart**: `|t| ≤ D(ρ_M(0), ρ_M(1))` (`|t| = sin θ`). -/
theorem abs_le_traceDist_leak_secretState {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) (x : X) (y : Y) :
    |t| ≤ traceDist ((pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)).secretState x y 0)
      ((pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)).secretState x y 1) := by
  set C := pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)
  have hp := traceNorm_ptraceB_le (κ := Fin 2) (ε := (Y × Fin 2) × Unit)
    (C.secretState x y 0 - C.secretState x y 1 : Matrix (C.MA × C.MB) (C.MA × C.MB) ℂ)
  have e : ptraceB (Fin 2) ((Y × Fin 2) × Unit)
      (C.secretState x y 0 - C.secretState x y 1 : Matrix (C.MA × C.MB) (C.MA × C.MB) ℂ) =
      vecMulVec (leakVec c t 0) (star (leakVec c t 0)) -
        vecMulVec (leakVec c t 1) (star (leakVec c t 1)) := by
    rw [← ptraceB_leak_secretState hct x y 0, ← ptraceB_leak_secretState hct x y 1]
    exact map_sub _ _ _
  rw [e] at hp
  have hpure := two_mul_sqrt_le_traceNorm_sub (leakVec_unit hct 0) (leakVec_unit hct 1)
  rw [leakVec_inner, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    show 1 - c ^ 2 = t ^ 2 by linarith, Real.sqrt_sq_eq_abs] at hpure
  have key := div_le_div_of_nonneg_right (hpure.trans hp) (by norm_num : (0 : ℝ) ≤ 2)
  exact (by linarith : |t| ≤ 2 * |t| / 2).trans key

/-- **Lower bound over all simulators**: every matrix `σ` (in particular every
input-independent simulator state) is at trace distance at least `|t|/2` from one of the two
message states. -/
theorem exists_half_abs_le_traceDist_leak {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) (x : X) (y : Y)
    (σ : Matrix ((pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)).MA ×
      (pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)).MB)
      ((pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)).MA ×
      (pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)).MB) ℂ) :
    ∃ s, |t| / 2 ≤
      traceDist σ ((pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)).secretState x y s) := by
  exact exists_half_le_traceDist _ σ (abs_le_traceDist_leak_secretState hct x y)

/-- **The leaking protocol is not `δ`-secure for `δ < |t|/2`.** -/
theorem not_secureC_leak {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) [Nonempty X] [Nonempty Y] {δ : ℝ}
    (hδ : δ < |t| / 2) :
    ¬ (pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)).SecureC (fun _ _ => false) δ := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨σ, -, -, hσ⟩ := h x y rfl
  obtain ⟨s, hs⟩ := exists_half_abs_le_traceDist_leak hct x y σ
  linarith [hσ s]

/-- `δ`-security of the leaking protocol forces `|t|/2 ≤ δ`. -/
theorem half_abs_le_of_secureC_leak {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) [Nonempty X]
    [Nonempty Y] {δ : ℝ}
    (h : (pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)).SecureC (fun _ _ => false) δ) :
    |t| / 2 ≤ δ :=
  not_lt.mp fun hδ => not_secureC_leak hct hδ h

/-- Bob's register `|y⟩ ⊗ |+⟩`. -/
noncomputable def plusVecY (y : Y) : (Y × Fin 2) × Unit → ℂ :=
  fun kb => if kb.1.1 = y then ((Real.sqrt 2)⁻¹ : ℂ) else 0

theorem plusVecY_unit (y : Y) : star (plusVecY y) ⬝ᵥ plusVecY y = 1 := by
  have h2 := sqrt_two_inv_mul_self
  simp [dotProduct, plusVecY, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_ite_eq', h2]
  norm_num

/-- **The message states are products** `|φ_s⟩⟨φ_s| ⊗ |y, +⟩⟨y, +|`. -/
theorem leak_secretState_apply {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) (x : X) (y : Y)
    (s m m' : Fin 2) (kb kb' : (Y × Fin 2) × Unit) :
    (pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)).secretState x y s (m, kb) (m', kb') =
      (vecMulVec (leakVec c t s) (star (leakVec c t s)) ⊗ₖ
        vecMulVec (plusVecY y) (star (plusVecY y))) (m, kb) (m', kb') := by
  set C := pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)
  have e : C.secretState x y s (m, kb) (m', kb') =
      ∑ ka : (X × Fin 2) × Unit, ∑ eb : Unit, C.stine x y ((m, kb), (ka, eb)) s *
        star (C.stine x y ((m', kb'), (ka, eb)) s) := by
    rw [CDQS.secretState_apply C x y s (m, kb) (m', kb')]
    exact Fintype.sum_prod_type _
  rw [e]
  have hs : ∀ (m : Fin 2) (kb : (Y × Fin 2) × Unit) (ka : (X × Fin 2) × Unit) (eb : Unit),
      C.stine x y ((m, kb), (ka, eb)) s = if ka = ((x, s), ()) ∧ kb.1.1 = y then
        ((Real.sqrt 2)⁻¹ : ℂ) * leakVec c t s m else 0 :=
    fun m kb ka eb => leak_stine_apply hct x y m kb ka eb s
  have hst := star_sqrt_two_inv
  simp only [hs, kroneckerMap_apply, vecMulVec_apply, plusVecY, Pi.star_apply, apply_ite star,
    star_zero, hst, mul_ite, ite_mul, zero_mul, mul_zero, Fintype.sum_unique]
  by_cases h1 : kb.1.1 = y <;> by_cases h2 : kb'.1.1 = y
  · simp [h1, h2, Finset.sum_ite_eq']
    ring
  all_goals simp [h1, h2]

/-- **Exact optimal security error** of the leaking CDQS': it is `δ`-secure iff `|t|/2 ≤ δ`
(the average of the two message states is an optimal simulator). -/
theorem secureC_leak_iff {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) [Nonempty X] [Nonempty Y]
    (δ : ℝ) :
    (pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)).SecureC (fun _ _ => false) δ ↔
      |t| / 2 ≤ δ := by
  refine ⟨half_abs_le_of_secureC_leak hct, fun hδ x y _ => ?_⟩
  set ρ : Fin 2 → Matrix _ _ ℂ :=
    fun r => (pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)).secretState x y r
  have hρ := fun r => secretState_density (pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct))
    x y r
  set D := vecMulVec (leakVec c t 0) (star (leakVec c t 0)) -
    vecMulVec (leakVec c t 1) (star (leakVec c t 1))
  set τ := vecMulVec (plusVecY y) (star (plusVecY y))
  have e : (ρ 0 - ρ 1 : Matrix (Fin 2 × ((Y × Fin 2) × Unit)) (Fin 2 × ((Y × Fin 2) × Unit)) ℂ)
      = D ⊗ₖ τ := by
    ext ⟨m, kb⟩ ⟨m', kb'⟩
    simp only [Matrix.sub_apply, ρ, D, τ]
    rw [leak_secretState_apply hct x y 0 m m' kb kb', leak_secretState_apply hct x y 1 m m' kb kb']
    exact (sub_mul _ _ _).symm
  have hD : traceNorm D ≤ 2 * |t| := by
    have h := traceNorm_sub_le_two_mul_sqrt (leakVec_unit hct 0) (leakVec_unit hct 1)
    rwa [leakVec_inner, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      show 1 - c ^ 2 = t ^ 2 by linarith, Real.sqrt_sq_eq_abs] at h
  have hτ : traceNorm τ = 1 := by
    rw [PosSemidef.traceNorm_eq_trace (posSemidef_vecMulVec_self_star _), trace_vecMulVec,
      dotProduct_comm, plusVecY_unit, Complex.one_re]
  have hdiff : traceNorm (ρ 0 - ρ 1 : Matrix (Fin 2 × ((Y × Fin 2) × Unit))
      (Fin 2 × ((Y × Fin 2) × Unit)) ℂ) ≤ 2 * |t| := by
    rw [e]
    exact (traceNorm_kronecker_le_mul D τ).trans (by rw [hτ, mul_one]; exact hD)
  have hhalf : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.zero_le_real.mpr (by norm_num)
  refine ⟨(1 / 2 : ℂ) • (ρ 0 + ρ 1), ((hρ 0).1.add (hρ 1).1).smul hhalf, ?_, ?_⟩
  · rw [trace_smul, trace_add, (hρ 0).2, (hρ 1).2]; norm_num
  · intro r
    have e0 : (1 / 2 : ℂ) • (ρ 0 + ρ 1) - ρ 0 = (-(1 / 2) : ℂ) • (ρ 0 - ρ 1) := by
      rw [smul_add, smul_sub]; module
    have e1 : (1 / 2 : ℂ) • (ρ 0 + ρ 1) - ρ 1 = (1 / 2 : ℂ) • (ρ 0 - ρ 1) := by
      rw [smul_add, smul_sub]; module
    have hd' : traceNorm (ρ 0 - ρ 1) ≤ 2 * |t| := hdiff
    unfold traceDist
    fin_cases r
    · change traceNorm ((1 / 2 : ℂ) • (ρ 0 + ρ 1) - ρ 0) / 2 ≤ δ
      rw [e0, traceNorm_smul]
      simp only [norm_neg, norm_div, norm_one, Complex.norm_ofNat]
      linarith
    · change traceNorm ((1 / 2 : ℂ) • (ρ 0 + ρ 1) - ρ 1) / 2 ≤ δ
      rw [e1, traceNorm_smul]
      simp only [norm_div, norm_one, Complex.norm_ofNat]
      linarith

/-- **The environmental-leak example** (`θ`-form). For `0 ≤ θ ≤ π` the leaking protocol
implements `Cf-PHASE` of `f(x, y) ∧ s ∧ z` for `f ≡ 0` with diamond error exactly
`ε = (1 - cos θ)/2`; the CDQS' of `thm:PaulitoCDQS` built from it is `√ε`-secure
(`pauliCDQS_secure`), and it is `δ`-secure exactly when `sin θ / 2 ≤ δ`: no
input-independent simulator does better than `sin θ / 2 = √(ε (1 - ε))`. -/
theorem leak_example_theta [Nonempty X] [Nonempty Y] {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    let hct := Real.cos_sq_add_sin_sq θ
    let ε := (1 - Real.cos θ) / 2
    diamondError ((leakPhaseProtocol (X := X) (Y := Y) hct).channel () ())
        (adConj (cfPhase (pauliPhase fun _ _ => false))) = ε ∧
      (pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)).SecureC (fun _ _ => false) (√ε) ∧
      (∀ δ, (pauliCDQS (leakPhaseProtocol (X := X) (Y := Y) hct)).SecureC (fun _ _ => false) δ ↔
        Real.sin θ / 2 ≤ δ) ∧
      Real.sin θ / 2 = √(ε * (1 - ε)) := by
  intro hct ε
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have himp := leakPhase_implements (X := X) (Y := Y) hct (Real.cos_le_one θ)
  refine ⟨leakPhase_diamondError_eq hct (Real.cos_le_one θ), pauliCDQS_secure _ himp,
    fun δ => ?_, ?_⟩
  · rw [secureC_leak_iff hct, abs_of_nonneg hs]
  · have e : ε * (1 - ε) = (Real.sin θ / 2) ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ
      simp only [ε]
      nlinarith
    rw [e, Real.sqrt_sq (by positivity)]

/-- **Necessity of square-root security for the extraction of `thm:PaulitoCDQS`.** Any error
map `g` such that every `ε`-implementation `P` of `Cf-PHASE` for `f(x, y) ∧ s ∧ z` makes
`pauliCDQS P` a `g ε`-secure CDQS' (here for `f ≡ 0`, any nonempty inputs) satisfies
`√(ε (1 - ε)) ≤ g ε` for `0 ≤ ε ≤ 1`. Together with `pauliCDQS_secure` (`g ε = √ε` works),
the square root is the correct order for this construction; no statement about other
reductions is made. -/
theorem sqrt_security_necessary [Nonempty X] [Nonempty Y] (g : ℝ → ℝ)
    (hg : ∀ (P : ControlledNLQC Unit Unit ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit)
      ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit)) (ε : ℝ),
      ImplementsUnitary P (cfPhase (pauliPhase fun _ _ => false)) ε →
        (pauliCDQS P).SecureC (fun _ _ => false) (g ε))
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : √(ε * (1 - ε)) ≤ g ε := by
  have hp : 0 ≤ ε * (1 - ε) := mul_nonneg h0 (by linarith)
  set t := 2 * √(ε * (1 - ε))
  have hct : (1 - 2 * ε) ^ 2 + t ^ 2 = 1 := by
    simp only [t, mul_pow, Real.sq_sqrt hp]
    ring
  have himp := leakPhase_implements (X := X) (Y := Y) hct (by linarith)
  rw [show (1 - (1 - 2 * ε)) / 2 = ε by ring] at himp
  have h := half_abs_le_of_secureC_leak hct (hg _ ε himp)
  rwa [abs_of_nonneg (by positivity), show t / 2 = √(ε * (1 - ε)) by ring] at h

/-- **The printed security error `ε` is false** (half-norm form of the paper's claim, both
errors scaling alike): an implementation with diamond error `1/4` whose CDQS' is not
`1/4`-secure (the optimal error is at least `√3/4`). -/
theorem pauliCDQS_printed_security_false [Nonempty X] [Nonempty Y] :
    ∃ P : ControlledNLQC Unit Unit ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit)
      ((X × Fin 2) × Unit) ((Y × Fin 2) × Unit),
      ImplementsUnitary P (cfPhase (pauliPhase fun _ _ => false)) (1 / 4) ∧
        ¬ (pauliCDQS P).SecureC (fun _ _ => false) (1 / 4) := by
  have hct : (1 / 2 : ℝ) ^ 2 + (√3 / 2) ^ 2 = 1 := by
    rw [div_pow (√3), Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨leakPhaseProtocol hct, ?_, not_secureC_leak hct ?_⟩
  · have h := leakPhase_implements (X := X) (Y := Y) hct (by norm_num)
    rwa [show (1 - 1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at h
  · rw [abs_of_nonneg (by positivity)]
    have : (1 : ℝ) < √3 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

end CDQS

end NLQC.Papers.BluhmComplexity
