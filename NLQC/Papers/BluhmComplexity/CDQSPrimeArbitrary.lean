module

public import NLQC.Papers.BluhmComplexity.CDQSProperties

@[expose] public section

/-!
# `thm:CDQSprimearbitrary`: the classical one-time pad
-/

namespace NLQC.Papers.BluhmComplexity

open Matrix NLQC NLQC.Core NLQC.Core.Broadcast
open scoped Kronecker ComplexOrder

variable {X Y G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- The shift `|s⟩ ↦ |s + r⟩`. -/
def shiftMat (r : G) : Matrix G G ℂ := Matrix.of fun t s => if t = s + r then 1 else 0

theorem shiftMat_conjTranspose_mul (r : G) : (shiftMat r)ᴴ * shiftMat r = 1 := by
  ext s1 s2
  simp only [shiftMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.one_apply, add_left_inj]

theorem shiftMat_mul_conjTranspose (r : G) : shiftMat r * (shiftMat r)ᴴ = 1 := by
  ext t1 t2
  simp only [shiftMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, Matrix.one_apply]
  rw [Finset.sum_eq_single (t1 - r) (fun b _ hb => by
    by_cases h : t1 = b + r
    · exact absurd (by rw [h]; abel) hb
    · simp [h]) (by simp)]
  by_cases h : t1 = t2 <;> simp [h, eq_comm]

variable [Nonempty G]

/-- **The padded protocol** of `thm:CDQSprimearbitrary`. -/
@[reducible] noncomputable def classicalPad (C : CDQS X Y G) : CDQS X Y G where
  RA := C.RA
  RB := C.RB
  MA := G × C.MA
  MB := C.MB
  EA := G × C.EA
  EB := C.EB
  resource := C.resource
  resource_unit := C.resource_unit
  encA x := padEncA shiftMat (C.encA x)
  encB := C.encB
  encA_isometry x := isIsometry_padEncA shiftMat shiftMat_conjTranspose_mul (C.encA_isometry x)
  encB_isometry := C.encB_isometry

variable (C : CDQS X Y G)

theorem classicalPad_resource : (classicalPad C).resource = C.resource := rfl

theorem classicalPad_stine (x : X) (y : Y) :
    ((classicalPad C).stine x y : Matrix (((G × C.MA) × C.MB) × ((G × C.EA) × C.EB)) G ℂ) =
      padForm (invSqrtDim G) shiftMat (C.stine x y) := by
  ext ⟨⟨⟨q', ma⟩, mb⟩, ⟨⟨s, ea⟩, eb⟩⟩ q
  refine (CDQS.stine_apply (classicalPad C) x y (q', ma) mb (s, ea) eb q).trans ?_
  simp only [padForm, Matrix.of_apply, CDQS.stine_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ra _ => Finset.sum_congr rfl fun rb _ => ?_
  change invSqrtDim G * shiftMat s q' q * C.encA x (ma, ea) (s, ra) * C.encB y (mb, eb) rb *
    C.resource (ra, rb) = _
  ring

omit [Nonempty G] in
theorem shiftMat_conj_single (r t : G) :
    shiftMat r * Matrix.single t t 1 * (shiftMat r)ᴴ = Matrix.single (t + r) (t + r) 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, ite_and,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_mul,
    zero_mul]
  simp only [shiftMat, Matrix.of_apply, apply_ite star, star_one, star_zero]
  by_cases ha : a = t + r <;> by_cases hb : b = t + r <;> simp [ha, hb, eq_comm]

omit [Nonempty G] in
theorem shiftMat_conjTranspose_conj_single (r t : G) :
    (shiftMat r)ᴴ * Matrix.single t t 1 * shiftMat r = Matrix.single (t - r) (t - r) 1 := by
  have h := shiftMat_conj_single r (t - r)
  rw [sub_add_cancel] at h
  rw [← h]
  simp only [← Matrix.mul_assoc, shiftMat_conjTranspose_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, shiftMat_conjTranspose_mul, Matrix.mul_one]

/-- **The messages of the padded protocol**: `|G|⁻¹ Σ_r |s+r⟩⟨s+r| ⊗ ρ_M(r)`. -/
theorem classicalPad_secretState (x : X) (y : Y) (s : G) :
    (classicalPad C).secretState x y s = ∑ r, (invSqrtDim G * invSqrtDim G) •
      reindexMap (padRegroup G C.MA C.MB)
        (Matrix.single (s + r) (s + r) 1 ⊗ₖ C.secretState x y r) := by
  have h := channelOf_padForm (invSqrtDim G) shiftMat (C.stine x y) (Matrix.single s s 1)
  rw [star_invSqrtDim, ← classicalPad_stine] at h
  rw [CDQS.secretState]
  refine h.trans (Finset.sum_congr rfl fun r _ => ?_)
  rw [shiftMat_conj_single]
  rfl

/-- **Correctness of the classical one-time pad**: decode the key, subtract it. -/
theorem classicalPad_correct {f : X → Y → Bool} {ε : ℝ} (hc : C.CorrectC f ε) :
    (classicalPad C).CorrectC f ε := by
  intro x y hf
  obtain ⟨D, hD, hsucc⟩ := hc x y hf
  refine ⟨padDecoder shiftMat D, isChannel_padDecoder shiftMat shiftMat_mul_conjTranspose hD,
    fun s => ?_⟩
  have hS : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [classicalPad_secretState, map_sum]
  simp only [map_smul, padDecoder_apply, shiftMat_conjTranspose_conj_single]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
    and_self, mul_ite, mul_one, mul_zero]
  have hin : ∀ r, (∑ r', if s + r - r' = s then D (C.secretState x y r) r' r' else 0) =
      D (C.secretState x y r) r r := fun r => by
    rw [Finset.sum_eq_single r (fun b _ hb => by
      rw [ite_eq_right_iff]
      intro h
      exact absurd (add_left_cancel (sub_eq_iff_eq_add.mp h)).symm hb) (by simp)]
    rw [ite_eq_left_iff]
    intro h
    exact absurd (by abel) h
  rw [Finset.sum_congr rfl fun r _ => congrArg _ (hin r)]
  rw [Complex.re_sum]
  have hd := fun r => re_diag_le_one (hD.posSemidef (secretState_density C x y r).1)
    (by rw [hD.trace_eq, (secretState_density C x y r).2]) r
  have hterm : ∀ r, (invSqrtDim G * invSqrtDim G * D (C.secretState x y r) r r).re =
      (Fintype.card G : ℝ)⁻¹ * (D (C.secretState x y r) r r).re := fun r => by
    rw [invSqrtDim_mul_self, Complex.mul_re, (hd r).2.2, mul_zero, sub_zero]
    simp
  simp only [hterm, ← Finset.mul_sum]
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  calc 1 - ε = (Fintype.card G : ℝ)⁻¹ * ∑ _r : G, (1 - ε) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hsucc r) (by positivity)

/-- **Security of the classical one-time pad**: `ρ(s) - I/|G| ⊗ σ = |G|⁻¹ Σ_r |s+r⟩⟨s+r| ⊗
(ρ_M(r) - σ)`. -/
theorem classicalPad_secure {f : X → Y → Bool} {δ : ℝ} (hs : C.SecureC f δ) :
    (classicalPad C).SecureC f δ := by
  intro x y hf
  obtain ⟨σ, hσ, hσ1, hd⟩ := hs x y hf
  set c2 : ℂ := invSqrtDim G * invSqrtDim G
  set e := padRegroup G C.MA C.MB
  have hc2 : c2 = (Fintype.card G : ℂ)⁻¹ := invSqrtDim_mul_self
  have hS : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨reindexMap e ((c2 • (1 : Matrix G G ℂ)) ⊗ₖ σ), ?_, ?_, fun s => ?_⟩
  · have h1 : (c2 • (1 : Matrix G G ℂ)).PosSemidef := by
      rw [hc2]
      refine PosSemidef.one.smul ?_
      rw [show ((Fintype.card G : ℂ))⁻¹ = (((Fintype.card G : ℝ))⁻¹ : ℝ) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (by positivity)
    exact (h1.kronecker hσ).submatrix _
  · rw [trace_reindexMap, trace_kronecker, trace_smul, trace_one, hσ1, smul_eq_mul, mul_one, hc2,
      inv_mul_cancel₀ hS]
  · have hone : (1 : Matrix G G ℂ) = ∑ r, Matrix.single (s + r) (s + r) 1 := by
      rw [show (∑ r, Matrix.single (s + r) (s + r) (1 : ℂ)) = ∑ t, Matrix.single t t 1 from
        Equiv.sum_comp (Equiv.addLeft s) (fun t => Matrix.single t t (1 : ℂ))]
      ext i j
      simp only [Matrix.one_apply, Matrix.sum_apply, Matrix.single_apply, ite_and,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdiff : reindexMap e ((c2 • (1 : Matrix G G ℂ)) ⊗ₖ σ) -
        (classicalPad C).secretState x y s = ∑ r, c2 •
          reindexMap e (Matrix.single (s + r) (s + r) 1 ⊗ₖ (σ - C.secretState x y r)) := by
      rw [classicalPad_secretState, hone, Finset.smul_sum, sum_kronecker, map_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smul_kronecker, map_smul, ← smul_sub, ← map_sub]
      congr 2
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [mul_sub]
    have hnorm : ‖c2‖ = (Fintype.card G : ℝ)⁻¹ := by
      rw [hc2, norm_inv, Complex.norm_natCast]
    have hterm : ∀ r, traceNorm (c2 • reindexMap e
        (Matrix.single (s + r) (s + r) 1 ⊗ₖ (σ - C.secretState x y r))) ≤
          (Fintype.card G : ℝ)⁻¹ * (2 * δ) := fun r => by
      rw [traceNorm_smul, hnorm, reindexMap_apply, traceNorm_submatrix_equiv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (traceNorm_kronecker_le_mul _ _).trans ?_
      rw [traceNorm_single_self, one_mul]
      have := hd r
      unfold traceDist at this
      linarith
    unfold traceDist
    rw [hdiff]
    have hcard : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    calc traceNorm (∑ r, c2 • reindexMap e
          (Matrix.single (s + r) (s + r) 1 ⊗ₖ (σ - C.secretState x y r))) / 2
        ≤ (∑ _r : G, (Fintype.card G : ℝ)⁻¹ * (2 * δ)) / 2 :=
          div_le_div_of_nonneg_right ((traceNorm_sum_le _ _).trans
            (Finset.sum_le_sum fun r _ => hterm r)) (by norm_num)
      _ = δ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

/-- **`thm:CDQSprimearbitrary`**: the classical one-time pad turns a CDQS' protocol hiding every
key `r ∈ G` into one hiding every secret `s ∈ G`, with the same errors and resource. -/
theorem cdqsPrime_arbitrary {f : X → Y → Bool} {ε δ : ℝ} (hc : C.CorrectC f ε)
    (hs : C.SecureC f δ) :
    (classicalPad C).CorrectC f ε ∧ (classicalPad C).SecureC f δ ∧
      (classicalPad C).resource = C.resource :=
  ⟨classicalPad_correct C hc, classicalPad_secure C hs, rfl⟩

end NLQC.Papers.BluhmComplexity
