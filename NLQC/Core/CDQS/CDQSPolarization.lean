module

public import NLQC.Core.CDQS.CDQSPad
public import NLQC.Core.CDQS.CDQSPar
public import NLQC.Core.CDQS.CDSToCDQS
public import NLQC.Core.Protocols.ControlledDilation

@[expose] public section

/-!
# Polarization of one-bit CDQS' protocols and CDQS amplification
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Core.Broadcast
open scoped Kronecker ComplexOrder

namespace CDQS

variable {X Y S : Type} [Fintype S] [DecidableEq S]

/-! ### Randomized classical pre-processing of the secret -/

section RandPre

variable {S' R : Type} [Fintype S'] [DecidableEq S'] [Fintype R] [DecidableEq R]

/-- Alice's pre-processed encoder: `|s'⟩|r_A⟩ ↦ |R|^{-1/2} Σ_r A(|g s' r⟩|r_A⟩) ⊗ |s', r⟩`, the
classical secret and the random string kept in her discarded register. -/
noncomputable def randPreEncA {MA EA RA : Type} (g : S' → R → S)
    (A : Matrix (MA × EA) (S × RA) ℂ) : Matrix (MA × (EA × (S' × R))) (S' × RA) ℂ :=
  Matrix.of fun p q => if p.2.2.1 = q.1 then invSqrtDim R * A (p.1, p.2.1) (g q.1 p.2.2.2, q.2)
    else 0

omit [Fintype S] [DecidableEq R] in
theorem isIsometry_randPreEncA {MA EA RA : Type} [Fintype MA] [Fintype EA] [Fintype RA]
    [DecidableEq RA] [Nonempty R] (g : S' → R → S) {A : Matrix (MA × EA) (S × RA) ℂ}
    (hA : IsIsometry A) : IsIsometry (randPreEncA g A) := by
  unfold IsIsometry at hA ⊢
  have hAe : ∀ s ra1 ra2, ∑ ma, ∑ ea, star (A (ma, ea) (s, ra1)) * A (ma, ea) (s, ra2) =
      if ra1 = ra2 then 1 else 0 := fun s ra1 ra2 => by
    have := congrFun (congrFun hA (s, ra1)) (s, ra2)
    simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] using this
  have hc : invSqrtDim R * invSqrtDim R * (Fintype.card R : ℂ) = 1 := by
    rw [invSqrtDim_mul_self, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]
  ext q1 q2
  obtain ⟨s1, ra1⟩ := q1
  obtain ⟨s2, ra2⟩ := q2
  have e : ∀ (ma : MA) (ea : EA) (t : S') (r : R),
      star (randPreEncA g A (ma, (ea, (t, r))) (s1, ra1)) *
        randPreEncA g A (ma, (ea, (t, r))) (s2, ra2) =
      if t = s1 ∧ s1 = s2 then invSqrtDim R * invSqrtDim R *
        (star (A (ma, ea) (g s1 r, ra1)) * A (ma, ea) (g s1 r, ra2)) else 0 := by
    intro ma ea t r
    simp only [randPreEncA, Matrix.of_apply]
    by_cases h1 : t = s1
    · subst h1
      by_cases h2 : t = s2
      · subst h2; simp only [↓reduceIte, and_self, star_mul', star_invSqrtDim]; ring
      · simp [h2]
    · simp [h1]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, Fintype.sum_prod_type, e]
  by_cases hs : s1 = s2
  · subst hs
    set G : MA → EA → R → ℂ := fun ma ea r =>
      star (A (ma, ea) (g s1 r, ra1)) * A (ma, ea) (g s1 r, ra2) with hG
    have hA1 : ∀ (ma : MA) (ea : EA), (∑ t : S', ∑ r : R,
        if t = s1 ∧ s1 = s1 then invSqrtDim R * invSqrtDim R * G ma ea r else 0) =
        ∑ r : R, invSqrtDim R * invSqrtDim R * G ma ea r := fun ma ea => by
      rw [Finset.sum_eq_single s1 (fun b _ hb => by simp [hb]) (by simp)]
      simp
    calc (∑ ma : MA, ∑ ea : EA, ∑ t : S', ∑ r : R,
          if t = s1 ∧ s1 = s1 then invSqrtDim R * invSqrtDim R * G ma ea r else 0)
        = ∑ ma : MA, ∑ ea : EA, ∑ r : R, invSqrtDim R * invSqrtDim R * G ma ea r :=
          Finset.sum_congr rfl fun ma _ => Finset.sum_congr rfl fun ea _ => hA1 ma ea
      _ = ∑ ma : MA, ∑ r : R, ∑ ea : EA, invSqrtDim R * invSqrtDim R * G ma ea r :=
          Finset.sum_congr rfl fun ma _ => Finset.sum_comm
      _ = ∑ r : R, ∑ ma : MA, ∑ ea : EA, invSqrtDim R * invSqrtDim R * G ma ea r :=
          Finset.sum_comm
      _ = ∑ r : R, invSqrtDim R * invSqrtDim R * ∑ ma : MA, ∑ ea : EA, G ma ea r := by
          simp only [Finset.mul_sum]
      _ = _ := by
          simp only [hG, hAe, Matrix.one_apply, Prod.mk.injEq, true_and]
          by_cases h2 : ra1 = ra2
          · simp only [h2, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]
            rw [mul_comm, hc]
          · simp [h2]
  · simp [hs]

/-- **Randomized classical pre-processing**: on the classical secret `s'`, Alice draws `r`
uniformly from `R` and runs `C` on the secret `g s' r` (both kept in her discarded register).
The resource and the messages are those of `C`. -/
@[reducible] noncomputable def randPre [Nonempty R] (C : CDQS X Y S) (g : S' → R → S) :
    CDQS X Y S' where
  RA := C.RA
  RB := C.RB
  MA := C.MA
  MB := C.MB
  EA := C.EA × (S' × R)
  EB := C.EB
  resource := C.resource
  resource_unit := C.resource_unit
  encA x := randPreEncA g (C.encA x)
  encB := C.encB
  encA_isometry x := isIsometry_randPreEncA g (C.encA_isometry x)
  encB_isometry := C.encB_isometry

variable [Nonempty R]

theorem randPre_stine_apply (C : CDQS X Y S) (g : S' → R → S) (x : X) (y : Y)
    (m : C.MA × C.MB) (ea : C.EA) (t : S') (r : R) (eb : C.EB) (s : S') :
    (C.randPre g).stine x y (m, ((ea, (t, r)), eb)) s =
      if t = s then invSqrtDim R * C.stine x y (m, (ea, eb)) (g s r) else 0 := by
  obtain ⟨ma, mb⟩ := m
  rw [stine_apply, stine_apply]
  change ∑ ra, ∑ rb, randPreEncA g (C.encA x) (ma, (ea, (t, r))) (s, ra) * C.encB y (mb, eb) rb *
    C.resource (ra, rb) = _
  simp only [randPreEncA, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ra _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun rb _ => ?_
    ring
  · simp

/-- **The messages of a pre-processed protocol**: `ρ'_M(s') = |R|⁻¹ Σ_r ρ_M(g s' r)`. -/
theorem secretState_randPre (C : CDQS X Y S) (g : S' → R → S) (x : X) (y : Y) (s : S') :
    (C.randPre g).secretState x y s =
      ((Fintype.card R : ℂ)⁻¹) • ∑ r, C.secretState x y (g s r) := by
  ext m m'
  rw [secretState_apply (C.randPre g)]
  simp only [Matrix.smul_apply, Matrix.sum_apply, secretState_apply, smul_eq_mul,
    Fintype.sum_prod_type, Finset.mul_sum]
  change ∑ ea, ∑ t : S', ∑ r : R, ∑ eb, (C.randPre g).stine x y (m, ((ea, (t, r)), eb)) s *
    star ((C.randPre g).stine x y (m', ((ea, (t, r)), eb)) s) = _
  have hst : ∀ (mm : (C.randPre g).MA × (C.randPre g).MB) (ea : C.EA) (t : S') (r : R)
      (eb : C.EB), (C.randPre g).stine x y (mm, ((ea, (t, r)), eb)) s =
        if t = s then invSqrtDim R * C.stine x y (mm, (ea, eb)) (g s r) else 0 :=
    fun mm ea t r eb => randPre_stine_apply C g x y mm ea t r eb s
  simp only [hst]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ea _ =>
    Finset.sum_congr rfl fun eb _ => ?_
  simp only [↓reduceIte, star_mul', star_invSqrtDim]
  have h := invSqrtDim_mul_self (ι := R)
  calc invSqrtDim R * C.stine x y (m, (ea, eb)) (g s r) *
        (invSqrtDim R * star (C.stine x y (m', (ea, eb)) (g s r)))
      = (invSqrtDim R * invSqrtDim R) * (C.stine x y (m, (ea, eb)) (g s r) *
          star (C.stine x y (m', (ea, eb)) (g s r))) := by ring
    _ = _ := by rw [h]

end RandPre

/-! ### Classical post-processing and product decoders -/

section Decoders

/-- **Classical post-processing** of a decoder output: read it in the computational basis
and output `h t`. -/
noncomputable def postMap {T T' : Type} [Fintype T] [DecidableEq T] [DecidableEq T']
    (h : T → T') :
    Matrix T T ℂ →ₗ[ℂ] Matrix T' T' ℂ :=
  measureMap (fun t : T => (Pi.single t 1 : T → ℂ)) h

omit [Fintype S] [DecidableEq S] in
theorem isChannel_postMap {T T' : Type} [Fintype T] [DecidableEq T] [Fintype T']
    [DecidableEq T'] (h : T → T') : IsChannel (postMap h) :=
  isChannel_measureMap h CDS.sum_single_mul_star

omit [Fintype S] [DecidableEq S] in
theorem postMap_apply_self {T T' : Type} [Fintype T] [DecidableEq T] [DecidableEq T']
    (h : T → T') (Z : Matrix T T ℂ) (s : T') :
    postMap h Z s s = ∑ t, if h t = s then Z t t else 0 := by
  rw [postMap, measureMap_apply]
  simp only [↓reduceIte, CDS.qform_single_one]

variable {S' : Type} [Fintype S'] [DecidableEq S']

/-- **The product decoder** of a parallel composition. -/
noncomputable def parDec (C : CDQS X Y S) (C' : CDQS X Y S') {T T' : Type} [Fintype T]
    [DecidableEq T] [Fintype T'] [DecidableEq T']
    (D : Matrix (C.MA × C.MB) (C.MA × C.MB) ℂ →ₗ[ℂ] Matrix T T ℂ)
    (D' : Matrix (C'.MA × C'.MB) (C'.MA × C'.MB) ℂ →ₗ[ℂ] Matrix T' T' ℂ) :
    Matrix ((C.par C').MA × (C.par C').MB) ((C.par C').MA × (C.par C').MB) ℂ →ₗ[ℂ]
      Matrix (T × T') (T × T') ℂ :=
  (kronMap D D').comp (reindexMap (parMsgEquiv C C'))

theorem isChannel_parDec (C : CDQS X Y S) (C' : CDQS X Y S') {T T' : Type} [Fintype T]
    [DecidableEq T] [Fintype T'] [DecidableEq T']
    {D : Matrix (C.MA × C.MB) (C.MA × C.MB) ℂ →ₗ[ℂ] Matrix T T ℂ}
    {D' : Matrix (C'.MA × C'.MB) (C'.MA × C'.MB) ℂ →ₗ[ℂ] Matrix T' T' ℂ}
    (hD : IsChannel D) (hD' : IsChannel D') : IsChannel (parDec C C' D D') :=
  (hD.kronMap hD').comp (isChannel_reindexMap _)

theorem parDec_secretState (C : CDQS X Y S) (C' : CDQS X Y S') {T T' : Type} [Fintype T]
    [DecidableEq T] [Fintype T'] [DecidableEq T']
    (D : Matrix (C.MA × C.MB) (C.MA × C.MB) ℂ →ₗ[ℂ] Matrix T T ℂ)
    (D' : Matrix (C'.MA × C'.MB) (C'.MA × C'.MB) ℂ →ₗ[ℂ] Matrix T' T' ℂ) (x : X) (y : Y)
    (s : S) (s' : S') :
    parDec C C' D D' ((C.par C').secretState x y (s, s')) =
      D (C.secretState x y s) ⊗ₖ D' (C'.secretState x y s') := by
  rw [parDec, LinearMap.comp_apply, secretState_par]
  have e : reindexMap (parMsgEquiv C C') (reindexMap (parMsgEquiv C C').symm
      (C.secretState x y s ⊗ₖ C'.secretState x y s')) =
        C.secretState x y s ⊗ₖ C'.secretState x y s' := by
    ext p q; simp
  rw [e, kronMap_kronecker]

/-- The diagonal of a decoded state is a probability vector. -/
theorem decoded_diag {T : Type} [Fintype T] [DecidableEq T] (C : CDQS X Y S)
    {D : Matrix (C.MA × C.MB) (C.MA × C.MB) ℂ →ₗ[ℂ] Matrix T T ℂ} (hD : IsChannel D)
    (x : X) (y : Y) (s : S) (t : T) :
    0 ≤ (D (C.secretState x y s) t t).re ∧ (D (C.secretState x y s) t t).re ≤ 1 ∧
      D (C.secretState x y s) t t = ((D (C.secretState x y s) t t).re : ℂ) := by
  have hρ := C.density_secretState x y s
  obtain ⟨h0, h1, him⟩ := re_diag_le_one (hD.posSemidef hρ.1) (by rw [hD.trace_eq, hρ.2]) t
  exact ⟨h0, h1, Complex.ext (by simp) (by simp [him])⟩

theorem decoded_sum_fin2 (C : CDQS X Y S)
    {D : Matrix (C.MA × C.MB) (C.MA × C.MB) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hD : IsChannel D) (x : X) (y : Y) (s : S) :
    (D (C.secretState x y s) 0 0).re + (D (C.secretState x y s) 1 1).re = 1 := by
  have hρ := C.density_secretState x y s
  have h := congrArg Complex.re (show trace (D (C.secretState x y s)) = 1 by
    rw [hD.trace_eq, hρ.2])
  simpa [Matrix.trace, Fin.sum_univ_two] using h

end Decoders

/-! ### Security and convexity -/

section Secure

variable {S' R : Type} [Fintype S'] [DecidableEq S'] [Fintype R] [DecidableEq R] [Nonempty R]

/-- **Pre-processing keeps security** (convexity of the trace distance). -/
theorem SecureC.randPre {C : CDQS X Y S} {f : X → Y → Bool} {δ : ℝ} (h : C.SecureC f δ)
    (g : S' → R → S) : (C.randPre g).SecureC f δ := by
  intro x y hf
  obtain ⟨σ, hσ, hσ1, hd⟩ := h x y hf
  refine ⟨σ, hσ, hσ1, fun s => ?_⟩
  rw [secretState_randPre]
  have hc : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have e : σ - ((Fintype.card R : ℂ)⁻¹) • ∑ r, C.secretState x y (g s r) =
      ((Fintype.card R : ℂ)⁻¹) • ∑ r, (σ - C.secretState x y (g s r)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hc.ne'), one_smul]
  unfold traceDist
  rw [e, traceNorm_smul]
  have hs := traceNorm_sum_le Finset.univ (fun r => σ - C.secretState x y (g s r))
  have hb : ∑ r, traceNorm (σ - C.secretState x y (g s r)) ≤ Fintype.card R * (2 * δ) := by
    have := Finset.sum_le_sum (s := Finset.univ) fun r _ => show
      traceNorm (σ - C.secretState x y (g s r)) ≤ 2 * δ by
        have := hd (g s r); unfold traceDist at this; linarith
    simpa using this
  rw [norm_inv, Complex.norm_natCast]
  calc (Fintype.card R : ℝ)⁻¹ * traceNorm (∑ r, (σ - C.secretState x y (g s r))) / 2
      ≤ (Fintype.card R : ℝ)⁻¹ * (Fintype.card R * (2 * δ)) / 2 := by
        gcongr; exact hs.trans hb
    _ = δ := by field_simp

end Secure

/-! ### XOR sharing of a one-bit secret -/

section Xor

/-- **XOR sharing** over two instances: the secret bit `s` becomes the shares `(r, s + r)`
for a uniform bit `r`. -/
@[reducible] noncomputable def xorAmp (C : CDQS X Y (Fin 2)) : CDQS X Y (Fin 2) :=
  (C.par C).randPre (fun s r : Fin 2 => (r, s + r))

theorem xorAmp_bound {u v e : ℝ} (hu : 1 - e ≤ u) (hv : 1 - e ≤ v) (he : e ≤ 1 / 2) :
    1 - (2 * e - 2 * e ^ 2) ≤ u * v + (1 - u) * (1 - v) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hv),
    mul_nonneg (sub_nonneg.2 hu) (show 0 ≤ 1 - 2 * e by linarith),
    mul_nonneg (sub_nonneg.2 hv) (show 0 ≤ 1 - 2 * e by linarith)]

/-- **Correctness of XOR sharing**: the referee decodes both shares and adds them; failure
probability `2e - 2e²` (the shares fail independently). -/
theorem CorrectC.xorAmp {C : CDQS X Y (Fin 2)} {f : X → Y → Bool} {e : ℝ} (h : C.CorrectC f e)
    (he : e ≤ 1 / 2) : C.xorAmp.CorrectC f (2 * e - 2 * e ^ 2) := by
  intro x y hf
  obtain ⟨D, hD, hs⟩ := h x y hf
  refine ⟨(postMap (fun t : Fin 2 × Fin 2 => t.1 + t.2)).comp (parDec C C D D),
    (isChannel_postMap _).comp (isChannel_parDec C C hD hD), fun s => ?_⟩
  set a : Fin 2 → Fin 2 → ℝ := fun r t => (D (C.secretState x y r) t t).re with ha
  have hre : ∀ r t, D (C.secretState x y r) t t = (a r t : ℂ) := fun r t =>
    (decoded_diag C hD x y r t).2.2
  have hsum : ∀ r, a r 0 + a r 1 = 1 := fun r => decoded_sum_fin2 C hD x y r
  have hok : ∀ r, 1 - e ≤ a r r := fun r => hs r
  have hρ : C.xorAmp.secretState x y s =
      ((Fintype.card (Fin 2) : ℂ)⁻¹) • ∑ r : Fin 2, (C.par C).secretState x y (r, s + r) :=
    secretState_randPre (C.par C) _ x y s
  rw [LinearMap.comp_apply, hρ, map_smul, map_sum, Fin.sum_univ_two, parDec_secretState,
    parDec_secretState]
  simp only [Matrix.smul_apply, Matrix.add_apply, postMap_apply_self,
    kroneckerMap_apply, hre, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.card_fin]
  have h0 := hsum 0
  have h1 := hsum 1
  have k0 := hok 0
  have k1 := hok 1
  have b00 := xorAmp_bound k0 k0 he
  have b01 := xorAmp_bound k0 k1 he
  have b11 := xorAmp_bound k1 k1 he
  have e01 : a 0 1 = 1 - a 0 0 := by linarith
  have e10 : a 1 0 = 1 - a 1 1 := by linarith
  fin_cases s <;> simp [e01, e10] <;> nlinarith

/-- A `δ`-secure one-bit protocol has `‖ρ_M(0) - ρ_M(1)‖₁ ≤ 4δ`. -/
theorem SecureC.traceNorm_sub_le {C : CDQS X Y (Fin 2)} {f : X → Y → Bool} {δ : ℝ}
    (h : C.SecureC f δ) {x : X} {y : Y} (hf : f x y = false) :
    traceNorm (C.secretState x y 0 - C.secretState x y 1) ≤ 4 * δ := by
  obtain ⟨σ, -, -, hd⟩ := h x y hf
  have h1 := traceDist_triangle (C.secretState x y 0) σ (C.secretState x y 1)
  have h0 := hd 0
  rw [traceDist_comm] at h0
  have h1' := hd 1
  unfold traceDist at h1 h0 h1'
  linarith

/-- A one-bit protocol with `‖ρ_M(0) - ρ_M(1)‖₁ ≤ β` is `β/4`-secure (simulator: the
average). -/
theorem secureC_of_traceNorm_sub_le {C : CDQS X Y (Fin 2)} {f : X → Y → Bool} {β : ℝ}
    (h : ∀ x y, f x y = false → traceNorm (C.secretState x y 0 - C.secretState x y 1) ≤ β) :
    C.SecureC f (β / 4) := by
  intro x y hf
  have hρ0 := C.density_secretState x y 0
  have hρ1 := C.density_secretState x y 1
  refine ⟨(1 / 2 : ℂ) • (C.secretState x y 0 + C.secretState x y 1), ?_, ?_, fun s => ?_⟩
  · exact (hρ0.1.add hρ1.1).smul (by rw [Complex.nonneg_iff]; norm_num)
  · rw [trace_smul, trace_add, hρ0.2, hρ1.2]; norm_num
  · have hb := h x y hf
    unfold traceDist
    fin_cases s
    · have e : (1 / 2 : ℂ) • (C.secretState x y 0 + C.secretState x y 1) - C.secretState x y 0 =
          (-(1 / 2 : ℂ)) • (C.secretState x y 0 - C.secretState x y 1) := by
        rw [smul_add, smul_sub]; abel_nf; module
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e, traceNorm_smul]
      norm_num
      linarith
    · have e : (1 / 2 : ℂ) • (C.secretState x y 0 + C.secretState x y 1) - C.secretState x y 1 =
          (1 / 2 : ℂ) • (C.secretState x y 0 - C.secretState x y 1) := by
        module
      simp only [Fin.mk_one, Fin.isValue]
      rw [e, traceNorm_smul]
      norm_num
      linarith

/-- **Security of XOR sharing**: `‖ρ'(0) - ρ'(1)‖₁ = ½ ‖(ρ(0) - ρ(1)) ⊗ (ρ(0) - ρ(1))‖₁`, so a
`δ`-secure protocol gives a `2δ²`-secure one. -/
theorem SecureC.xorAmp {C : CDQS X Y (Fin 2)} {f : X → Y → Bool} {δ : ℝ} (h : C.SecureC f δ) :
    C.xorAmp.SecureC f (2 * δ ^ 2) := by
  have key : ∀ x y, f x y = false → traceNorm (C.xorAmp.secretState x y 0 -
      C.xorAmp.secretState x y 1) ≤ 8 * δ ^ 2 := by
    intro x y hf
    have hρ : ∀ s : Fin 2, C.xorAmp.secretState x y s =
        ((Fintype.card (Fin 2) : ℂ)⁻¹) • ∑ r : Fin 2, (C.par C).secretState x y (r, s + r) :=
      fun s => secretState_randPre (C.par C) _ x y s
    set Δ := C.secretState x y 0 - C.secretState x y 1
    have e : C.xorAmp.secretState x y 0 - C.xorAmp.secretState x y 1 =
        (1 / 2 : ℂ) • reindexMap (parMsgEquiv C C).symm (Δ ⊗ₖ Δ) := by
      rw [hρ, hρ]
      simp only [Fin.sum_univ_two, secretState_par, Fintype.card_fin]
      ext p q
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, reindexMap_apply,
        Matrix.submatrix_apply, kroneckerMap_apply, Δ, smul_eq_mul]
      norm_num
      ring
    have hΔ := h.traceNorm_sub_le hf
    rw [e, traceNorm_smul, reindexMap_apply, traceNorm_submatrix_equiv]
    have hk := traceNorm_kronecker_le_mul Δ Δ
    have hn := traceNorm_nonneg Δ
    norm_num
    nlinarith
  have := secureC_of_traceNorm_sub_le key
  rwa [show 8 * δ ^ 2 / 4 = 2 * δ ^ 2 by ring] at this

end Xor

/-! ### Repetition with majority vote -/

section Maj

/-- The majority of three bits. -/
def maj3 (t : Fin 2 × (Fin 2 × Fin 2)) : Fin 2 := if t.1 = t.2.1 then t.1 else t.2.2

/-- **Repetition** over three instances, decoded by majority vote. -/
@[reducible] noncomputable def majAmp (C : CDQS X Y (Fin 2)) : CDQS X Y (Fin 2) :=
  (C.par (C.par C)).randPre (fun (s : Fin 2) (_ : Unit) => (s, (s, s)))

theorem majAmp_bound {u e : ℝ} (hu : 1 - e ≤ u) (hu1 : u ≤ 1) (he : e ≤ 1) :
    1 - (3 * e ^ 2 - 2 * e ^ 3) ≤ 3 * u ^ 2 - 2 * u ^ 3 := by
  have hp : 0 ≤ 1 - e := by linarith
  have hk : 0 ≤ 3 * (u + (1 - e)) - 2 * (u ^ 2 + u * (1 - e) + (1 - e) ^ 2) := by
    nlinarith [mul_nonneg hp (sub_nonneg.2 hu1), mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hu),
      mul_nonneg hp (show 0 ≤ e by nlinarith), mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hu)]
  nlinarith [mul_nonneg (sub_nonneg.2 hu) hk]

/-- **Correctness of repetition**: majority vote fails with probability `3e² - 2e³`. -/
theorem CorrectC.majAmp {C : CDQS X Y (Fin 2)} {f : X → Y → Bool} {e : ℝ} (h : C.CorrectC f e)
    (he : e ≤ 1) : C.majAmp.CorrectC f (3 * e ^ 2 - 2 * e ^ 3) := by
  intro x y hf
  obtain ⟨D, hD, hs⟩ := h x y hf
  refine ⟨(postMap maj3).comp (parDec C (C.par C) D (parDec C C D D)),
    (isChannel_postMap _).comp (isChannel_parDec C (C.par C) hD (isChannel_parDec C C hD hD)),
    fun s => ?_⟩
  set a : Fin 2 → Fin 2 → ℝ := fun r t => (D (C.secretState x y r) t t).re with ha
  have hre : ∀ r t, D (C.secretState x y r) t t = (a r t : ℂ) := fun r t =>
    (decoded_diag C hD x y r t).2.2
  have hsum : ∀ r, a r 0 + a r 1 = 1 := fun r => decoded_sum_fin2 C hD x y r
  have hok : ∀ r, 1 - e ≤ a r r := fun r => hs r
  have hle : ∀ r t, a r t ≤ 1 := fun r t => (decoded_diag C hD x y r t).2.1
  have hρ : C.majAmp.secretState x y s =
      ((Fintype.card Unit : ℂ)⁻¹) • ∑ _r : Unit, (C.par (C.par C)).secretState x y (s, (s, s)) :=
    secretState_randPre (C.par (C.par C)) _ x y s
  rw [LinearMap.comp_apply, hρ, map_smul, map_sum, Finset.univ_unique, Finset.sum_singleton,
    parDec_secretState, parDec_secretState]
  simp only [Matrix.smul_apply, postMap_apply_self, kroneckerMap_apply, hre,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.card_unit, maj3]
  have b0 := majAmp_bound (hok 0) (hle 0 0) he
  have b1 := majAmp_bound (hok 1) (hle 1 1) he
  have e01 : a 0 1 = 1 - a 0 0 := by linarith [hsum 0]
  have e10 : a 1 0 = 1 - a 1 1 := by linarith [hsum 1]
  fin_cases s <;> simp [e01, e10] <;> nlinarith

/-- **Security of repetition**: trace distances add. -/
theorem SecureC.majAmp {C : CDQS X Y (Fin 2)} {f : X → Y → Bool} {δ : ℝ} (h : C.SecureC f δ) :
    C.majAmp.SecureC f (3 * δ) := by
  have := (h.par (h.par h)).randPre (fun (s : Fin 2) (_ : Unit) => (s, (s, s)))
  rwa [show δ + (δ + δ) = 3 * δ by ring] at this

end Maj

/-! ### One polarization round and its iteration -/

section Round

/-- **One polarization round**: XOR sharing over two instances, then repetition of the result
over three (six instances of `C`). -/
@[reducible] noncomputable def polarRound (C : CDQS X Y (Fin 2)) : CDQS X Y (Fin 2) :=
  C.xorAmp.majAmp

/-- The error map of one round: `e ↦ 3x² - 2x³` with `x = 2e - 2e²`. -/
def polarErr (e : ℝ) : ℝ := 3 * (2 * e - 2 * e ^ 2) ^ 2 - 2 * (2 * e - 2 * e ^ 2) ^ 3

theorem CorrectC.polarRound {C : CDQS X Y (Fin 2)} {f : X → Y → Bool} {e : ℝ}
    (h : C.CorrectC f e) (he : e ≤ 1 / 2) : C.polarRound.CorrectC f (polarErr e) :=
  (h.xorAmp he).majAmp (by nlinarith [sq_nonneg (2 * e - 1)])

theorem SecureC.polarRound {C : CDQS X Y (Fin 2)} {f : X → Y → Bool} {δ : ℝ}
    (h : C.SecureC f δ) : C.polarRound.SecureC f (6 * δ ^ 2) := by
  have := h.xorAmp.majAmp
  rwa [show 3 * (2 * δ ^ 2) = 6 * δ ^ 2 by ring] at this

/-- `d` polarization rounds (`6^d` instances). -/
noncomputable def polarIter (C : CDQS X Y (Fin 2)) : ℕ → CDQS X Y (Fin 2)
  | 0 => C
  | d + 1 => (polarIter C d).polarRound

end Round

/-! ### Monotonicity, relabelling and many-bit secrets -/

section Many

theorem CorrectC.mono {C : CDQS X Y S} {f : X → Y → Bool} {ε ε' : ℝ} (h : C.CorrectC f ε)
    (hε : ε ≤ ε') : C.CorrectC f ε' := fun x y hf => by
  obtain ⟨D, hD, hs⟩ := h x y hf
  exact ⟨D, hD, fun s => (hs s).trans' (by linarith)⟩

theorem SecureC.mono {C : CDQS X Y S} {f : X → Y → Bool} {δ δ' : ℝ} (h : C.SecureC f δ)
    (hδ : δ ≤ δ') : C.SecureC f δ' := fun x y hf => by
  obtain ⟨σ, hσ, hσ1, hd⟩ := h x y hf
  exact ⟨σ, hσ, hσ1, fun s => (hd s).trans hδ⟩


theorem Correct.mono' {C : CDQS X Y S} {f : X → Y → Bool} {ε ε' : ℝ} (h : C.Correct f ε)
    (hε : ε ≤ ε') : C.Correct f ε' := fun x y hf => by
  obtain ⟨D, hD, he⟩ := h x y hf
  exact ⟨D, hD, he.trans hε⟩

theorem Secure.mono' {C : CDQS X Y S} {f : X → Y → Bool} {δ δ' : ℝ} (h : C.Secure f δ)
    (hδ : δ ≤ δ') : C.Secure f δ' := fun x y hf => by
  obtain ⟨σ, hσ, hσ1, he⟩ := h x y hf
  exact ⟨σ, hσ, hσ1, he.trans hδ⟩

variable {S' : Type} [Fintype S'] [DecidableEq S']

/-- Relabel the classical secret along `e : S' ≃ S`. -/
@[reducible] noncomputable def relabelSecret (C : CDQS X Y S) (e : S' ≃ S) : CDQS X Y S' :=
  C.randPre (fun s (_ : Unit) => e s)

theorem CorrectC.relabelSecret {C : CDQS X Y S} {f : X → Y → Bool} {ε : ℝ}
    (h : C.CorrectC f ε) (e : S' ≃ S) : (C.relabelSecret e).CorrectC f ε := by
  intro x y hf
  obtain ⟨D, hD, hs⟩ := h x y hf
  refine ⟨(postMap e.symm).comp D, (isChannel_postMap _).comp hD, fun s => ?_⟩
  have hρ : (C.relabelSecret e).secretState x y s =
      ((Fintype.card Unit : ℂ)⁻¹) • ∑ _r : Unit, C.secretState x y (e s) :=
    secretState_randPre C _ x y s
  rw [LinearMap.comp_apply, hρ, Finset.univ_unique, Finset.sum_singleton, Fintype.card_unit,
    Nat.cast_one, inv_one, one_smul, postMap_apply_self]
  rw [Finset.sum_eq_single (e s) (fun t _ ht => by
    simp only [ite_eq_right_iff]
    intro h'
    exact absurd (by rw [← h', Equiv.apply_symm_apply]) ht) (by simp)]
  simpa using hs (e s)

theorem SecureC.relabelSecret {C : CDQS X Y S} {f : X → Y → Bool} {δ : ℝ}
    (h : C.SecureC f δ) (e : S' ≃ S) : (C.relabelSecret e).SecureC f δ :=
  h.randPre _

/-- **`n + 1` independent bits**: parallel instances of a one-bit protocol. -/
noncomputable def bitPow (B : CDQS X Y (Fin 2)) : (n : ℕ) → CDQS X Y (Fin (n + 1) → Fin 2)
  | 0 => B.relabelSecret (Equiv.funUnique (Fin 1) (Fin 2))
  | n + 1 => (B.par (bitPow B n)).relabelSecret (Fin.consEquiv fun _ => Fin 2).symm

theorem CorrectC.bitPow {B : CDQS X Y (Fin 2)} {f : X → Y → Bool} {ε : ℝ}
    (h : B.CorrectC f ε) : ∀ n, (B.bitPow n).CorrectC f ((n + 1) * ε)
  | 0 => (h.relabelSecret (Equiv.funUnique (Fin 1) (Fin 2))).mono (by norm_num)
  | n + 1 => by
    have := (h.par (h.bitPow n)).relabelSecret (Fin.consEquiv fun _ => Fin 2).symm
    refine this.mono (le_of_eq ?_)
    push_cast; ring

theorem SecureC.bitPow {B : CDQS X Y (Fin 2)} {f : X → Y → Bool} {δ : ℝ}
    (h : B.SecureC f δ) : ∀ n, (B.bitPow n).SecureC f ((n + 1) * δ)
  | 0 => (h.relabelSecret (Equiv.funUnique (Fin 1) (Fin 2))).mono (by norm_num)
  | n + 1 => by
    have := (h.par (h.bitPow n)).relabelSecret (Fin.consEquiv fun _ => Fin 2).symm
    refine this.mono (le_of_eq ?_)
    push_cast; ring

end Many

/-! ### Register counts -/

section Cost

/-- Total resource dimension `|R_A| |R_B|`. -/
def resCard (C : CDQS X Y S) : ℕ := Fintype.card C.RA * Fintype.card C.RB

/-- Total message dimension `|M_A| |M_B|`. -/
def msgCard (C : CDQS X Y S) : ℕ := Fintype.card C.MA * Fintype.card C.MB

variable {S' R : Type} [Fintype S'] [DecidableEq S'] [Fintype R] [DecidableEq R] [Nonempty R]

theorem resCard_par (C : CDQS X Y S) (C' : CDQS X Y S') :
    resCard (C.par C') = resCard C * resCard C' := by
  simp only [resCard, Fintype.card_prod]; ring

theorem msgCard_par (C : CDQS X Y S) (C' : CDQS X Y S') :
    msgCard (C.par C') = msgCard C * msgCard C' := by
  simp only [msgCard, Fintype.card_prod]; ring

theorem resCard_randPre (C : CDQS X Y S) (g : S' → R → S) :
    resCard (C.randPre g) = resCard C := rfl

theorem msgCard_randPre (C : CDQS X Y S) (g : S' → R → S) :
    msgCard (C.randPre g) = msgCard C := rfl

theorem resCard_polarIter (C : CDQS X Y (Fin 2)) :
    ∀ d, resCard (C.polarIter d) = resCard C ^ (6 ^ d)
  | 0 => by simp [polarIter]
  | d + 1 => by
    change resCard ((((C.polarIter d).par (C.polarIter d)).randPre _).par
      ((((C.polarIter d).par (C.polarIter d)).randPre _).par
        (((C.polarIter d).par (C.polarIter d)).randPre _))) = _
    simp only [resCard_par, resCard_randPre, resCard_polarIter C d]
    ring

theorem msgCard_polarIter (C : CDQS X Y (Fin 2)) :
    ∀ d, msgCard (C.polarIter d) = msgCard C ^ (6 ^ d)
  | 0 => by simp [polarIter]
  | d + 1 => by
    change msgCard ((((C.polarIter d).par (C.polarIter d)).randPre _).par
      ((((C.polarIter d).par (C.polarIter d)).randPre _).par
        (((C.polarIter d).par (C.polarIter d)).randPre _))) = _
    simp only [msgCard_par, msgCard_randPre, msgCard_polarIter C d]
    ring

theorem resCard_bitPow (B : CDQS X Y (Fin 2)) : ∀ n, resCard (B.bitPow n) = resCard B ^ (n + 1)
  | 0 => by simp [bitPow, resCard_randPre]
  | n + 1 => by
    change resCard ((B.par (B.bitPow n)).randPre _) = _
    rw [resCard_randPre, resCard_par, resCard_bitPow B n]
    ring

theorem msgCard_bitPow (B : CDQS X Y (Fin 2)) : ∀ n, msgCard (B.bitPow n) = msgCard B ^ (n + 1)
  | 0 => by simp [bitPow, msgCard_randPre]
  | n + 1 => by
    change msgCard ((B.par (B.bitPow n)).randPre _) = _
    rw [msgCard_randPre, msgCard_par, msgCard_bitPow B n]
    ring

end Cost

/-! ### Iterating the round: doubly exponential error decay -/

section Amplify

theorem polarErr_le_twelve_mul_sq {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1) :
    polarErr e ≤ 12 * e ^ 2 := by
  unfold polarErr
  have hx0 : 0 ≤ 2 * e - 2 * e ^ 2 := by nlinarith
  have hx : 2 * e - 2 * e ^ 2 ≤ 2 * e := by nlinarith
  nlinarith [pow_le_pow_left₀ hx0 hx 2, pow_nonneg hx0 3]

/-- **The tail of the iteration**: from `e ≤ u/12` and `δ ≤ v/6` with `u ≤ 1`, after `j` more
rounds `e ≤ u^{2^j}/12` and `δ ≤ v^{2^j}/6`. -/
theorem polarIter_tail {C : CDQS X Y (Fin 2)} {f : X → Y → Bool} {u v : ℝ}
    (hc : C.CorrectC f (u / 12)) (hs : C.SecureC f (v / 6)) (hu0 : 0 ≤ u) (hu : u ≤ 1) :
    ∀ j, (C.polarIter j).CorrectC f (u ^ 2 ^ j / 12) ∧
      (C.polarIter j).SecureC f (v ^ 2 ^ j / 6)
  | 0 => by simpa [polarIter] using And.intro hc hs
  | j + 1 => by
    obtain ⟨hcj, hsj⟩ := polarIter_tail hc hs hu0 hu j
    have hp0 : 0 ≤ u ^ 2 ^ j := pow_nonneg hu0 _
    have hp1 : u ^ 2 ^ j ≤ 1 := pow_le_one₀ hu0 hu
    have e2 : ∀ w : ℝ, w ^ 2 ^ (j + 1) = (w ^ 2 ^ j) ^ 2 := fun w => by
      rw [pow_succ, pow_mul]
    refine ⟨(hcj.polarRound (by linarith)).mono ?_, (hsj.polarRound).mono (le_of_eq ?_)⟩
    · refine (polarErr_le_twelve_mul_sq (by positivity) (by linarith)).trans (le_of_eq ?_)
      rw [e2]; ring
    · rw [e2]; ring

/-- **Three rounds from the constants `0.09`**: errors `1/25` and `1/12`. -/
theorem polarIter_three {C : CDQS X Y (Fin 2)} {f : X → Y → Bool}
    (hc : C.CorrectC f (9 / 100)) (hs : C.SecureC f (9 / 100)) :
    (C.polarIter 3).CorrectC f (1 / 25) ∧ (C.polarIter 3).SecureC f (1 / 12) := by
  have c1 := (hc.polarRound (by norm_num)).mono (show polarErr (9 / 100) ≤ 3 / 40 by
    unfold polarErr; norm_num)
  have c2 := (c1.polarRound (by norm_num)).mono (show polarErr (3 / 40) ≤ 3 / 50 by
    unfold polarErr; norm_num)
  have c3 := (c2.polarRound (by norm_num)).mono (show polarErr (3 / 50) ≤ 1 / 25 by
    unfold polarErr; norm_num)
  have s1 := (hs.polarRound).mono (show 6 * (9 / 100 : ℝ) ^ 2 ≤ 1 / 20 by norm_num)
  have s2 := (s1.polarRound).mono (show 6 * (1 / 20 : ℝ) ^ 2 ≤ 1 / 50 by norm_num)
  have s3 := (s2.polarRound).mono (show 6 * (1 / 50 : ℝ) ^ 2 ≤ 1 / 12 by norm_num)
  exact ⟨c3, s3⟩

/-- **The polarized bit**: `3 + j` rounds give errors `≤ 2^{-2^j}` from the constants `0.09`. -/
theorem polarBit_correct_secure {C : CDQS X Y (Fin 2)} {f : X → Y → Bool}
    (hc : C.CorrectC f (9 / 100)) (hs : C.SecureC f (9 / 100)) (j : ℕ) :
    ((C.polarIter 3).polarIter j).CorrectC f ((1 / 2) ^ 2 ^ j) ∧
      ((C.polarIter 3).polarIter j).SecureC f ((1 / 2) ^ 2 ^ j) := by
  obtain ⟨c3, s3⟩ := polarIter_three hc hs
  obtain ⟨c, s⟩ := polarIter_tail (u := 12 / 25) (v := 1 / 2)
    (c3.mono (by norm_num)) (s3.mono (by norm_num)) (by norm_num) (by norm_num) j
  have hp : (12 / 25 : ℝ) ^ 2 ^ j ≤ (1 / 2) ^ 2 ^ j :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ 2 ^ j := by positivity
  exact ⟨c.mono (by linarith), s.mono (by linarith)⟩

end Amplify

/-! ### `k`-qubit secrets -/

section Qubits

private theorem two_mul_le_two_pow_of_one_le {k : ℕ} (hk : 1 ≤ k) : 2 * k ≤ 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have := Nat.lt_two_pow_self (n := m)
  rw [pow_add, pow_one]
  omega

theorem two_mul_lt_two_pow_log {k : ℕ} : 2 * k < 2 ^ (Nat.log 2 k + 2) := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  rw [pow_succ] at this
  rw [pow_add]
  omega

/-- The amplified error: `2k · 2^{-2^j} ≤ 2^{-k}` for `2^j ≥ 2k`. -/
theorem amplified_err_le {k j : ℕ} (hk : 1 ≤ k) (hj : 2 * k ≤ 2 ^ j) :
    ((2 * k - 1 : ℕ) + 1 : ℝ) * (1 / 2) ^ 2 ^ j ≤ (1 / 2) ^ k := by
  have e1 : ((2 * k - 1 : ℕ) + 1 : ℝ) = 2 * k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1]
  have h1 : ((1 : ℝ) / 2) ^ 2 ^ j ≤ (1 / 2) ^ (2 * k) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have h2 : (2 * k : ℝ) ≤ 2 ^ k := by exact_mod_cast two_mul_le_two_pow_of_one_le hk
  have h3 : ((1 : ℝ) / 2) ^ (2 * k) * 2 ^ k = (1 / 2) ^ k := by
    rw [show 2 * k = k + k by ring, pow_add, mul_assoc, ← mul_pow]
    norm_num
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ 2 ^ j := by positivity
  calc (2 * k : ℝ) * (1 / 2) ^ 2 ^ j ≤ 2 ^ k * (1 / 2) ^ (2 * k) := by
        exact mul_le_mul h2 h1 h0 (by positivity)
    _ = (1 / 2) ^ k := by rw [mul_comm, h3]

/-- **CDQS amplification by polarization** (from CDQS' constants `0.09`): for every `k ≥ 1` a
CDQS for `k` qubits with errors `2^{-k}`, built from `216 · 6^{⌊log₂ k⌋ + 2} · 2k` instances of
`C` (one-time pad over `2k` polarized bits, each from `6^{⌊log₂ k⌋ + 5}` instances). -/
theorem exists_amplified {C : CDQS X Y (Fin 2)} {f : X → Y → Bool}
    (hc : C.CorrectC f (9 / 100)) (hs : C.SecureC f (9 / 100)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C' : CDQS X Y (Fin k → Fin 2), C'.Correct f ((1 / 2) ^ k) ∧ C'.Secure f ((1 / 2) ^ k) ∧
      resCard C' = resCard C ^ (216 * 6 ^ (Nat.log 2 k + 2) * (2 * k)) ∧
      msgCard C' = 2 ^ k * msgCard C ^ (216 * 6 ^ (Nat.log 2 k + 2) * (2 * k)) := by
  set j := Nat.log 2 k + 2 with hjdef
  set B := (C.polarIter 3).polarIter j
  obtain ⟨hcB, hsB⟩ := polarBit_correct_secure hc hs j
  set n := 2 * k - 1 with hn
  have hn1 : n + 1 = 2 * k := by omega
  have hcard : Fintype.card (ZMod (2 ^ k) × ZMod (2 ^ k)) = Fintype.card (Fin (n + 1) → Fin 2) := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, hn1]
    rw [← pow_add, two_mul]
  have hcardQ : Fintype.card (ZMod (2 ^ k)) = Fintype.card (Fin k → Fin 2) := by
    simp [ZMod.card]
  set P := (B.bitPow n).relabelSecret (Fintype.equivOfCardEq hcard)
  set E := (clockShiftBasis (2 ^ k)).reindex (Fintype.equivOfCardEq hcardQ)
  have hcP : P.CorrectC f ((n + 1) * (1 / 2) ^ 2 ^ j) := (hcB.bitPow n).relabelSecret _
  have hsP : P.SecureC f ((n + 1) * (1 / 2) ^ 2 ^ j) := (hsB.bitPow n).relabelSecret _
  have herr := amplified_err_le (j := j) hk (two_mul_lt_two_pow_log.le)
  refine ⟨otp P E, (otp_correct P E hcP).mono' herr, (otp_secure P E hsP).mono' herr, ?_, ?_⟩
  · change resCard (B.bitPow n) = _
    rw [resCard_bitPow, resCard_polarIter, resCard_polarIter, ← pow_mul, ← pow_mul, hn1]
    ring
  · have : msgCard (otp P E) = Fintype.card (Fin k → Fin 2) * msgCard (B.bitPow n) := by
      simp only [msgCard, Fintype.card_prod]
      ring
    rw [this, msgCard_bitPow, msgCard_polarIter, msgCard_polarIter, ← pow_mul, ← pow_mul, hn1]
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    ring

end Qubits

end CDQS

end NLQC.Core
