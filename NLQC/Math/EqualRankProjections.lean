module

public import NLQC.Math.ReflectionPlane

@[expose] public section

/-!
# Equal-rank projection certificates and their reflection planes

A finite certificate `EqualRankProjections K L M` consists of real orthogonal projections
`g₁, …, g_K` on `ℝ^M`, each of trace (equivalently rank) `L`, with `∑ₖ gₖ = (K L / M) I`
(the hypothesis of `thm:exact`; a tight fusion frame).

From a certificate with `0 < K` and `0 < L < M` we build, on `H₁ = H₂ = ℂ^K`, `H₃ = H₄ = ℂ^M`,
`p = Φ_K`, `s = Φ_M`, `P = p ⊗ s` and the projections `E = ∑ₖ |k⟩⟨k|₂ ⊗ (gₖ)₄`,
`F = ∑ₖ |k⟩⟨k|₁ ⊗ (gₖ)₃` (both are the matrix `EqualRankProjections.blockProj`, acting on `24`
and on `13`). They satisfy `E P = F P` (`on24_blockProj_mulVec_maxEnt`,
`on13_blockProj_mulVec_maxEnt`), `⟨P, E P⟩ = t = L/M`, and both marginal conditions
`(|Φ_K⟩⟨Φ_K| ⊗ I) E P = t P`, `(I ⊗ |Φ_M⟩⟨Φ_M|) E P = t P`; hence the hypotheses of the
reflection-plane theorem hold with `c = √t` (`EqualRankProjections.exists_reflectionSquare`).
Every vector of `span{P, E P}` vanishes off the rows `|k, k⟩` of `12`
(`EqualRankProjections.planeVector_apply_of_ne`), which bounds the initial Schmidt rank by `K`.

`EqualRankProjections.coordinateProjections`: the `M` coordinate projections give the certificate
`(M, 1, M)`.
-/

namespace NLQC.Math

open Matrix Complex FourRegister

/-- **An equal-rank projection certificate**: real orthogonal projections `g₁, …, g_K` on
`ℝ^M` of trace (rank) `L` with `∑ₖ gₖ = (K L / M) I`. -/
structure EqualRankProjections (K L M : ℕ) where
  /-- The projections. -/
  g : Fin K → Matrix (Fin M) (Fin M) ℝ
  transpose_eq : ∀ k, (g k)ᵀ = g k
  mul_self : ∀ k, g k * g k = g k
  trace_eq : ∀ k, (g k).trace = L
  sum_eq : ∑ k, g k = ((K * L : ℝ) / M) • (1 : Matrix (Fin M) (Fin M) ℝ)

/-- The maximally entangled vector `Φ_n = n^{-1/2} ∑ⱼ |j, j⟩`. -/
noncomputable def maxEntVec (n : ℕ) : Fin n × Fin n → ℂ :=
  fun i => if i.1 = i.2 then ((Real.sqrt n : ℝ) : ℂ)⁻¹ else 0

theorem sqrt_inv_mul_self (n : ℕ) :
    ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ((Real.sqrt n : ℝ) : ℂ)⁻¹ = ((n : ℂ))⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  push_cast; rfl

theorem star_maxEntVec (n : ℕ) : star (maxEntVec n) = maxEntVec n := by
  funext i
  simp only [maxEntVec, Pi.star_apply]
  split_ifs <;> simp

/-- `∑ⱼ Φ_n(j) f(j) = n^{-1/2} ∑ₖ f(k, k)`. -/
theorem sum_maxEntVec_mul (n : ℕ) (f : Fin n × Fin n → ℂ) :
    ∑ j, maxEntVec n j * f j = ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ∑ k, f (k, k) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [maxEntVec, Ne.symm hj]) (by simp)]
  simp [maxEntVec]

theorem dotProduct_maxEntVec (n : ℕ) (hn : 0 < n) : star (maxEntVec n) ⬝ᵥ maxEntVec n = 1 := by
  rw [star_maxEntVec, dotProduct, sum_maxEntVec_mul]
  simp only [maxEntVec, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, mul_comm _ (n : ℂ), mul_assoc, sqrt_inv_mul_self n]
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

namespace EqualRankProjections

variable {K L M : ℕ} (C : EqualRankProjections K L M)

/-- The block projection `∑ₖ |k⟩⟨k| ⊗ gₖ` on `ℂ^K ⊗ ℂ^M`. -/
noncomputable def blockProj : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then ((C.g i.1 i.2 j.2 : ℝ) : ℂ) else 0

theorem g_symm (k : Fin K) (i j : Fin M) : C.g k i j = C.g k j i := by
  have h := congrFun (congrFun (C.transpose_eq k) j) i
  rw [transpose_apply] at h
  exact h

theorem blockProj_conjTranspose : C.blockProjᴴ = C.blockProj := by
  ext ⟨k, i⟩ ⟨k', j⟩
  simp only [blockProj, conjTranspose_apply, Matrix.of_apply]
  by_cases h : k = k'
  · subst h; simp [C.g_symm k i j]
  · simp [h, Ne.symm h]

theorem blockProj_mul_self : C.blockProj * C.blockProj = C.blockProj := by
  ext ⟨k, i⟩ ⟨k', j⟩
  have h := congrFun (congrFun (C.mul_self k) i) j
  simp only [Matrix.mul_apply] at h
  simp only [blockProj, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k (fun l _ hl => by simp [Ne.symm hl]) (by simp)]
  by_cases hk : k = k'
  · subst hk
    simp only [↓reduceIte]
    rw [← h]
    push_cast
    rfl
  · simp [hk]

variable [NeZero K] [NeZero M]

omit [NeZero K] [NeZero M] in
/-- `E P` on registers `24`: `(E P)((a, b), (c, d)) = Φ_K(a, b) g_b(d, c) / √M`. -/
theorem on24_blockProj_mulVec_maxEnt (a b : Fin K) (c d : Fin M) :
    (on24 (Fin K) (Fin M) C.blockProj *ᵥ tensorVec (maxEntVec K) (maxEntVec M)) ((a, b), (c, d)) =
      maxEntVec K (a, b) * ((C.g b d c : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ)⁻¹ := by
  rw [on24_mulVec_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single b (fun j _ hj => by simp [blockProj, Ne.symm hj]) (by simp),
    Finset.sum_eq_single c (fun j _ hj => by simp [tensorVec, maxEntVec, Ne.symm hj]) (by simp)]
  simp [blockProj, tensorVec, maxEntVec]
  split_ifs <;> ring

omit [NeZero K] [NeZero M] in
theorem on24_blockProj_mulVec_maxEnt' (x : Fin K × Fin K) (y : Fin M × Fin M) :
    (on24 (Fin K) (Fin M) C.blockProj *ᵥ tensorVec (maxEntVec K) (maxEntVec M)) (x, y) =
      maxEntVec K x * ((C.g x.2 y.2 y.1 : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ)⁻¹ :=
  C.on24_blockProj_mulVec_maxEnt x.1 x.2 y.1 y.2

omit [NeZero K] [NeZero M] in
/-- `F P` on registers `13`: `(F P)((a, b), (c, d)) = Φ_K(a, b) g_a(c, d) / √M`. -/
theorem on13_blockProj_mulVec_maxEnt (a b : Fin K) (c d : Fin M) :
    (on13 (Fin K) (Fin M) C.blockProj *ᵥ tensorVec (maxEntVec K) (maxEntVec M)) ((a, b), (c, d)) =
      maxEntVec K (a, b) * ((C.g b d c : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ)⁻¹ := by
  rw [on13_mulVec_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single a (fun j _ hj => by simp [blockProj, Ne.symm hj]) (by simp),
    Finset.sum_eq_single d (fun j _ hj => by simp [tensorVec, maxEntVec, hj]) (by simp)]
  by_cases hab : a = b
  · subst hab
    simp [blockProj, tensorVec, maxEntVec, C.g_symm a c d]
    ring
  · simp [tensorVec, maxEntVec, hab]

omit [NeZero K] [NeZero M] in
/-- `E P = F P`. -/
theorem on24_eq_on13 :
    on24 (Fin K) (Fin M) C.blockProj *ᵥ tensorVec (maxEntVec K) (maxEntVec M) =
      on13 (Fin K) (Fin M) C.blockProj *ᵥ tensorVec (maxEntVec K) (maxEntVec M) := by
  funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rw [on24_blockProj_mulVec_maxEnt, on13_blockProj_mulVec_maxEnt]

omit [NeZero K] [NeZero M] in
/-- The squared overlap `t = L / M`, as a complex number. -/
theorem sum_g_diag (k : Fin K) : ∑ i, ((C.g k i i : ℝ) : ℂ) = L := by
  have h := C.trace_eq k
  rw [Matrix.trace] at h
  simp only [diag_apply] at h
  exact_mod_cast h

omit [NeZero K] [NeZero M] in
theorem sum_g_apply (i j : Fin M) :
    ∑ k, ((C.g k i j : ℝ) : ℂ) = if i = j then ((K * L : ℝ) / M : ℝ) else 0 := by
  have h := congrFun (congrFun C.sum_eq i) j
  rw [Matrix.sum_apply] at h
  rw [← Complex.ofReal_sum, h]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- `⟨P, E P⟩ = L / M`. -/
theorem dotProduct_on24_blockProj :
    star (tensorVec (maxEntVec K) (maxEntVec M)) ⬝ᵥ
        (on24 (Fin K) (Fin M) C.blockProj *ᵥ tensorVec (maxEntVec K) (maxEntVec M)) =
      ((L : ℝ) / M : ℝ) := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hstar : star (tensorVec (maxEntVec K) (maxEntVec M)) =
      tensorVec (maxEntVec K) (maxEntVec M) := by
    funext i
    change star (maxEntVec K i.1 * maxEntVec M i.2) = maxEntVec K i.1 * maxEntVec M i.2
    rw [star_mul', ← Pi.star_apply (maxEntVec K), ← Pi.star_apply (maxEntVec M), star_maxEntVec,
      star_maxEntVec, mul_comm]
  rw [hstar, dotProduct, Fintype.sum_prod_type]
  simp only [fun x y => C.on24_blockProj_mulVec_maxEnt' x y, tensorVec]
  have e : ∀ x : Fin K × Fin K, ∑ y : Fin M × Fin M, maxEntVec K x * maxEntVec M y *
      (maxEntVec K x * ((C.g x.2 y.2 y.1 : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ)⁻¹) =
      maxEntVec K x * (maxEntVec K x * (((Real.sqrt M : ℝ) : ℂ)⁻¹ *
        ∑ y : Fin M × Fin M, maxEntVec M y * ((C.g x.2 y.2 y.1 : ℝ) : ℂ))) := fun x => by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e, sum_maxEntVec_mul]
  simp only [maxEntVec, ↓reduceIte, C.sum_g_diag]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [show ((Real.sqrt K : ℝ) : ℂ)⁻¹ * (((Real.sqrt K : ℝ) : ℂ)⁻¹ * (((Real.sqrt M : ℝ) : ℂ)⁻¹ *
      ((K : ℂ) * (((Real.sqrt M : ℝ) : ℂ)⁻¹ * (L : ℂ))))) =
      (((Real.sqrt K : ℝ) : ℂ)⁻¹ * ((Real.sqrt K : ℝ) : ℂ)⁻¹) *
        ((((Real.sqrt M : ℝ) : ℂ)⁻¹ * ((Real.sqrt M : ℝ) : ℂ)⁻¹) * (K * L)) by ring,
    sqrt_inv_mul_self K, sqrt_inv_mul_self M]
  push_cast
  field_simp

/-- **First marginal condition**: `(|Φ_K⟩⟨Φ_K| ⊗ I) E P = (L/M) P`. -/
theorem on12_maxEnt_mulVec_on24 :
    on12 (Fin M) (Fin M) (vecMulVec (maxEntVec K) (star (maxEntVec K))) *ᵥ
        (on24 (Fin K) (Fin M) C.blockProj *ᵥ tensorVec (maxEntVec K) (maxEntVec M)) =
      (((L : ℝ) / M : ℝ) : ℂ) • tensorVec (maxEntVec K) (maxEntVec M) := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rw [on12_mulVec_apply]
  simp only [vecMulVec_apply, star_maxEntVec, C.on24_blockProj_mulVec_maxEnt']
  have e : ∀ j : Fin K × Fin K, maxEntVec K (a, b) * maxEntVec K j *
      (maxEntVec K j * ((C.g j.2 d c : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ)⁻¹) =
      maxEntVec K (a, b) * ((Real.sqrt M : ℝ) : ℂ)⁻¹ *
        (maxEntVec K j * (maxEntVec K j * ((C.g j.2 d c : ℝ) : ℂ))) := fun j => by ring
  simp only [e]
  rw [← Finset.mul_sum, sum_maxEntVec_mul]
  simp only [maxEntVec, ↓reduceIte]
  rw [← Finset.mul_sum, C.sum_g_apply]
  simp only [tensorVec, Pi.smul_apply, smul_eq_mul, maxEntVec]
  by_cases hab : a = b
  · by_cases hcd : c = d
    · subst hab hcd
      simp only [↓reduceIte]
      rw [show (((Real.sqrt K : ℝ) : ℂ))⁻¹ * ((Real.sqrt M : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt K : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt K : ℝ) : ℂ)⁻¹ * (((K * L : ℝ) / M : ℝ) : ℂ))) =
          (((Real.sqrt K : ℝ) : ℂ)⁻¹ * ((Real.sqrt K : ℝ) : ℂ)⁻¹) * ((Real.sqrt K : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt M : ℝ) : ℂ)⁻¹ * (((K * L : ℝ) / M : ℝ) : ℂ) by ring, sqrt_inv_mul_self K]
      push_cast
      field_simp
    · simp [hcd, Ne.symm hcd]
  · simp [hab]

omit [NeZero K] in
/-- **Second marginal condition**: `(I ⊗ |Φ_M⟩⟨Φ_M|) E P = (L/M) P`. -/
theorem on34_maxEnt_mulVec_on24 :
    on34 (Fin K) (Fin K) (vecMulVec (maxEntVec M) (star (maxEntVec M))) *ᵥ
        (on24 (Fin K) (Fin M) C.blockProj *ᵥ tensorVec (maxEntVec K) (maxEntVec M)) =
      (((L : ℝ) / M : ℝ) : ℂ) • tensorVec (maxEntVec K) (maxEntVec M) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rw [on34_mulVec_apply]
  simp only [vecMulVec_apply, star_maxEntVec, C.on24_blockProj_mulVec_maxEnt']
  have e : ∀ j : Fin M × Fin M, maxEntVec M (c, d) * maxEntVec M j *
      (maxEntVec K (a, b) * ((C.g b j.2 j.1 : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ)⁻¹) =
      maxEntVec M (c, d) * maxEntVec K (a, b) * ((Real.sqrt M : ℝ) : ℂ)⁻¹ *
        (maxEntVec M j * ((C.g b j.2 j.1 : ℝ) : ℂ)) := fun j => by ring
  simp only [e]
  rw [← Finset.mul_sum, sum_maxEntVec_mul, C.sum_g_diag]
  simp only [tensorVec, Pi.smul_apply, smul_eq_mul]
  rw [show maxEntVec M (c, d) * maxEntVec K (a, b) * ((Real.sqrt M : ℝ) : ℂ)⁻¹ *
      (((Real.sqrt M : ℝ) : ℂ)⁻¹ * L) =
      (((Real.sqrt M : ℝ) : ℂ)⁻¹ * ((Real.sqrt M : ℝ) : ℂ)⁻¹) * L *
        (maxEntVec K (a, b) * maxEntVec M (c, d)) by ring, sqrt_inv_mul_self M]
  push_cast
  field_simp

/-- **The certificate data satisfy the hypotheses of the reflection plane** (`thm:exact`,
proof): `c = √(L/M) ∈ (0, 1)`, `‖E P‖² = c²` and both marginal conditions for `Q = E P / c`. -/
theorem marginal_hyps (hL : 0 < L) (hLM : L < M) :
    0 < Real.sqrt ((L : ℝ) / M) ∧ Real.sqrt ((L : ℝ) / M) < 1 ∧
    star (on24 (Fin K) (Fin M) C.blockProj *ᵥ tensorVec (maxEntVec K) (maxEntVec M)) ⬝ᵥ
        (on24 (Fin K) (Fin M) C.blockProj *ᵥ tensorVec (maxEntVec K) (maxEntVec M)) =
      ((Real.sqrt ((L : ℝ) / M) : ℝ) : ℂ) ^ 2 ∧
    on12 (Fin M) (Fin M) (vecMulVec (maxEntVec K) (star (maxEntVec K))) *ᵥ
        (((Real.sqrt ((L : ℝ) / M) : ℝ) : ℂ)⁻¹ •
          (on24 (Fin K) (Fin M) C.blockProj *ᵥ tensorVec (maxEntVec K) (maxEntVec M))) =
      ((Real.sqrt ((L : ℝ) / M) : ℝ) : ℂ) • tensorVec (maxEntVec K) (maxEntVec M) ∧
    on34 (Fin K) (Fin K) (vecMulVec (maxEntVec M) (star (maxEntVec M))) *ᵥ
        (((Real.sqrt ((L : ℝ) / M) : ℝ) : ℂ)⁻¹ •
          (on24 (Fin K) (Fin M) C.blockProj *ᵥ tensorVec (maxEntVec K) (maxEntVec M))) =
      ((Real.sqrt ((L : ℝ) / M) : ℝ) : ℂ) • tensorVec (maxEntVec K) (maxEntVec M) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  set t : ℝ := (L : ℝ) / M
  have ht0 : 0 < t := div_pos (by exact_mod_cast hL) (by exact_mod_cast hM)
  have ht1 : t < 1 := (div_lt_one (by exact_mod_cast hM)).mpr (by exact_mod_cast hLM)
  set c := Real.sqrt t
  have hc0 : 0 < c := Real.sqrt_pos.mpr ht0
  have hc1 : c < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using ht1
  have hct : c ^ 2 = t := Real.sq_sqrt ht0.le
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have hctC : (c : ℂ) ^ 2 = t := by exact_mod_cast hct
  set P := tensorVec (maxEntVec K) (maxEntVec M)
  set E := on24 (Fin K) (Fin M) C.blockProj
  have hEh : Eᴴ = E := by rw [on24_conjTranspose, C.blockProj_conjTranspose]
  have hEE : E * E = E := by rw [← on24_mul, C.blockProj_mul_self]
  have hcinv : (c : ℂ)⁻¹ * t = c := by rw [← hctC]; field_simp
  refine ⟨hc0, hc1, ?_, ?_, ?_⟩
  · rw [star_mulVec_dotProduct_of_hermitian hEh, mulVec_mulVec, hEE, C.dotProduct_on24_blockProj,
      hctC]
  · rw [mulVec_smul, C.on12_maxEnt_mulVec_on24, smul_smul, hcinv]
  · rw [mulVec_smul, C.on34_maxEnt_mulVec_on24, smul_smul, hcinv]

/-- **The certificate gives square data** (`thm:exact`, proof): with `t = L / M ∈ (0, 1)` and
`c = √t`, for `ω = ±i` there are square data for `z = (c + ω √(1 - c²))⁴ = e^{±4i arccos √t}`,
with `A = 1 - 2|Φ_K⟩⟨Φ_K|`, `v = 1 - 2E` and resource `(P + ω P')/√2`, `P = Φ_K ⊗ Φ_M`,
`Q = E P / c` (`eq:resource`). -/
theorem exists_reflectionSquare (hL : 0 < L) (hLM : L < M) {ω : ℂ}
    (hω : ω = Complex.I ∨ ω = -Complex.I) :
    ∃ (B : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (u : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ),
      IsReflectionSquare (((Real.sqrt ((L : ℝ) / M) : ℝ) + ω *
          (Real.sqrt (1 - Real.sqrt ((L : ℝ) / M) ^ 2) : ℝ)) ^ 4)
        (planeVector (tensorVec (maxEntVec K) (maxEntVec M))
          (((Real.sqrt ((L : ℝ) / M) : ℝ) : ℂ)⁻¹ •
            (on24 (Fin K) (Fin M) C.blockProj *ᵥ tensorVec (maxEntVec K) (maxEntVec M)))
          (Real.sqrt ((L : ℝ) / M)) (Real.sqrt (1 - Real.sqrt ((L : ℝ) / M) ^ 2)) ω)
        (1 - (2 : ℂ) • vecMulVec (maxEntVec K) (star (maxEntVec K))) B u
        (1 - (2 : ℂ) • C.blockProj) := by
  obtain ⟨hc0, hc1, hnorm, hm1, hm2⟩ := C.marginal_hyps hL hLM
  exact exists_reflectionSquare_of_marginals
    (dotProduct_maxEntVec K (Nat.pos_of_ne_zero (NeZero.ne K)))
    (dotProduct_maxEntVec M (Nat.pos_of_ne_zero (NeZero.ne M))) C.blockProj_conjTranspose
    C.blockProj_mul_self C.blockProj_conjTranspose C.blockProj_mul_self C.on24_eq_on13 hc0 hc1
    hnorm hm1 hm2 hω

/-- The orthogonal vector `P'` of the certificate's plane is a unit vector in
`Φ_K^⊥ ⊗ Φ_M^⊥` (input to `prop:entropy`). -/
theorem planeOrth_props (hL : 0 < L) (hLM : L < M) :
    let P' := planeOrth (tensorVec (maxEntVec K) (maxEntVec M))
      (((Real.sqrt ((L : ℝ) / M) : ℝ) : ℂ)⁻¹ •
        (on24 (Fin K) (Fin M) C.blockProj *ᵥ tensorVec (maxEntVec K) (maxEntVec M)))
      (Real.sqrt ((L : ℝ) / M)) (Real.sqrt (1 - Real.sqrt ((L : ℝ) / M) ^ 2))
    star P' ⬝ᵥ P' = 1 ∧
      on12 (Fin M) (Fin M) (vecMulVec (maxEntVec K) (star (maxEntVec K))) *ᵥ P' = 0 ∧
      on34 (Fin K) (Fin K) (vecMulVec (maxEntVec M) (star (maxEntVec M))) *ᵥ P' = 0 := by
  obtain ⟨hc0, hc1, hnorm, hm1, hm2⟩ := C.marginal_hyps hL hLM
  exact planeOrth_of_marginals (dotProduct_maxEntVec K (Nat.pos_of_ne_zero (NeZero.ne K)))
    (dotProduct_maxEntVec M (Nat.pos_of_ne_zero (NeZero.ne M))) C.blockProj_conjTranspose
    C.blockProj_mul_self hc0 hc1 hnorm hm1 hm2

omit [NeZero K] [NeZero M] in
/-- **Support of the reflection resource**: every vector of `span{P, E P}` vanishes off the
rows `|k, k⟩` of registers `12`; this bounds its Schmidt rank across `12 | 34` by `K`. -/
theorem planeVector_apply_of_ne (c s : ℝ) (ω : ℂ) {a b : Fin K} (hab : a ≠ b)
    (y : Fin M × Fin M) :
    planeVector (tensorVec (maxEntVec K) (maxEntVec M))
      (((c : ℝ) : ℂ)⁻¹ •
        (on24 (Fin K) (Fin M) C.blockProj *ᵥ tensorVec (maxEntVec K) (maxEntVec M)))
      c s ω ((a, b), y) = 0 := by
  have h0 : maxEntVec K (a, b) = 0 := by simp [maxEntVec, hab]
  simp [planeVector, planeOrth, C.on24_blockProj_mulVec_maxEnt', tensorVec, h0]

end EqualRankProjections

/-- **The coordinate certificate** `(M, 1, M)`: the `M` coordinate projections of `ℝ^M` sum
to the identity. -/
noncomputable def EqualRankProjections.coordinateProjections (M : ℕ) [NeZero M] :
    EqualRankProjections M 1 M where
  g k := Matrix.single k k 1
  transpose_eq k := by ext i j; simp [Matrix.single_apply, and_comm]
  mul_self k := by rw [Matrix.single_mul_single_same, mul_one]
  trace_eq k := by simp [Matrix.trace]
  sum_eq := by
    have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    rw [Nat.cast_one, mul_one, div_self hM, one_smul]
    ext i j
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst h; simp [Matrix.single_apply]
    · rw [Matrix.one_apply_ne h]
      exact Finset.sum_eq_zero fun k _ => by
        rw [Matrix.single_apply]
        split_ifs with hk
        · exact absurd (hk.1.symm.trans hk.2) h
        · rfl

namespace EqualRankProjections

end EqualRankProjections

end NLQC.Math
