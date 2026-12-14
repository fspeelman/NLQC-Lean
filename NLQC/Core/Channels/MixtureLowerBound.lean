module

public import NLQC.Core.Unitaries.ProbabilisticSynthesis
public import NLQC.Core.Unitaries.UnitarySpectral
public import NLQC.Core.Protocols.FiniteGroupProtocol
public import NLQC.Math.CircleCombination

@[expose] public section

/-!
# The mixture lower bound for unitary synthesis

Source: Akibue–Kato–Tani, arXiv:2301.06307v2, Lemma 4.1 (`lemma:lowerbound`).

Let `U` be a unitary on `ℂᵈ` (`d ≥ 2`), `Vₓ` a finite family of unitaries and
`ε ≤ diamondError(Ad_U, Ad_{Vₓ})` for every `x` (for instance the deterministic error
`ε = minₓ diamondError(Ad_U, Ad_{Vₓ})`). With `δ = 1 - √(1 - ε²)`, every probability vector `p`
has `(4δ/d)(1 - δ/d) ≤ diamondError(Ad_U, ∑ₓ pₓ Ad_{Vₓ})` (`le_diamondError_mixture`).

* `norm_trace_le_two_mul_norm_inner_add`: for a unitary `W` and a unit input `χ` on `ℂᵈ ⊗ ℂᵇ`,
  `|Tr W| ≤ 2 |⟨χ, (W ⊗ 1) χ⟩| + d - 2` (eigenprojector expansion of `W` and
  `NLQC.Math.norm_sum_le_two_mul_norm_sum_add`);
* `diamondError_adConj_le_sqrt`: if `|⟨(V ⊗ 1)χ, (W ⊗ 1)χ⟩| ≥ m` for every unit input, then
  `diamondError(Ad_V, Ad_W) ≤ √(1 - m²)` (pure inputs suffice, and the pure-state trace distance
  is `√(1 - |⟨a, b⟩|²)`);
* `one_sub_le_diamondError_mixture`: the Choi-state test
  `1 - ∑ₓ pₓ |Tr(U† Vₓ)|² / d² ≤ diamondError(Ad_U, ∑ₓ pₓ Ad_{Vₓ})`
  (maximally entangled input, projector onto `(U ⊗ 1)|Φ⟩`).

Normalization: `diamondError` is half the diamond norm, the paper's `½‖·‖⋄`.
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker ComplexOrder

section Projector

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The eigenvalues of a Hermitian idempotent are `0` or `1`. -/
theorem eigenvalues_sq_of_idem {E : Matrix n n ℂ} (hE : E.IsHermitian) (hEE : E * E = E)
    (i : n) : hE.eigenvalues i ^ 2 = hE.eigenvalues i := by
  set v : n → ℂ := ⇑(hE.eigenvectorBasis i)
  set μ := hE.eigenvalues i
  have hv : v ≠ 0 := by
    intro h
    apply (hE.eigenvectorBasis.orthonormal.ne_zero i)
    ext j
    simpa [v] using congrFun h j
  have hev : E *ᵥ v = (μ : ℂ) • v := by
    rw [hE.mulVec_eigenvectorBasis i, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have h1 : (E * E) *ᵥ v = ((μ : ℂ) ^ 2) • v := by
    rw [← mulVec_mulVec, hev, mulVec_smul, hev, smul_smul, sq]
  rw [hEE, hev] at h1
  have h0 : ((μ : ℂ) ^ 2 - μ) • v = 0 := by rw [sub_smul, ← h1, sub_self]
  rcases smul_eq_zero.mp h0 with h | h
  · have : ((μ ^ 2 : ℝ) : ℂ) = ((μ : ℝ) : ℂ) := by push_cast; linear_combination h
    exact_mod_cast this
  · exact absurd h hv

/-- A nonzero orthogonal projector has real trace at least one. -/
theorem one_le_trace_re_of_proj {E : Matrix n n ℂ} (hE : E.IsHermitian) (hEE : E * E = E)
    (hE0 : E ≠ 0) : 1 ≤ E.trace.re := by
  have htr := congrArg Complex.re hE.trace_eq_sum_eigenvalues
  simp only [Complex.re_sum] at htr
  rw [htr]
  have h01 : ∀ i, hE.eigenvalues i = 0 ∨ hE.eigenvalues i = 1 := fun i => by
    have h := eigenvalues_sq_of_idem hE hEE i
    have : hE.eigenvalues i * (hE.eigenvalues i - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hne : ∃ i, hE.eigenvalues i = 1 := by
    by_contra hall
    push Not at hall
    apply hE0
    have hz : hE.eigenvalues = 0 := funext fun i => (h01 i).resolve_right (hall i)
    exact hE.eigenvalues_eq_zero_iff.mp hz
  obtain ⟨i, hi⟩ := hne
  rw [← hi]
  exact Finset.single_le_sum (f := fun j => hE.eigenvalues j)
    (fun j _ => by rcases h01 j with h | h <;> simp [h]) (Finset.mem_univ i)

/-- The trace of a Hermitian matrix is real. -/
theorem trace_eq_re_of_isHermitian {E : Matrix n n ℂ} (hE : E.IsHermitian) :
    E.trace = (E.trace.re : ℂ) := by
  rw [hE.trace_eq_sum_eigenvalues]
  simp [← Complex.ofReal_sum]

end Projector

section TraceInner

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The eigenvalue inequality of [AKT, Lemma 4.1]**: for a unitary `W` on `ℂᵈ` and a unit
vector `χ` on `ℂᵈ ⊗ ℂᵇ`, `|Tr W| ≤ 2 |⟨χ, (W ⊗ 1) χ⟩| + d - 2`. -/
theorem norm_trace_le_two_mul_norm_inner_add {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ)
    {β : Type} [Fintype β] [DecidableEq β] (χ : ι × β → ℂ) (hχ : star χ ⬝ᵥ χ = 1) :
    ‖W.trace‖ ≤ 2 * ‖star χ ⬝ᵥ ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ)‖ + Fintype.card ι - 2 := by
  have hN : IsStarNormal W := isStarNormal_of_mem_unitary hW
  set S := eigenvalueSet W
  set E := eigenProjector W
  set n : ℂ → ℝ := fun z => (E z).trace.re
  set q : ℂ → ℝ := fun z => (star χ ⬝ᵥ ((E z ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ)).re
  have hEH : ∀ z, (E z).IsHermitian := isHermitian_eigenProjector W
  have hEE : ∀ z, E z * E z = E z := fun z => by
    simp only [E, eigenProjector_mul_eigenProjector, ↓reduceIte]
  have hPH : ∀ z, (E z ⊗ₖ (1 : Matrix β β ℂ)).IsHermitian := fun z => by
    unfold IsHermitian
    rw [conjTranspose_kronecker, (hEH z).eq, conjTranspose_one]
  have hPP : ∀ z, (E z ⊗ₖ (1 : Matrix β β ℂ)) * (E z ⊗ₖ (1 : Matrix β β ℂ)) =
      E z ⊗ₖ (1 : Matrix β β ℂ) := fun z => by
    rw [← mul_kronecker_mul, hEE, Matrix.mul_one]
  have hqC : ∀ z, star χ ⬝ᵥ ((E z ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ) = (q z : ℂ) := fun z => by
    rw [proj_quad (hPH z) (hPP z), star_dotProduct_self_eq_re]
    simp only [q]
    rw [proj_quad (hPH z) (hPP z)]
  have hq0 : ∀ z, 0 ≤ q z := fun z => by
    simp only [q]
    rw [proj_quad (hPH z) (hPP z), re_star_dotProduct_self]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnC : ∀ z, (E z).trace = (n z : ℂ) := fun z => trace_eq_re_of_isHermitian (hEH z)
  -- expansions
  have htrace : W.trace = ∑ z ∈ S, (n z : ℂ) * z := by
    conv_lhs => rw [← sum_smul_eigenProjector hN]
    rw [trace_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [trace_smul, smul_eq_mul, hnC, mul_comm]
  have hinner : star χ ⬝ᵥ ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ) = ∑ z ∈ S, (q z : ℂ) * z := by
    conv_lhs => rw [← sum_smul_eigenProjector hN]
    rw [sum_kronecker, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [smul_kronecker, smul_mulVec, dotProduct_smul, smul_eq_mul, hqC, mul_comm]
  have hqsum : ∑ z ∈ S, q z = 1 := by
    have h : ∑ z ∈ S, star χ ⬝ᵥ ((E z ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ) = 1 := by
      rw [← dotProduct_sum, ← sum_mulVec, ← sum_kronecker, sum_eigenProjector hN,
        one_kronecker_one, one_mulVec, hχ]
    simp only [hqC] at h
    have := congrArg Complex.re h
    simpa [Complex.re_sum] using this
  have hnsum : ∑ z ∈ S, n z = Fintype.card ι := by
    have h : ∑ z ∈ S, (E z).trace = Fintype.card ι := by
      rw [← trace_sum, sum_eigenProjector hN, trace_one]
    simp only [hnC] at h
    have := congrArg Complex.re h
    simpa [Complex.re_sum] using this
  -- restrict to the nonzero eigenprojectors
  set s := S.filter fun z => E z ≠ 0
  have hzero : ∀ z, E z = 0 → n z = 0 ∧ q z = 0 := fun z hz => by
    simp [n, q, hz]
  have hres : ∀ f : ℂ → ℂ, (∀ z, E z = 0 → f z = 0) → ∑ z ∈ s, f z = ∑ z ∈ S, f z :=
    fun f hf => Finset.sum_filter_of_ne fun z _ hfz => fun hz => hfz (hf z hz)
  have hresR : ∀ f : ℂ → ℝ, (∀ z, E z = 0 → f z = 0) → ∑ z ∈ s, f z = ∑ z ∈ S, f z :=
    fun f hf => Finset.sum_filter_of_ne fun z _ hfz => fun hz => hfz (hf z hz)
  have key := NLQC.Math.norm_sum_le_two_mul_norm_sum_add s (fun z => z)
    (fun z hz => norm_eq_one_of_mem_eigenvalueSet hW (Finset.mem_of_mem_filter z hz)) n q
    (fun z hz => one_le_trace_re_of_proj (hEH z) (hEE z) (Finset.mem_filter.mp hz).2)
    (fun z _ => hq0 z)
    (by rw [hresR q fun z hz => (hzero z hz).2, hqsum])
  rw [hres _ (fun z hz => by simp [(hzero z hz).1]), hres _ (fun z hz => by simp [(hzero z hz).2]),
    hresR n fun z hz => (hzero z hz).1, hnsum] at key
  rw [htrace, hinner]
  exact key

end TraceInner

section UnitaryChannels

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `⟨(U ⊗ 1)χ, (V ⊗ 1)χ⟩ = ⟨χ, (U† V ⊗ 1)χ⟩`. -/
theorem inner_kronecker_one_mulVec {β : Type} [Fintype β] [DecidableEq β]
    (U V : Matrix ι ι ℂ) (χ : ι × β → ℂ) :
    star ((U ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ) ⬝ᵥ ((V ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ) =
      star χ ⬝ᵥ (((Uᴴ * V) ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ) := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]

/-- The pure-input estimate behind `diamondError_adConj_le_sqrt`, for `‖w‖ ≤ 1`. -/
theorem traceNorm_pure_sub_le {V W : Matrix ι ι ℂ} (hV : IsIsometry V) (hW : IsIsometry W)
    {m : ℝ} (hm0 : 0 ≤ m) {β : Type} [Fintype β] [DecidableEq β]
    (hm : ∀ χ : ι × β → ℂ, star χ ⬝ᵥ χ = 1 →
      m ≤ ‖star ((V ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ) ⬝ᵥ ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ)‖)
    (w : ι × β → ℂ) (hw : (star w ⬝ᵥ w).re ≤ 1) :
    traceNorm (vecMulVec ((V ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w) (star ((V ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w))
      - vecMulVec ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w) (star ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w))) ≤
      2 * √(1 - m ^ 2) := by
  have hS0 : 0 ≤ 2 * √(1 - m ^ 2) := by positivity
  have hsq := re_star_dotProduct_self w
  have ht0 : 0 ≤ (star w ⬝ᵥ w).re := by
    rw [hsq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases ht0.eq_or_lt with ht | ht
  · -- `w = 0`
    have hw0 : w = 0 := by
      rw [← ht] at hsq
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖w j‖).mp hsq.symm i
        (Finset.mem_univ i)
      simpa using this
    simp [hw0, traceNorm_zero, hS0]
  set t := (star w ⬝ᵥ w).re
  set r := √t
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set χ : ι × β → ℂ := ((r : ℂ)⁻¹) • w
  have hwχ : w = (r : ℂ) • χ := by simp only [χ, smul_smul, mul_inv_cancel₀ hrC, one_smul]
  have hr2 : (r : ℂ) * r = t := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht0]
  have hχ : star χ ⬝ᵥ χ = 1 := by
    have h : star w ⬝ᵥ w = ((r : ℂ) * r) * (star χ ⬝ᵥ χ) := by
      rw [hwχ, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal]
      ring
    rw [star_dotProduct_self_eq_re w, hr2] at h
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have := mul_left_cancel₀ htC (h.symm.trans (mul_one (t : ℂ)).symm)
    exact this
  set a := (V ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ
  set b := (W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ
  have ha : star a ⬝ᵥ a = 1 := by
    rw [dotProduct_isometry_mulVec (hV.kronecker isIsometry_one), hχ]
  have hb : star b ⬝ᵥ b = 1 := by
    rw [dotProduct_isometry_mulVec (hW.kronecker isIsometry_one), hχ]
  have hscale : ∀ A : Matrix (ι × β) (ι × β) ℂ,
      vecMulVec (A *ᵥ w) (star (A *ᵥ w)) = (t : ℂ) • vecMulVec (A *ᵥ χ) (star (A *ᵥ χ)) :=
    fun A => by
      rw [hwχ, mulVec_smul, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul,
        Complex.star_def, Complex.conj_ofReal, hr2]
  rw [hscale, hscale, ← smul_sub, traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
  have h1 := traceNorm_sub_le_two_mul_sqrt ha hb
  have h2 : √(1 - ‖star a ⬝ᵥ b‖ ^ 2) ≤ √(1 - m ^ 2) := by
    apply Real.sqrt_le_sqrt
    have := hm χ hχ
    nlinarith
  calc t * traceNorm (vecMulVec a (star a) - vecMulVec b (star b))
      ≤ 1 * (2 * √(1 - m ^ 2)) := mul_le_mul hw (h1.trans (by linarith))
        (traceNorm_nonneg _) zero_le_one
    _ = 2 * √(1 - m ^ 2) := one_mul _

/-- **Unitary channels, upper bound**: if every unit input has
`|⟨(V ⊗ 1)χ, (W ⊗ 1)χ⟩| ≥ m` with `m ≥ 0`, then `diamondError(Ad_V, Ad_W) ≤ √(1 - m²)`. -/
theorem diamondError_adConj_le_sqrt {V W : Matrix ι ι ℂ} (hV : IsIsometry V) (hW : IsIsometry W)
    {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ (β : Type) [Fintype β] [DecidableEq β] (χ : ι × β → ℂ), star χ ⬝ᵥ χ = 1 →
      m ≤ ‖star ((V ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ) ⬝ᵥ ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ)‖) :
    diamondError (adConj V) (adConj W) ≤ √(1 - m ^ 2) := by
  set c : Fin 2 → ℝ := ![1, -1]
  set Vs : Fin 2 → Matrix ι ι ℂ := ![V, W]
  have hsum : adConj V - adConj W = ∑ x, (c x : ℂ) • adConj (Vs x) := by
    rw [Fin.sum_univ_two]
    simp only [c, Vs, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one,
      Complex.ofReal_neg, one_smul, sub_eq_add_neg]
    congr 1
    exact (neg_one_smul ℂ _).symm
  have hS0 : 0 ≤ 2 * √(1 - m ^ 2) := by positivity
  have hD := diamondNorm_le_of_pure c Vs hS0 (fun β _ _ w hw => by
    rw [← hsum, amplify_sub, amplify_adConj_vecMulVec, amplify_adConj_vecMulVec]
    exact traceNorm_pure_sub_le hV hW hm0 (hm β) w hw)
  rw [← hsum] at hD
  unfold diamondError
  linarith

/-- Unitary channels are at normalized diamond distance at most one. -/
theorem diamondError_adConj_le_one {V W : Matrix ι ι ℂ} (hV : IsIsometry V) (hW : IsIsometry W) :
    diamondError (adConj V) (adConj W) ≤ 1 := by
  have h := diamondError_adConj_le_sqrt hV hW le_rfl (fun _ _ _ _ _ => norm_nonneg _)
  simpa using h

/-- `|Tr W| ≤ d` for a unitary `W`. -/
theorem norm_trace_le_card {W : Matrix ι ι ℂ} (hW : IsIsometry W) :
    ‖W.trace‖ ≤ Fintype.card ι := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖W.diag i‖ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => norm_entry_le_one hW i
    _ = Fintype.card ι := by simp

end UnitaryChannels

section Mixtures

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem invSqrtCard_sq_mul_card [Nonempty ι] : invSqrtCard ι ^ 2 * Fintype.card ι = 1 := by
  have h : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [invSqrtCard, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem maxEntangled_mul_star (j i : ι) :
    ∑ k, maxEntangled ι (j, k) * star (maxEntangled ι (i, k)) =
      if j = i then ((invSqrtCard ι : ℂ) ^ 2) else 0 := by
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [maxEntangled, Ne.symm hk]) (by simp)]
  by_cases hij : j = i
  · subst hij; simp [maxEntangled, sq]
  · simp [maxEntangled, hij, Ne.symm hij]

theorem star_dotProduct_self_maxEntangled [Nonempty ι] :
    star (maxEntangled ι) ⬝ᵥ maxEntangled ι = 1 := by
  rw [dotProduct_comm]
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
  simp only [maxEntangled_mul_star, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have := invSqrtCard_sq_mul_card (ι := ι)
  rw [mul_comm]
  exact_mod_cast this

/-- The maximally entangled input gives `⟨Φ, (W ⊗ 1) Φ⟩ = Tr W / d`. -/
theorem inner_maxEntangled (W : Matrix ι ι ℂ) :
    star (maxEntangled ι) ⬝ᵥ ((W ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ maxEntangled ι) =
      W.trace * ((invSqrtCard ι : ℂ) ^ 2) := by
  rw [dotProduct_kronecker_eq_trace]
  have h : (of fun j i => ∑ k, maxEntangled ι (j, k) * star (maxEntangled ι (i, k)) :
      Matrix ι ι ℂ) = ((invSqrtCard ι : ℂ) ^ 2) • 1 := by
    ext j i
    rw [of_apply, maxEntangled_mul_star, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [h, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, mul_comm]

/-- `‖⟨Φ, (W ⊗ 1) Φ⟩‖ = |Tr W| / d`. -/
theorem norm_inner_maxEntangled [Nonempty ι] (W : Matrix ι ι ℂ) :
    ‖star (maxEntangled ι) ⬝ᵥ ((W ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ maxEntangled ι)‖ =
      ‖W.trace‖ / Fintype.card ι := by
  rw [inner_maxEntangled, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [eq_div_iff hd.ne', mul_assoc, invSqrtCard_sq_mul_card, mul_one]

/-- **The Choi-state test of [AKT, Lemma 4.1]**: for unitaries `U`, `Vₓ` and real weights with
`∑ pₓ = 1`, `1 - ∑ₓ pₓ (|Tr(U† Vₓ)| / d)² ≤ diamondError(Ad_U, ∑ₓ pₓ Ad_{Vₓ})`. -/
theorem one_sub_le_diamondError_mixture {X : Type*} [Fintype X] [Nonempty ι] {U : Matrix ι ι ℂ}
    (hU : IsIsometry U) {V : X → Matrix ι ι ℂ} (hV : ∀ x, IsIsometry (V x)) (p : X → ℝ)
    (hp1 : ∑ x, p x = 1) :
    1 - ∑ x, p x * (‖(Uᴴ * V x).trace‖ / Fintype.card ι) ^ 2 ≤
      diamondError (adConj U) (∑ x, (p x : ℂ) • adConj (V x)) := by
  set χ := maxEntangled ι
  have hχ : star χ ⬝ᵥ χ = 1 := star_dotProduct_self_maxEntangled
  set a := (U ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ χ
  set b : X → ι × ι → ℂ := fun x => (V x ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ χ
  have ha : star a ⬝ᵥ a = 1 := by
    rw [dotProduct_isometry_mulVec (hU.kronecker isIsometry_one), hχ]
  have hb : ∀ x, star (b x) ⬝ᵥ b x = 1 := fun x => by
    simp only [b]; rw [dotProduct_isometry_mulVec ((hV x).kronecker isIsometry_one), hχ]
  have hX : traceNorm (vecMulVec χ (star χ)) ≤ 1 := by
    rw [PosSemidef.traceNorm_eq_trace (posSemidef_vecMulVec_self_star χ), trace_vecMulVec,
      dotProduct_comm, hχ, Complex.one_re]
  set Y := amplify (adConj U - ∑ x, (p x : ℂ) • adConj (V x)) ι (vecMulVec χ (star χ))
  have h1 := traceNorm_amplify_le_diamondNorm (adConj U - ∑ x, (p x : ℂ) • adConj (V x)) _ hX
  have hY : Y = vecMulVec a (star a) - ∑ x, (p x : ℂ) • vecMulVec (b x) (star (b x)) := by
    simp only [Y, amplify_sub, amplify_sum_smul, amplify_adConj_vecMulVec, a, b]
  obtain ⟨P, hPdef⟩ : ∃ P, P = vecMulVec a (star a) := ⟨_, rfl⟩
  have hP : P.IsHermitian := hPdef ▸ isHermitian_vecMulVec_star a
  have hPP : P * P = P := by
    rw [hPdef, vecMulVec_mul_vecMulVec_star, ha, one_smul]
  have hcomm : ∀ u v : ι × ι → ℂ, star v ⬝ᵥ u = star (star u ⬝ᵥ v) := fun u v => by
    simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have htrP : ∀ u : ι × ι → ℂ, (vecMulVec u (star u)).trace = star u ⬝ᵥ u := fun u => by
    rw [trace_vecMulVec, dotProduct_comm]
  have htr : Y.trace = 0 := by
    rw [hY, trace_sub, trace_sum]
    simp only [trace_smul, htrP, ha, hb, smul_eq_mul, mul_one]
    rw [← Complex.ofReal_sum, hp1, Complex.ofReal_one, sub_self]
  have hPY : (P * Y).trace = ((1 - ∑ x, p x * ‖star a ⬝ᵥ b x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hY, ← hPdef, Matrix.mul_sub, Matrix.mul_sum, trace_sub, hPP, trace_sum, hPdef]
    simp only [Matrix.mul_smul, vecMulVec_mul_vecMulVec_star, trace_smul, trace_vecMulVec,
      smul_eq_mul]
    have haa : a ⬝ᵥ star a = 1 := by rw [dotProduct_comm]; exact ha
    have hterm : ∀ x, (p x : ℂ) * (star a ⬝ᵥ b x * a ⬝ᵥ star (b x)) =
        ((p x * ‖star a ⬝ᵥ b x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [dotProduct_comm a (star (b x)), hcomm a (b x), Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; ring
    simp only [haa, hterm]
    push_cast; ring
  have h2 := re_trace_projection_mul_le_half_traceNorm hP hPP htr
  rw [hPY, Complex.ofReal_re] at h2
  have hab : ∀ x, ‖star a ⬝ᵥ b x‖ = ‖(Uᴴ * V x).trace‖ / Fintype.card ι := fun x => by
    simp only [a, b]
    rw [inner_kronecker_one_mulVec, norm_inner_maxEntangled]
  simp only [hab] at h2
  unfold diamondError
  linarith

/-- `2ε²/d ≤ (4δ/d)(1 - δ/d)` for `δ = 1 - √(1 - ε²)`, `0 ≤ ε ≤ 1`, `d ≥ 2` (the first
inequality of [AKT, Lemma 4.1]). -/
theorem two_div_mul_sq_le_mixtureBound {d ε : ℝ} (hd : 2 ≤ d) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    2 / d * ε ^ 2 ≤ 4 * (1 - √(1 - ε ^ 2)) / d * (1 - (1 - √(1 - ε ^ 2)) / d) := by
  set s := √(1 - ε ^ 2)
  have hs2 : s ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hdpos : 0 < d := by linarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hdpos]
  have hε2 : ε ^ 2 = (1 - s) * (1 + s) := by nlinarith
  rw [hε2]
  have : 0 ≤ (1 - s) ^ 2 * (d - 2) / d := by
    apply div_nonneg _ hdpos.le
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have key : 4 * (1 - s) * (1 - (1 - s) / d) - 2 * ((1 - s) * (1 + s)) =
      2 * ((1 - s) ^ 2 * (d - 2) / d) := by
    field_simp; ring
  linarith

/-- **[AKT, Lemma 4.1] in our model.** Let `U` and `Vₓ` be unitaries on `ℂᵈ`, `d ≥ 2`, and
`0 ≤ ε ≤ diamondError(Ad_U, Ad_{Vₓ})` for every `x`. With `δ = 1 - √(1 - ε²)`, every
probability vector `p` has `(4δ/d)(1 - δ/d) ≤ diamondError(Ad_U, ∑ₓ pₓ Ad_{Vₓ})`. -/
theorem le_diamondError_mixture {X : Type*} [Fintype X] (hd : 2 ≤ Fintype.card ι)
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) {V : X → Matrix ι ι ℂ}
    (hV : ∀ x, V x ∈ unitaryGroup ι ℂ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x, ε ≤ diamondError (adConj U) (adConj (V x))) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) :
    4 * (1 - √(1 - ε ^ 2)) / Fintype.card ι * (1 - (1 - √(1 - ε ^ 2)) / Fintype.card ι) ≤
      diamondError (adConj U) (∑ x, (p x : ℂ) • adConj (V x)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd2 : (2 : ℝ) ≤ d := by simp only [d]; exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  set δ := 1 - √(1 - ε ^ 2)
  have hδ1 : δ ≤ 1 := by simp only [δ]; linarith [Real.sqrt_nonneg (1 - ε ^ 2)]
  have hUi : IsIsometry U := mem_unitaryGroup_iff'.mp hU
  have hVi : ∀ x, IsIsometry (V x) := fun x => mem_unitaryGroup_iff'.mp (hV x)
  -- every deterministic candidate has `|Tr(U† Vₓ)| ≤ d - 2δ`
  have htr : ∀ x, ‖(Uᴴ * V x).trace‖ ≤ d - 2 * δ := by
    intro x
    have hWu : Uᴴ * V x ∈ unitaryGroup ι ℂ :=
      mul_mem (by rw [← star_eq_conjTranspose]; exact Unitary.star_mem hU) (hV x)
    have hWi : IsIsometry (Uᴴ * V x) := mem_unitaryGroup_iff'.mp hWu
    set T := ‖(Uᴴ * V x).trace‖
    have hTd : T ≤ d := norm_trace_le_card hWi
    set m := (T - d + 2) / 2
    by_cases hm : m ≤ 0
    · have : T ≤ d - 2 := by simp only [m] at hm; linarith
      linarith
    push Not at hm
    have hm1 : m ≤ 1 := by simp only [m]; linarith
    have hinner : ∀ (β : Type) [Fintype β] [DecidableEq β] (χ : ι × β → ℂ),
        star χ ⬝ᵥ χ = 1 →
        m ≤ ‖star ((U ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ) ⬝ᵥ ((V x ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ)‖ := by
      intro β _ _ χ hχ
      rw [inner_kronecker_one_mulVec]
      have := norm_trace_le_two_mul_norm_inner_add hWu χ hχ
      simp only [m]
      linarith
    have hD := diamondError_adConj_le_sqrt hUi (hVi x) hm.le hinner
    have hεm : ε ≤ √(1 - m ^ 2) := (hε x).trans hD
    have hε2 : ε ^ 2 ≤ 1 - m ^ 2 := by
      have := pow_le_pow_left₀ hε0 hεm 2
      rwa [Real.sq_sqrt (by nlinarith)] at this
    have hms : m ≤ √(1 - ε ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    simp only [m, δ] at hms ⊢
    linarith
  have hbound : ∀ x, (‖(Uᴴ * V x).trace‖ / d) ^ 2 ≤ ((d - 2 * δ) / d) ^ 2 := fun x =>
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hdpos.le)
      (div_le_div_of_nonneg_right (htr x) hdpos.le) 2
  have hmix := one_sub_le_diamondError_mixture hUi hVi p hp1
  have hsum : ∑ x, p x * (‖(Uᴴ * V x).trace‖ / d) ^ 2 ≤ ((d - 2 * δ) / d) ^ 2 := by
    calc ∑ x, p x * (‖(Uᴴ * V x).trace‖ / d) ^ 2
        ≤ ∑ x, p x * ((d - 2 * δ) / d) ^ 2 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hbound x) (hp x)
      _ = ((d - 2 * δ) / d) ^ 2 := by rw [← Finset.sum_mul, hp1, one_mul]
  have halg : 4 * δ / d * (1 - δ / d) = 1 - ((d - 2 * δ) / d) ^ 2 := by
    field_simp; ring
  rw [halg]
  linarith

end Mixtures

section Optimal

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]

/-- The probability vectors on a finite set. -/
def probSimplex (X : Type) [Fintype X] : Set (X → ℝ) :=
  {p | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}

theorem isCompact_probSimplex : IsCompact (probSimplex X) := by
  have hsub : probSimplex X ⊆ Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 := by
    rintro p ⟨hp0, hp1⟩ x _
    refine ⟨hp0 x, ?_⟩
    rw [← hp1]
    exact Finset.single_le_sum (fun y _ => hp0 y) (Finset.mem_univ x)
  refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {p : X → ℝ | ∀ x, 0 ≤ p x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
  have h2 : IsClosed {p : X → ℝ | ∑ x, p x = 1} :=
    isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const
  exact h1.inter h2

theorem uniform_mem_probSimplex [Nonempty X] :
    (fun _ => (Fintype.card X : ℝ)⁻¹) ∈ probSimplex X := by
  refine ⟨fun _ => by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  field_simp

/-- The error `diamondError(Ad_U, ∑ₓ pₓ Ad_{Vₓ})` of the mixture with weights `p`. -/
noncomputable def mixtureDiamondError (U : Matrix ι ι ℂ) (V : X → Matrix ι ι ℂ) (p : X → ℝ) :
    ℝ :=
  diamondError (adConj U) (∑ x, (p x : ℂ) • adConj (V x))

/-- The deterministic error `minₓ diamondError(Ad_U, Ad_{Vₓ})`. -/
noncomputable def deterministicError (U : Matrix ι ι ℂ) (V : X → Matrix ι ι ℂ) : ℝ :=
  ⨅ x, diamondError (adConj U) (adConj (V x))

/-- The optimal mixture error `min_p diamondError(Ad_U, ∑ₓ pₓ Ad_{Vₓ})` over the probability
simplex (attained, `exists_mixtureError_eq`). -/
noncomputable def mixtureError (U : Matrix ι ι ℂ) (V : X → Matrix ι ι ℂ) : ℝ :=
  sInf (mixtureDiamondError U V '' probSimplex X)

/-- The cover radius `sup_W minₓ diamondError(Ad_W, Ad_{Vₓ})` over all unitaries `W`. -/
noncomputable def coverRadius (V : X → Matrix ι ι ℂ) : ℝ :=
  ⨆ W : unitaryGroup ι ℂ, deterministicError (W : Matrix ι ι ℂ) V

/-- The worst optimal mixture error `sup_W min_p diamondError(Ad_W, ∑ₓ pₓ Ad_{Vₓ})`. -/
noncomputable def worstMixtureError (V : X → Matrix ι ι ℂ) : ℝ :=
  ⨆ W : unitaryGroup ι ℂ, mixtureError (W : Matrix ι ι ℂ) V

theorem exists_deterministicError_eq [Nonempty X] (U : Matrix ι ι ℂ) (V : X → Matrix ι ι ℂ) :
    ∃ x, diamondError (adConj U) (adConj (V x)) = deterministicError U V := by
  obtain ⟨x, hx⟩ := Finite.exists_min fun x => diamondError (adConj U) (adConj (V x))
  exact ⟨x, le_antisymm (le_ciInf hx) (ciInf_le (Finite.bddBelow_range _) x)⟩

theorem deterministicError_le (U : Matrix ι ι ℂ) (V : X → Matrix ι ι ℂ) (x : X) :
    deterministicError U V ≤ diamondError (adConj U) (adConj (V x)) :=
  ciInf_le (Finite.bddBelow_range _) x

omit [Fintype X] in
theorem deterministicError_nonneg [Nonempty X] (U : Matrix ι ι ℂ) (V : X → Matrix ι ι ℂ) :
    0 ≤ deterministicError U V :=
  le_ciInf fun _ => diamondError_nonneg _ _

theorem deterministicError_le_one [Nonempty X] {U : Matrix ι ι ℂ} (hU : IsIsometry U)
    {V : X → Matrix ι ι ℂ} (hV : ∀ x, IsIsometry (V x)) : deterministicError U V ≤ 1 :=
  (deterministicError_le U V (Classical.arbitrary X)).trans
    (diamondError_adConj_le_one hU (hV _))

theorem bddAbove_deterministicError [Nonempty X] {V : X → Matrix ι ι ℂ}
    (hV : ∀ x, IsIsometry (V x)) :
    BddAbove (Set.range fun W : unitaryGroup ι ℂ => deterministicError (W : Matrix ι ι ℂ) V) :=
  ⟨1, by
    rintro _ ⟨W, rfl⟩
    exact deterministicError_le_one (mem_unitaryGroup_iff'.mp W.2) hV⟩

/-- **The cover property of the cover radius**: every unitary has some `Vₓ` within
`coverRadius V`. -/
theorem exists_diamondError_le_coverRadius [Nonempty X] {V : X → Matrix ι ι ℂ}
    (hV : ∀ x, IsIsometry (V x)) {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ) :
    ∃ x, diamondError (adConj W) (adConj (V x)) ≤ coverRadius V := by
  obtain ⟨x, hx⟩ := exists_deterministicError_eq W V
  refine ⟨x, ?_⟩
  rw [hx]
  exact le_ciSup (bddAbove_deterministicError hV) (⟨W, hW⟩ : unitaryGroup ι ℂ)

theorem coverRadius_nonneg [Nonempty X] {V : X → Matrix ι ι ℂ} (hV : ∀ x, IsIsometry (V x)) :
    0 ≤ coverRadius V :=
  (deterministicError_nonneg (1 : Matrix ι ι ℂ) V).trans
    (le_ciSup (bddAbove_deterministicError hV) (1 : unitaryGroup ι ℂ))

theorem coverRadius_le_one [Nonempty X] {V : X → Matrix ι ι ℂ} (hV : ∀ x, IsIsometry (V x)) :
    coverRadius V ≤ 1 :=
  ciSup_le fun W => deterministicError_le_one (mem_unitaryGroup_iff'.mp W.2) hV

theorem mixtureDiamondError_nonneg (U : Matrix ι ι ℂ) (V : X → Matrix ι ι ℂ) (p : X → ℝ) :
    0 ≤ mixtureDiamondError U V p :=
  diamondError_nonneg _ _

/-- The mixture error is Lipschitz in the weights. -/
theorem lipschitzWith_mixtureDiamondError (U : Matrix ι ι ℂ) {V : X → Matrix ι ι ℂ}
    (hV : ∀ x, IsIsometry (V x)) :
    LipschitzWith ⟨Fintype.card X / 2, by positivity⟩ (mixtureDiamondError U V) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  change dist _ _ ≤ (Fintype.card X / 2 : ℝ) * dist p q
  have hpq : diamondError (∑ x, (p x : ℂ) • adConj (V x)) (∑ x, (q x : ℂ) • adConj (V x)) ≤
      Fintype.card X / 2 * dist p q := by
    unfold diamondError
    have h : ∑ x, (p x : ℂ) • adConj (V x) - ∑ x, (q x : ℂ) • adConj (V x) =
        ∑ x, ((p x - q x : ℝ) : ℂ) • adConj (V x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast; exact (sub_smul _ _ _).symm
    rw [h]
    have h1 := diamondNorm_sum_smul_adConj_le (fun x => p x - q x) hV
    have h2 : ∑ x, |p x - q x| ≤ Fintype.card X * dist p q := by
      calc ∑ x, |p x - q x| ≤ ∑ _x : X, dist p q :=
            Finset.sum_le_sum fun x _ => by
              rw [← Real.dist_eq]; exact dist_le_pi_dist p q x
        _ = Fintype.card X * dist p q := by simp
    have := h1.trans h2
    linarith
  have ht1 := diamondError_triangle (adConj U) (∑ x, (q x : ℂ) • adConj (V x))
    (∑ x, (p x : ℂ) • adConj (V x))
  have ht2 := diamondError_triangle (adConj U) (∑ x, (p x : ℂ) • adConj (V x))
    (∑ x, (q x : ℂ) • adConj (V x))
  rw [diamondError_symm (∑ x, (q x : ℂ) • adConj (V x))] at ht1
  rw [Real.dist_eq, abs_sub_le_iff]
  simp only [mixtureDiamondError]
  constructor <;> linarith [diamondError_symm (∑ x, (p x : ℂ) • adConj (V x))
    (∑ x, (q x : ℂ) • adConj (V x))]

theorem mixtureError_le {U : Matrix ι ι ℂ} {V : X → Matrix ι ι ℂ} {p : X → ℝ}
    (hp : p ∈ probSimplex X) : mixtureError U V ≤ mixtureDiamondError U V p :=
  csInf_le ⟨0, by rintro _ ⟨q, _, rfl⟩; exact mixtureDiamondError_nonneg U V q⟩
    (Set.mem_image_of_mem _ hp)

/-- **The optimal mixture is attained**: some probability vector has error `mixtureError U V`. -/
theorem exists_mixtureError_eq [Nonempty X] (U : Matrix ι ι ℂ) {V : X → Matrix ι ι ℂ}
    (hV : ∀ x, IsIsometry (V x)) :
    ∃ p ∈ probSimplex X, mixtureDiamondError U V p = mixtureError U V := by
  obtain ⟨p, hp, hmin⟩ := isCompact_probSimplex.exists_isMinOn
    ⟨_, uniform_mem_probSimplex⟩
    (lipschitzWith_mixtureDiamondError U hV).continuous.continuousOn
  refine ⟨p, hp, le_antisymm ?_ (mixtureError_le hp)⟩
  exact le_csInf ⟨_, Set.mem_image_of_mem _ hp⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hmin hq)

theorem le_mixtureError [Nonempty X] {U : Matrix ι ι ℂ} {V : X → Matrix ι ι ℂ} {c : ℝ}
    (h : ∀ p ∈ probSimplex X, c ≤ mixtureDiamondError U V p) : c ≤ mixtureError U V :=
  le_csInf ⟨_, Set.mem_image_of_mem _ uniform_mem_probSimplex⟩
    (by rintro _ ⟨q, hq, rfl⟩; exact h q hq)

/-- The lower-bound function `ε ↦ (4δ/d)(1 - δ/d)`, `δ = 1 - √(1 - ε²)`. -/
noncomputable def mixtureLowerBound (d ε : ℝ) : ℝ :=
  4 * (1 - √(1 - ε ^ 2)) / d * (1 - (1 - √(1 - ε ^ 2)) / d)

theorem mixtureLowerBound_mono {d s t : ℝ} (hd : 2 ≤ d) (hs : 0 ≤ s) (hst : s ≤ t) :
    mixtureLowerBound d s ≤ mixtureLowerBound d t := by
  unfold mixtureLowerBound
  have hsq : √(1 - t ^ 2) ≤ √(1 - s ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  set u := 1 - √(1 - s ^ 2)
  set v := 1 - √(1 - t ^ 2)
  have huv : u ≤ v := by simp only [u, v]; linarith
  have hu0 : 0 ≤ u := by
    simp only [u]
    have : √(1 - s ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith
    linarith
  have hv1 : v ≤ 1 := by simp only [v]; linarith [Real.sqrt_nonneg (1 - t ^ 2)]
  have hdpos : 0 < d := by linarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hdpos]
  have key : 4 * v * (1 - v / d) - 4 * u * (1 - u / d) = 4 * (v - u) * ((d - u - v) / d) := by
    field_simp; ring
  have : 0 ≤ 4 * (v - u) * ((d - u - v) / d) :=
    mul_nonneg (by linarith) (div_nonneg (by linarith) hdpos.le)
  linarith

theorem continuous_mixtureLowerBound_clamp (d : ℝ) :
    Continuous fun ε : ℝ => mixtureLowerBound d (max 0 (min ε 1)) := by
  unfold mixtureLowerBound
  fun_prop

/-- **[AKT, Theorem 4.3] in our model.** For a unitary `U` on `ℂᵈ` (`d ≥ 2`) and a finite
family of unitaries `Vₓ`, with `ε_U = minₓ diamondError(Ad_U, Ad_{Vₓ})`,
`δ_U = 1 - √(1 - ε_U²)` and `ε = sup_W minₓ diamondError(Ad_W, Ad_{Vₓ})`:
`(4δ_U/d)(1 - δ_U/d) ≤ min_p diamondError(Ad_U, ∑ₓ pₓ Ad_{Vₓ}) ≤ ε²`. -/
theorem mixtureError_bounds [Nonempty X] (hd : 2 ≤ Fintype.card ι) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) {V : X → Matrix ι ι ℂ} (hV : ∀ x, V x ∈ unitaryGroup ι ℂ) :
    mixtureLowerBound (Fintype.card ι) (deterministicError U V) ≤ mixtureError U V ∧
      mixtureError U V ≤ coverRadius V ^ 2 := by
  have hVi : ∀ x, IsIsometry (V x) := fun x => mem_unitaryGroup_iff'.mp (hV x)
  refine ⟨le_mixtureError fun p hp => ?_, ?_⟩
  · exact le_diamondError_mixture hd hU hV (deterministicError_nonneg U V)
      (deterministicError_le U V) p hp.1 hp.2
  · obtain ⟨p, hp0, hp1, hp⟩ := exists_mixture_diamondError_le_sq (mem_unitaryGroup_iff'.mp hU)
      hVi (η := coverRadius V) fun W hW =>
        exists_diamondError_le_coverRadius hVi (mem_unitaryGroup_iff'.mpr hW)
    exact (mixtureError_le ⟨hp0, hp1⟩).trans hp

/-- **The simplified [AKT, Theorem 4.3]** (`ineq:worstbound`): with `ε` the cover radius and
`δ = 1 - √(1 - ε²)`, `(4δ/d)(1 - δ/d) ≤ sup_W min_p diamondError(Ad_W, ∑ₓ pₓ Ad_{Vₓ}) ≤ ε²`. -/
theorem worstMixtureError_bounds [Nonempty X] (hd : 2 ≤ Fintype.card ι) {V : X → Matrix ι ι ℂ}
    (hV : ∀ x, V x ∈ unitaryGroup ι ℂ) :
    mixtureLowerBound (Fintype.card ι) (coverRadius V) ≤ worstMixtureError V ∧
      worstMixtureError V ≤ coverRadius V ^ 2 := by
  have hVi : ∀ x, IsIsometry (V x) := fun x => mem_unitaryGroup_iff'.mp (hV x)
  have hd2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  have hupper : ∀ W : unitaryGroup ι ℂ, mixtureError (W : Matrix ι ι ℂ) V ≤ coverRadius V ^ 2 :=
    fun W => (mixtureError_bounds hd W.2 hV).2
  refine ⟨?_, ciSup_le hupper⟩
  set G : ℝ → ℝ := fun ε => mixtureLowerBound (Fintype.card ι) (max 0 (min ε 1))
  have hGmono : Monotone G := fun a b hab =>
    mixtureLowerBound_mono hd2 (le_max_left _ _) (max_le_max le_rfl (min_le_min hab le_rfl))
  have hclamp : ∀ e : ℝ, 0 ≤ e → e ≤ 1 → max 0 (min e 1) = e := fun e h0 h1 => by
    rw [min_eq_left h1, max_eq_right h0]
  have hG : mixtureLowerBound (Fintype.card ι) (coverRadius V) = G (coverRadius V) := by
    simp only [G, hclamp _ (coverRadius_nonneg hVi) (coverRadius_le_one hVi)]
  have hmap := Monotone.map_ciSup_of_continuousAt (f := G)
    (g := fun W : unitaryGroup ι ℂ => deterministicError (W : Matrix ι ι ℂ) V)
    (continuous_mixtureLowerBound_clamp _).continuousAt hGmono (bddAbove_deterministicError hVi)
  rw [hG, coverRadius, hmap]
  refine ciSup_mono ⟨coverRadius V ^ 2, by rintro _ ⟨W, rfl⟩; exact hupper W⟩ fun W => ?_
  have hW := W.2
  simp only [G, hclamp _ (deterministicError_nonneg _ V)
    (deterministicError_le_one (mem_unitaryGroup_iff'.mp hW) hVi)]
  exact (mixtureError_bounds hd hW hV).1

end Optimal

end NLQC.Core
