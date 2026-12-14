module

public import NLQC.Math.SupportRank
public import NLQC.Math.SignRank
public import NLQC.Core.Protocols.ControlledTasks
public import NLQC.Core.Models.UnitaryScore
public import NLQC.Core.Models.ChoiMetrics
public import NLQC.Core.Models.Resource

@[expose] public section

/-!
# The structure function of a routing protocol

Asadi–Culf–May (arXiv:2402.18647v4, `def:structurefunction`) attach to the reference/Bob state
`ρ_{Q̄M'}` of an `f`-routing protocol, taken after the communication round and before decoding,
the number `g = ‖ρ_{Q̄M'} - I/d ⊗ ρ_{M'}‖₂²`. Here this is done for any linear map
`Φ : Q → K` (`structureFunction Φ`, from the Choi state `NLQC.choiMatrix Φ = (Φ ⊗ id)(Ψ⁺)`).

* `structureFunction_eq_zero_iff`: `g = 0` exactly when `Φ` is a replacement map
  `ρ ↦ Tr ρ · τ`, i.e. the reference is uncorrelated with the output;
* `scoreU_comp_of_replacement`: a decoder applied after a replacement map recovers the
  maximally entangled state with entanglement fidelity only `Tr τ / d²`;
* `exists_replacement_of_scoreU_eq_one`: if one share of an isometry `V : Q → M ⊗ M'` can be
  decoded perfectly (`scoreU 1 = 1`), the complementary map `Q → M'` is a replacement map.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

section Structure

variable {Q K : Type} [Fintype Q] [DecidableEq Q] [Fintype K]

/-- `ρ_{KQ̄} - ρ_K ⊗ I/d` for the Choi state `ρ_{KQ̄} = (Φ ⊗ id)(Ψ⁺)` (output first). -/
noncomputable def choiDefect (Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix K K ℂ) :
    Matrix (K × Q) (K × Q) ℂ :=
  choiMatrix Φ - ptraceB K Q (choiMatrix Φ) ⊗ₖ ((Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ))

/-- **The structure function** (Asadi–Culf–May, `def:structurefunction`): the squared
Hilbert–Schmidt norm `‖ρ_{Q̄K} - I/d ⊗ ρ_K‖₂²` of the reference/output correlation. -/
noncomputable def structureFunction (Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix K K ℂ) : ℝ :=
  ∑ p, ∑ p', Complex.normSq (choiDefect Φ p p')

theorem structureFunction_nonneg (Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix K K ℂ) :
    0 ≤ structureFunction Φ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- **Asadi–Culf–May, Observation `clm:trace-sq`**:
`Tr(ρ - ρ_K ⊗ I/d)² = Tr ρ² - Tr ρ_K² / d`, for any operator `ρ` on `K × Q`. -/
theorem trace_sq_sub_ptraceB_kronecker (ρ : Matrix (K × Q) (K × Q) ℂ) :
    ((ρ - ptraceB K Q ρ ⊗ₖ ((Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ))) *
        (ρ - ptraceB K Q ρ ⊗ₖ ((Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ)))).trace =
      (ρ * ρ).trace - (Fintype.card Q : ℂ)⁻¹ * (ptraceB K Q ρ * ptraceB K Q ρ).trace := by
  set B := ptraceB K Q ρ
  set c := (Fintype.card Q : ℂ)⁻¹
  have h1 : (ρ * (B ⊗ₖ (c • (1 : Matrix Q Q ℂ)))).trace = c * (B * B).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kroneckerMap_apply,
      Matrix.smul_apply, Matrix.one_apply, Fintype.sum_prod_type, smul_eq_mul, B, ptraceB_apply]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : ((B ⊗ₖ (c • (1 : Matrix Q Q ℂ))) * ρ).trace = c * (B * B).trace := by
    rw [Matrix.trace_mul_comm, h1]
  have h3 : ((B ⊗ₖ (c • (1 : Matrix Q Q ℂ))) * (B ⊗ₖ (c • (1 : Matrix Q Q ℂ)))).trace =
      c * (B * B).trace := by
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, smul_mul_smul_comm, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    rcases isEmpty_or_nonempty Q with hQ | hQ
    · simp [c]
    · have hd : (Fintype.card Q : ℂ) ≠ 0 := by simp [Fintype.card_ne_zero]
      simp only [c]
      field_simp
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, h1, h2, h3]
  ring

omit [Fintype K] in
theorem choiDefect_apply (Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix K K ℂ) (k l : K) (a b : Q) :
    choiDefect Φ (k, a) (l, b) =
      (Fintype.card Q : ℂ)⁻¹ * Φ (single a b 1) k l -
        (∑ q, (Fintype.card Q : ℂ)⁻¹ * Φ (single q q 1) k l) *
          (if a = b then (Fintype.card Q : ℂ)⁻¹ else 0) := by
  simp [choiDefect, Matrix.one_apply]

theorem structureFunction_eq_zero_iff_choiDefect (Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix K K ℂ) :
    structureFunction Φ = 0 ↔ choiDefect Φ = 0 := by
  constructor
  · intro h
    ext p p'
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
      Finset.sum_nonneg fun p' _ => Complex.normSq_nonneg (choiDefect Φ p p')).mp h p
      (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun p' _ =>
      Complex.normSq_nonneg (choiDefect Φ p p')).mp h1 p' (Finset.mem_univ _)
    simpa using h2
  · intro h
    simp [structureFunction, h]

omit [Fintype K] in
theorem map_eq_sum_single (Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix K K ℂ) (ρ : Matrix Q Q ℂ) :
    Φ ρ = ∑ a, ∑ b, ρ a b • Φ (single a b 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- **Zero structure function means a replacement map**: `g(Φ) = 0` exactly when
`Φ ρ = Tr ρ · τ` for a fixed `τ`, i.e. the reference is uncorrelated with the output. -/
theorem structureFunction_eq_zero_iff (Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix K K ℂ) :
    structureFunction Φ = 0 ↔ ∃ τ : Matrix K K ℂ, ∀ ρ, Φ ρ = ρ.trace • τ := by
  rw [structureFunction_eq_zero_iff_choiDefect]
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · constructor
    · intro _
      refine ⟨0, fun ρ => ?_⟩
      have : ρ = 0 := Subsingleton.elim _ _
      simp [this]
    · intro _
      ext ⟨_, a⟩
      exact isEmptyElim a
  have hd : (Fintype.card Q : ℂ) ≠ 0 := by simp [Fintype.card_ne_zero]
  constructor
  · intro h
    refine ⟨ptraceB K Q (choiMatrix Φ), fun ρ => ?_⟩
    have hs : ∀ a b, Φ (single a b 1) = if a = b then ptraceB K Q (choiMatrix Φ) else 0 := by
      intro a b
      ext k l
      have := congrFun (congrFun h (k, a)) (l, b)
      rw [choiDefect_apply] at this
      have hP : ptraceB K Q (choiMatrix Φ) k l =
          ∑ q, (Fintype.card Q : ℂ)⁻¹ * Φ (single q q 1) k l := by simp
      split_ifs with hab
      · subst hab
        simp only [↓reduceIte, Matrix.zero_apply] at this ⊢
        rw [hP]
        exact mul_left_cancel₀ (inv_ne_zero hd) (by linear_combination this)
      · simp only [hab, ↓reduceIte, mul_zero, sub_zero, Matrix.zero_apply] at this ⊢
        simpa [hd] using this
    rw [map_eq_sum_single]
    simp only [hs, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.trace, Matrix.diag, Finset.sum_smul]
  · rintro ⟨τ, hτ⟩
    ext ⟨k, a⟩ ⟨l, b⟩
    rw [choiDefect_apply]
    simp only [hτ, Matrix.trace_single_eq_same, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    split_ifs with hab
    · subst hab
      rw [Matrix.trace_single_eq_same]
      field_simp
      ring
    · rw [Matrix.trace_single_eq_of_ne (h := hab)]
      ring

/-- **Decoding after a replacement map**: if `Φ ρ = Tr ρ · τ` and `Ψ` preserves the trace,
the entanglement fidelity of `Ψ ∘ Φ` with the identity is `Tr τ / d²`. -/
theorem scoreU_comp_of_replacement {Ψ : Matrix K K ℂ →ₗ[ℂ] Matrix Q Q ℂ}
    (hΨ : ∀ X, (Ψ X).trace = X.trace) {Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix K K ℂ} {τ : Matrix K K ℂ}
    (hτ : ∀ ρ, Φ ρ = ρ.trace • τ) :
    scoreU 1 (Ψ.comp Φ) = τ.trace.re / (Fintype.card Q : ℝ) ^ 2 := by
  have h : ∀ a b : Q, Ψ (Φ (single a b 1)) a b = if a = b then Ψ τ a a else 0 := by
    intro a b
    rw [hτ, map_smul]
    split_ifs with hab
    · subst hab
      simp [Matrix.trace_single_eq_same]
    · simp [Matrix.trace_single_eq_of_ne (h := hab)]
  have hsum : (∑ p : Q × Q, ∑ q : Q × Q, star ((1 : Matrix Q Q ℂ) p.1 p.2) *
      choiMatrix (Ψ.comp Φ) p q * (1 : Matrix Q Q ℂ) q.1 q.2) =
      (Fintype.card Q : ℂ)⁻¹ * τ.trace := by
    simp [Fintype.sum_prod_type, Matrix.one_apply, h]
    rw [← Finset.mul_sum, ← hΨ τ]
    rfl
  rw [scoreU, hsum, ← mul_assoc, ← mul_inv, ← sq, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_inv_mul]

/-- **Complementarity**: if the `M` share of an isometry `V : Q → M ⊗ M'` can be decoded
perfectly (`scoreU 1 = 1` after the isometric decoder `D`), the complementary map `Q → M'`
is a replacement map `ρ ↦ Tr ρ · τ`: the reference is uncorrelated with `M'`. -/
theorem exists_replacement_of_scoreU_eq_one [Nonempty Q] {M M' E : Type} [Fintype M]
    [DecidableEq M] [Fintype M'] [DecidableEq M'] [Fintype E] [DecidableEq E]
    {V : Matrix (M × M') Q ℂ} (hV : IsIsometry V) {D : Matrix (Q × E) M ℂ} (hD : IsIsometry D)
    (h : scoreU 1 ((channelOf D).comp (channelOf V)) = 1) :
    ∃ τ : Matrix M' M' ℂ, ∀ ρ, channelOf (V.submatrix (Equiv.prodComm M' M) id) ρ =
      ρ.trace • τ := by
  rw [channelOf_comp_channelOf] at h
  have hfact := (scoreU_eq_one_iff isIsometry_one (isIsometry_stineComp hD hV)).mp h
  generalize scoreVector 1 (stineComp D V) = z at hfact
  let Vr : Matrix M (M' × Q) ℂ := Matrix.of fun m p => V (m, p.1) p.2
  have hSr : D * Vr = Matrix.of fun (p : Q × E) (mq : M' × Q) =>
      z (p.2, mq.1) * (1 : Matrix Q Q ℂ) p.1 mq.2 := by
    ext ⟨o, e⟩ ⟨m', q⟩
    have := congrFun (congrFun hfact (o, (e, m'))) q
    rw [insertVector_mul_apply] at this
    rw [Matrix.of_apply, ← this]
    simp [Vr, stineComp, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hgram : (D * Vr)ᴴ * (D * Vr) = Vrᴴ * Vr := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ,
      hD.conjTranspose_mul_self, Matrix.one_mul]
  refine ⟨Matrix.of fun m' m'' => ∑ e, z (e, m') * star (z (e, m'')), fun ρ => ?_⟩
  ext m' m''
  have hent : ∀ q q', ∑ m, V (m, m') q * star (V (m, m'') q') =
      if q = q' then ∑ e, z (e, m') * star (z (e, m'')) else 0 := by
    intro q q'
    have := congrFun (congrFun hgram (m'', q')) (m', q)
    rw [hSr] at this
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Vr,
      Fintype.sum_prod_type] at this
    rw [← Finset.sum_congr rfl fun m _ => mul_comm _ _, ← this]
    by_cases hq : q = q'
    · subst hq
      simp [Matrix.one_apply, Finset.sum_ite_eq', mul_comm]
    · simp [Matrix.one_apply, hq]
  simp only [channelOf_apply, ptraceB_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id_eq,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.trace, Matrix.diag]
  calc ∑ m, ∑ q', (∑ q, V (m, m') q * ρ q q') * star (V (m, m'') q') =
      ∑ q, ∑ q', ρ q q' * ∑ m, V (m, m') q * star (V (m, m'') q') := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_comm.trans ?_
        refine (Finset.sum_congr rfl fun q' _ => Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans ?_
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ =>
          Finset.sum_congr rfl fun m _ => by ring
    _ = _ := by
        simp only [hent, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Finset.sum_mul]

/-- The reference marginal of the Choi state of a trace-preserving map is `I/d`. -/
theorem ptraceA_choiMatrix {Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix K K ℂ}
    (hΦ : ∀ X, (Φ X).trace = X.trace) :
    ptraceA K Q (choiMatrix Φ) = (Fintype.card Q : ℂ)⁻¹ • (1 : Matrix Q Q ℂ) := by
  ext a b
  have h := hΦ (single a b 1)
  simp only [Matrix.trace, Matrix.diag] at h
  simp only [ptraceA_apply, choiMatrix_apply, ← Finset.mul_sum, h, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.single_apply]
  split_ifs with hab
  · subst hab
    simp
  · simp [Ne.symm hab]

/-- **Decoupling as a product state**: `g(Φ) = 0` iff the Choi state is the product
`ρ_K ⊗ ρ_{Q̄}` of its marginals, for trace-preserving `Φ`. -/
theorem structureFunction_eq_zero_iff_product {Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix K K ℂ}
    (hΦ : ∀ X, (Φ X).trace = X.trace) :
    structureFunction Φ = 0 ↔
      choiMatrix Φ = ptraceB K Q (choiMatrix Φ) ⊗ₖ ptraceA K Q (choiMatrix Φ) := by
  rw [structureFunction_eq_zero_iff_choiDefect, choiDefect, ptraceA_choiMatrix hΦ, sub_eq_zero]

omit [Fintype K] in
theorem choiDefect_isHermitian {Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix K K ℂ} [Fintype K]
    (hΦ : (choiMatrix Φ).IsHermitian) : (choiDefect Φ).IsHermitian := by
  ext ⟨k, a⟩ ⟨l, b⟩
  have hC : ∀ p q, star (choiMatrix Φ q p) = choiMatrix Φ p q := fun p q => by
    rw [← Matrix.conjTranspose_apply, hΦ.eq]
  simp only [choiDefect, Matrix.conjTranspose_apply, Matrix.sub_apply, kroneckerMap_apply,
    ptraceB_apply, Matrix.smul_apply, Matrix.one_apply, star_sub, star_mul', star_sum, hC,
    smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp
  · simp [hab, Ne.symm hab]

/-- **The paper's trace form**: for a map with Hermitian Choi state,
`g(Φ) = Tr(ρ_{Q̄K} - I/d ⊗ ρ_K)²` (Asadi–Culf–May, `def:structurefunction`). -/
theorem structureFunction_eq_re_trace {Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix K K ℂ}
    (hΦ : (choiMatrix Φ).IsHermitian) :
    structureFunction Φ = ((choiDefect Φ * choiDefect Φ).trace).re := by
  have hH := choiDefect_isHermitian hΦ
  rw [structureFunction, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [← hH.apply p' p, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

end Structure

end NLQC.Core
