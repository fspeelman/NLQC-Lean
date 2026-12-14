module

public import NLQC.Core.Channels.ChoiDiamond
public import NLQC.Core.Channels.ChannelAlgebra

@[expose] public section

/-!
# Decoding the complementary channel of an almost-replacement channel

If a channel `N = Tr_E (W · W†)` is `δ`-close in diamond error to the replacement channel
`X ↦ Tr X · σ`, the environment `E` carries the input: there is a decoder `T : E → Q` with
`diamondError (T ∘ N^c) id ≤ d √(2δ)`, `N^c = Tr_M (W · W†)`, `d = dim Q`
(`exists_complementary_decoder`). This is the information–disturbance trade-off of
Kretschmann–Schlingemann–Werner, used for the CDQS-to-routing arrow of arXiv:2505.23893v3.

Proof: Uhlmann's theorem (`exists_isometry_overlap_ge`) on the Choi states of `N` and of the
replacement channel, whose purifications are `W Ω` and `|√σ⟩ ⊗ Ω`; the trace distance of the
Choi states is at most `δ` (`half_traceNorm_choi_sub_le_diamondError`), and the decoded Choi
state is `√(2δ)`-close to the maximally entangled state in purified distance. The dimension
factor comes from `diamondError_le_card_mul_choi`; the sharper constant of the paper
(`2√δ` in full norm, a minimax argument) is not needed for the reductions.

* `replaceMap σ`: `X ↦ Tr X · σ`.
* `purif F`: the normalized purification matrix of the Choi state of `channelOf F`
  (`choiMatrix_channelOf_eq_purif`).
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Math NLQC.Core.Broadcast
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius Kronecker

/-! ### Replacement channels -/

section Replace

variable {ι M : Type} [Fintype ι] [Fintype M]

/-- **The replacement channel** `X ↦ Tr X · σ` (a simulator `S` composed with `Tr`). -/
def replaceMap (σ : Matrix M M ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix M M ℂ where
  toFun X := trace X • σ
  map_add' X Y := by rw [trace_add, add_smul]
  map_smul' c X := by rw [trace_smul, smul_assoc]; rfl

omit [Fintype M] in
@[simp] theorem replaceMap_apply (σ : Matrix M M ℂ) (X : Matrix ι ι ℂ) :
    replaceMap σ X = trace X • σ := rfl

end Replace

/-! ### Choi purifications -/

section Purif

variable {ι κ ε : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ε]

/-- `1/√d` as a complex number, `d = |ι|`. -/
noncomputable def invSqrtDim (ι : Type) [Fintype ι] : ℂ := ((√(Fintype.card ι : ℝ))⁻¹ : ℝ)

omit [DecidableEq ι] in
theorem invSqrtDim_mul_self [Nonempty ι] :
    invSqrtDim ι * invSqrtDim ι = (Fintype.card ι : ℂ)⁻¹ := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [invSqrtDim, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd.le]
  push_cast; rfl

omit [DecidableEq ι] in
theorem star_invSqrtDim : star (invSqrtDim ι) = invSqrtDim ι := by
  rw [invSqrtDim, Complex.star_def, Complex.conj_ofReal]

omit [DecidableEq ι] in
theorem card_mul_invSqrtDim_sq [Nonempty ι] :
    (Fintype.card ι : ℂ) * (invSqrtDim ι * invSqrtDim ι) = 1 := by
  have hd : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [invSqrtDim_mul_self, mul_inv_cancel₀ hd]

/-- The normalized purification of the Choi state of `channelOf F`:
`(k, i), e ↦ F (k, e) i / √d`. -/
noncomputable def purif (F : Matrix (κ × ε) ι ℂ) : Matrix (κ × ι) ε ℂ :=
  Matrix.of fun p e => invSqrtDim ι * F (p.1, e) p.2

omit [Fintype κ] in
theorem choiMatrix_channelOf_eq_purif [Nonempty ι] (F : Matrix (κ × ε) ι ℂ) :
    choiMatrix (channelOf F) = purif F * (purif F)ᴴ := by
  ext p q
  rw [choiMatrix_channelOf]
  simp only [purif, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
    star_invSqrtDim, Finset.mul_sum, ← invSqrtDim_mul_self (ι := ι)]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem trace_purif_mul [Nonempty ι] [DecidableEq κ] {F : Matrix (κ × ε) ι ℂ}
    (hF : IsIsometry F) : trace (purif F * (purif F)ᴴ) = 1 := by
  rw [← choiMatrix_channelOf_eq_purif]
  exact trace_choiMatrix_channelOf_eq_one hF

end Purif

/-! ### The decoder -/

section Recovery

variable {Q M E : Type} [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M] [Fintype E]
  [DecidableEq E]

/-- The purification `|√σ⟩ ⊗ Ω/√d` of the Choi state `σ ⊗ 1/d` of the replacement channel,
indexed `(m, i), (m', j)`. -/
noncomputable def replacePurif (Q : Type) [Fintype Q] [DecidableEq Q] (σ : Matrix M M ℂ) :
    Matrix (M × Q) (M × Q) ℂ :=
  Matrix.of fun x y => invSqrtDim Q * msqrt σ x.1 y.1 * (if x.2 = y.2 then 1 else 0)

omit [Fintype E] [DecidableEq E] in
theorem msqrt_sum_mul_star {σ : Matrix M M ℂ} (hσ : σ.PosSemidef) (m m' : M) :
    ∑ k, msqrt σ m k * star (msqrt σ m' k) = σ m m' := by
  have h : σ = msqrt σ * (msqrt σ)ᴴ := by rw [(msqrt_isHermitian σ).eq, msqrt_mul_self hσ]
  conv_rhs => rw [h]
  simp [Matrix.mul_apply]

omit [Fintype E] [DecidableEq E] in
theorem choiMatrix_replaceMap [Nonempty Q] {σ : Matrix M M ℂ} (hσ : σ.PosSemidef) :
    choiMatrix (replaceMap σ : Matrix Q Q ℂ →ₗ[ℂ] Matrix M M ℂ) =
      replacePurif Q σ * (replacePurif Q σ)ᴴ := by
  ext ⟨m, i⟩ ⟨m', j⟩
  simp only [choiMatrix_apply, replaceMap_apply, Matrix.smul_apply, smul_eq_mul, replacePurif,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    star_mul', star_invSqrtDim, apply_ite star, star_one, star_zero]
  have hR : ∀ x : M, ∑ x_1 : Q, (invSqrtDim Q * msqrt σ m x * if i = x_1 then 1 else 0) *
      (invSqrtDim Q * star (msqrt σ m' x) * if j = x_1 then 1 else 0) =
      if i = j then (Fintype.card Q : ℂ)⁻¹ * (msqrt σ m x * star (msqrt σ m' x)) else 0 := by
    intro x
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    split_ifs with h1
    · rw [← invSqrtDim_mul_self (ι := Q)]; ring
    · rfl
  simp only [hR]
  by_cases hij : i = j
  · subst hij
    simp only [trace_single_eq_same, ↓reduceIte, one_mul, ← Finset.mul_sum,
      msqrt_sum_mul_star hσ]
  · simp only [trace_single_eq_of_ne i j (1 : ℂ) hij, hij, ↓reduceIte, zero_mul, mul_zero,
      Finset.sum_const_zero]

/-- The target purification `Ω/√d ⊗ |√σ⟩` of the maximally entangled state, with the decoder's
environment `M ⊕ E` (only the `M` part is used). -/
noncomputable def idPurif (Q : Type) [Fintype Q] [DecidableEq Q] (σ : Matrix M M ℂ) (E : Type) :
    Matrix (Q × Q) ((M ⊕ E) × M) ℂ :=
  Matrix.of fun p v => Sum.elim (fun m' => invSqrtDim Q * (if p.1 = p.2 then 1 else 0) *
    msqrt σ v.2 m') (fun _ => 0) v.1

omit [DecidableEq E] in
theorem choiMatrix_id_eq [Nonempty Q] {σ : Matrix M M ℂ} (hσ : σ.PosSemidef)
    (hσ1 : trace σ = 1) :
    choiMatrix (LinearMap.id : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ) =
      idPurif Q σ E * (idPurif Q σ E)ᴴ := by
  ext ⟨q, i⟩ ⟨q', j⟩
  have hs : ∑ m', ∑ m, msqrt σ m m' * star (msqrt σ m m') = 1 := by
    rw [Finset.sum_comm]
    simp only [msqrt_sum_mul_star hσ]
    exact hσ1
  simp only [choiMatrix_apply, LinearMap.id_apply, Matrix.single_apply, idPurif,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, star_zero, mul_zero, Finset.sum_const_zero,
    add_zero, star_mul', star_invSqrtDim, apply_ite star, star_one]
  have e : ∀ m' m, invSqrtDim Q * (if q = i then 1 else 0) * msqrt σ m m' *
      (invSqrtDim Q * (if q' = j then 1 else 0) * star (msqrt σ m m')) =
      (Fintype.card Q : ℂ)⁻¹ * ((if q = i then 1 else 0) * (if q' = j then 1 else 0)) *
        (msqrt σ m m' * star (msqrt σ m m')) := fun m' m => by
    rw [← invSqrtDim_mul_self (ι := Q)]; ring
  simp only [e, ← Finset.mul_sum, hs, mul_one]
  by_cases h1 : q = i <;> by_cases h2 : q' = j <;> simp [h1, h2, eq_comm]

/-- **The decoder**: the dilated Uhlmann isometry `T₀ : E → (M × Q) ⊕ E` read as
`E → Q ⊗ (M ⊕ E)`, the defect block spread uniformly over `Q`. -/
noncomputable def decoderOf (T₀ : Matrix ((M × Q) ⊕ E) E ℂ) : Matrix (Q × (M ⊕ E)) E ℂ :=
  Matrix.of fun r e => Sum.elim (fun m => T₀ (Sum.inl (m, r.1)) e)
    (fun e' => invSqrtDim Q * T₀ (Sum.inr e') e) r.2

omit [DecidableEq Q] [DecidableEq M] in
theorem isIsometry_decoderOf [Nonempty Q] {T₀ : Matrix ((M × Q) ⊕ E) E ℂ} (hT : IsIsometry T₀) :
    IsIsometry (decoderOf T₀) := by
  have h := hT
  unfold IsIsometry at h ⊢
  ext e e''
  have he := congrFun (congrFun h e) e''
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type] at he
  rw [← he]
  simp only [decoderOf, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, star_mul',
    star_invSqrtDim, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_comm
  · have e1 : ∀ e', invSqrtDim Q * star (T₀ (Sum.inr e') e) * (invSqrtDim Q * T₀ (Sum.inr e') e'')
        = (invSqrtDim Q * invSqrtDim Q) * (star (T₀ (Sum.inr e') e) * T₀ (Sum.inr e') e'') :=
      fun e' => by ring
    simp only [e1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← mul_assoc, card_mul_invSqrtDim_sq, one_mul]

omit [DecidableEq E] in
theorem trace_replacePurif_mul [Nonempty Q] {σ : Matrix M M ℂ} (hσ : σ.PosSemidef)
    (hσ1 : trace σ = 1) : trace (replacePurif Q σ * (replacePurif Q σ)ᴴ) = 1 := by
  rw [← choiMatrix_replaceMap hσ]
  have hd : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ∀ p : M × Q, choiMatrix (replaceMap σ : Matrix Q Q ℂ →ₗ[ℂ] Matrix M M ℂ) p p =
      (Fintype.card Q : ℂ)⁻¹ * σ p.1 p.1 := fun p => by
    rw [choiMatrix_apply, replaceMap_apply, trace_single_eq_same, one_smul]
  rw [Matrix.trace]
  simp only [diag, e, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  exact hσ1

omit [DecidableEq E] in
theorem trace_idPurif_mul [Nonempty Q] {σ : Matrix M M ℂ} (hσ : σ.PosSemidef)
    (hσ1 : trace σ = 1) : trace (idPurif Q σ E * (idPurif Q σ E)ᴴ) = 1 := by
  rw [← choiMatrix_id_eq hσ hσ1]
  have hd : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Matrix.trace]
  simp only [diag, choiMatrix_apply, LinearMap.id_apply, Matrix.single_apply,
    Fintype.sum_prod_type, and_self, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [mul_inv_cancel₀ hd]

omit [DecidableEq E] in
/-- The overlap of the decoded Choi purification with the target is the Uhlmann overlap. -/
theorem frobInner_idPurif_purif (σ : Matrix M M ℂ) (W : Matrix (M × E) Q ℂ)
    (T₀ : Matrix ((M × Q) ⊕ E) E ℂ) :
    frobInner (idPurif Q σ E) (purif (stineComp (decoderOf T₀)
        (W.submatrix (Equiv.prodComm E M) id))) =
      ∑ x, ∑ g, star (replacePurif Q σ x g) * (purif W * T₀ᵀ) x (Sum.inl g) := by
  let e : (Q × Q) × (M × M) ≃ (M × Q) × (M × Q) :=
    { toFun := fun z => ((z.2.2, z.1.2), (z.2.1, z.1.1))
      invFun := fun w => ((w.2.2, w.1.2), (w.2.1, w.1.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hL : frobInner (idPurif Q σ E) (purif (stineComp (decoderOf T₀)
        (W.submatrix (Equiv.prodComm E M) id))) =
      ∑ z : (Q × Q) × (M × M), star (invSqrtDim Q * (if z.1.1 = z.1.2 then 1 else 0) *
        msqrt σ z.2.2 z.2.1) * (invSqrtDim Q * ∑ e, T₀ (Sum.inl (z.2.1, z.1.1)) e *
          W (z.2.2, e) z.1.2) := by
    simp only [frobInner, Fintype.sum_prod_type, Fintype.sum_sum_type, idPurif, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, star_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp only [purif, stineComp, decoderOf, Matrix.of_apply, Matrix.submatrix_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      Equiv.prodAssoc_symm_apply, Sum.elim_inl, Equiv.prodComm_apply, Prod.swap_prod_mk, id]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [hL, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun ⟨⟨q, i⟩, ⟨m', m⟩⟩ => ?_
  simp only [e, Equiv.coe_fn_mk, replacePurif, purif, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : q = i
  · subst h
    simp only [↓reduceIte, mul_one]
    ring
  · simp [h, Ne.symm h]

/-- **Decoding the complementary channel** (information–disturbance). If the channel
`channelOf W` (keep `M`, discard `E`) is within diamond error `δ` of the replacement channel
by `σ`, an isometric decoder `T : E → Q ⊗ (M ⊕ E)` recovers the input from the complementary
output `E` with diamond error at most `d √(2δ)`, `d = |Q|`. -/
theorem exists_complementary_decoder [Nonempty Q] {W : Matrix (M × E) Q ℂ} (hW : IsIsometry W)
    {σ : Matrix M M ℂ} (hσ : σ.PosSemidef) (hσ1 : trace σ = 1) {δ : ℝ}
    (h : diamondError (channelOf W) (replaceMap σ) ≤ δ) :
    ∃ T : Matrix (Q × (M ⊕ E)) E ℂ, IsIsometry T ∧
      diamondError ((channelOf T).comp (channelOf (W.submatrix (Equiv.prodComm E M) id)))
        LinearMap.id ≤ Fintype.card Q * √(2 * δ) := by
  set A := purif W
  set B := replacePurif Q σ
  have hA1 : trace (A * Aᴴ) = 1 := trace_purif_mul hW
  have hB1 : trace (B * Bᴴ) = 1 := trace_replacePurif_mul hσ hσ1
  have hD : traceDist (A * Aᴴ) (B * Bᴴ) ≤ δ := by
    have h1 := half_traceNorm_choi_sub_le_diamondError (channelOf W)
      (replaceMap σ : Matrix Q Q ℂ →ₗ[ℂ] Matrix M M ℂ)
    rw [choiMatrix_channelOf_eq_purif, choiMatrix_replaceMap hσ] at h1
    exact h1.trans h
  obtain ⟨T₀, hT₀, hov⟩ := exists_isometry_overlap_ge A B hA1 hB1
  refine ⟨decoderOf T₀, isIsometry_decoderOf hT₀, ?_⟩
  have hWc : IsIsometry (W.submatrix (Equiv.prodComm E M) id) :=
    hW.submatrix_equiv _ (Equiv.refl _)
  set F := stineComp (decoderOf T₀) (W.submatrix (Equiv.prodComm E M) id)
  have hF : IsIsometry F := isIsometry_stineComp (isIsometry_decoderOf hT₀) hWc
  set P := purif F
  set Z := idPurif Q σ E
  have hP1 : ‖P‖ ^ 2 = 1 := by
    have e := frobInner_self_eq_norm_sq P
    rw [frobInner_eq_trace, trace_mul_comm, trace_purif_mul hF] at e
    exact_mod_cast e.symm
  have hZ1 : ‖Z‖ ^ 2 = 1 := by
    have e := frobInner_self_eq_norm_sq Z
    rw [frobInner_eq_trace, trace_mul_comm, trace_idPurif_mul hσ hσ1] at e
    exact_mod_cast e.symm
  have hP : ‖P‖ = 1 := by nlinarith [norm_nonneg P]
  have hZ : ‖Z‖ = 1 := by nlinarith [norm_nonneg Z]
  have hov' : 1 - δ ≤ (frobInner Z P).re := by
    rw [frobInner_idPurif_purif]
    linarith
  have hPZ : ‖P - Z‖ ≤ √(2 * δ) := by
    have e := frobNorm_sub_sq P Z
    rw [hP1, hZ1] at e
    rw [← Real.sqrt_sq (norm_nonneg (P - Z))]
    exact Real.sqrt_le_sqrt (by linarith)
  have htr : traceNorm (P * Pᴴ - Z * Zᴴ) ≤ 2 * √(2 * δ) := by
    have e := traceNorm_gram_sub_le Pᴴ Zᴴ
    rw [conjTranspose_conjTranspose, conjTranspose_conjTranspose, ← conjTranspose_sub,
      Matrix.frobenius_norm_conjTranspose, Matrix.frobenius_norm_conjTranspose,
      Matrix.frobenius_norm_conjTranspose, hP, hZ] at e
    linarith
  have hchoi : choiMatrix ((channelOf (decoderOf T₀)).comp
      (channelOf (W.submatrix (Equiv.prodComm E M) id))) -
        choiMatrix (LinearMap.id : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ) = P * Pᴴ - Z * Zᴴ := by
    rw [channelOf_comp_channelOf, choiMatrix_channelOf_eq_purif, choiMatrix_id_eq (E := E) hσ hσ1]
  refine (diamondError_le_card_mul_choi _ _).trans ?_
  rw [hchoi]
  have hd : (0 : ℝ) ≤ Fintype.card Q := Nat.cast_nonneg _
  calc (Fintype.card Q : ℝ) * (traceNorm (P * Pᴴ - Z * Zᴴ) / 2)
      ≤ Fintype.card Q * (2 * √(2 * δ) / 2) := by gcongr
    _ = Fintype.card Q * √(2 * δ) := by ring

end Recovery

end NLQC.Core
