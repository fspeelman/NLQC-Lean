module

public import NLQC.Papers.BluhmBeyondClifford.RouteCorollary

@[expose] public section

/-!
# Beyond Clifford: `f`-unitary`(I, C₁ D C₀)` for a diagonal unitary `D`
-/

namespace NLQC.Papers.BluhmBeyondClifford

open Matrix NLQC NLQC.Core
open scoped Kronecker

/-! ### `Z` rotations and the Fourier decomposition -/

section Fourier

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(-1)^k` as a real number. -/
def zsignR (k : Fin 2) : ℝ := if k = 0 then 1 else -1

theorem zsignR_cast (k : Fin 2) : ((zsignR k : ℝ) : ℂ) = zsign k := by
  unfold zsignR zsign
  split_ifs <;> simp

/-- **`R_{Z,S}(φ) = exp(-iφ/2 ⊗_{j ∈ S} Z_j)`**, for the subset with indicator `s`. -/
noncomputable def rzS (s : ι → Fin 2) (φ : ℝ) : Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  diagonal fun p => Complex.exp (-(φ / 2 : ℂ) * Complex.I * zsign (dot s p))

/-- The diagonal of `∏_S R_{Z,S}(θ_S)`. -/
noncomputable def rzDiag (θ : (ι → Fin 2) → ℝ) (p : ι → Fin 2) : ℂ :=
  ∏ s, Complex.exp (-(θ s / 2 : ℂ) * Complex.I * zsign (dot s p))

theorem list_prod_diagonal {α : Type} (l : List α) (g : α → (ι → Fin 2) → ℂ) :
    (l.map fun a => diagonal (g a)).prod = diagonal fun p => (l.map fun a => g a p).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, diagonal_mul_diagonal]

/-- **The product of all `R_{Z,S}(θ_S)`** (they commute) is `diagonal (rzDiag θ)`. -/
theorem rzProd_eq (θ : (ι → Fin 2) → ℝ) :
    (Finset.univ.toList.map fun s => rzS s (θ s)).prod = diagonal (rzDiag θ) := by
  rw [show (fun s => rzS s (θ s)) = fun s => diagonal fun p =>
      Complex.exp (-(θ s / 2 : ℂ) * Complex.I * zsign (dot s p)) from rfl, list_prod_diagonal]
  congr 1
  funext p
  rw [Finset.prod_map_toList, rzDiag]

/-- The Walsh angles of a diagonal unitary `diag(d)`: `θ_S = -2⁻ⁿ⁺¹ Σ_p arg(d_p) (-1)^{s · p}`. -/
noncomputable def fourierAngle (d : (ι → Fin 2) → ℂ) (s : ι → Fin 2) : ℝ :=
  -(2 / Fintype.card (ι → Fin 2)) * ∑ p, Complex.arg (d p) * zsignR (dot s p)

theorem sum_zsign_mul (p p' : ι → Fin 2) :
    ∑ s : ι → Fin 2, zsign (dot s p') * zsign (dot s p) =
      if p' = p then (Fintype.card (ι → Fin 2) : ℂ) else 0 := by
  simp only [← zsign_add, ← dot_add_right]
  rw [sum_zsign_dot]
  congr 1
  exact propext ⟨fun h => by simpa using (eq_add_iff_eq_add.mp h.symm).symm,
    fun h => by rw [h, add_self_eq_zero']⟩

/-- **`lemma:Fourierdecomposition`**: a diagonal unitary `diag(d)` is `∏_S R_{Z,S}(θ_S)` for the
Walsh angles `θ = fourierAngle d` (exactly, including the global phase: `S = ∅` contributes
`R_{Z,∅}(θ_∅) = e^{-iθ_∅/2}`). -/
theorem rzDiag_fourierAngle {d : (ι → Fin 2) → ℂ} (hd : ∀ p, ‖d p‖ = 1) :
    rzDiag (fourierAngle d) = d := by
  funext p
  have hN : (Fintype.card (ι → Fin 2) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : ∑ s, -((fourierAngle d s : ℂ) / 2) * Complex.I * zsign (dot s p) =
      (Complex.arg (d p) : ℂ) * Complex.I := by
    simp only [fourierAngle, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_sum, Complex.ofReal_natCast, Complex.ofReal_ofNat, zsignR_cast]
    have e : ∀ s : ι → Fin 2, -(-(2 / (Fintype.card (ι → Fin 2) : ℂ)) *
        (∑ p', (Complex.arg (d p') : ℂ) * zsign (dot s p')) / 2) * Complex.I * zsign (dot s p) =
        (Fintype.card (ι → Fin 2) : ℂ)⁻¹ * Complex.I *
          ∑ p', (Complex.arg (d p') : ℂ) * (zsign (dot s p') * zsign (dot s p)) := fun s => by
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p' _ => ?_
      field_simp
    rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_zsign_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    field_simp
  rw [rzDiag, ← Complex.exp_sum, key]
  have h := Complex.norm_mul_exp_arg_mul_I (d p)
  rwa [hd p, Complex.ofReal_one, one_mul] at h

/-- **`lemma:Fourierdecomposition`, product form**: `diag(d) = ∏_S R_{Z,S}(θ_S)`. -/
theorem diagonal_eq_rzProd {d : (ι → Fin 2) → ℂ} (hd : ∀ p, ‖d p‖ = 1) :
    diagonal d = (Finset.univ.toList.map fun s => rzS s (fourierAngle d s)).prod := by
  rw [rzProd_eq, rzDiag_fourierAngle hd]

end Fourier

/-! ### The `Z`-rotation injection gadget -/

/-- The basis `R_X(-θ)|i⟩` of `f`-measure`(I, R_X(-θ))` (`b = true`), or the computational basis
(`b = false`). -/
noncomputable def measBasis (θ : ℝ) (b : Bool) (i q : Fin 2) : ℂ :=
  if b then (if i = q then (Real.cos (θ / 2) : ℂ) else Complex.I * (Real.sin (θ / 2) : ℂ))
    else compVec i q

theorem measBasis_complete (θ : ℝ) (b : Bool) (q q' : Fin 2) :
    ∑ i, measBasis θ b i q * star (measBasis θ b i q') = if q = q' then 1 else 0 := by
  cases b
  · exact compVec_complete q q'
  · have h : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    fin_cases q <;> fin_cases q' <;>
      simp [measBasis, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
      first
        | linear_combination h - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_mul_I
        | ring

theorem exp_half_I (θ : ℝ) (t : Fin 2) :
    Complex.exp (-(θ / 2 : ℂ) * Complex.I * zsign t) =
      (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I * zsign t := by
  obtain rfl | rfl : t = 0 ∨ t = 1 := by fin_cases t <;> simp
  · rw [show -(θ / 2 : ℂ) * Complex.I * zsign 0 = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; simp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    simp only [zsign_zero, mul_one]
    ring
  · rw [show -(θ / 2 : ℂ) * Complex.I * zsign 1 = ((θ / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; simp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp

/-- **The gadget on one ancilla**: `Σ_c ⟨v_a|c⟩ (-1)^{c t} = e^{-iθ(-1)^t/2} (-1)^{a t}` for the
rotated basis, and `(-1)^{a t}` for the computational basis. -/
theorem gadget_sum (θ : ℝ) (b : Bool) (a t : Fin 2) :
    ∑ c, star (measBasis θ b a c) * zsign (c * t) =
      (if b then Complex.exp (-(θ / 2 : ℂ) * Complex.I * zsign t) else 1) * zsign (a * t) := by
  cases b
  · simp [measBasis, compVec]
  · rw [exp_half_I]
    fin_cases a <;> fin_cases t <;>
      simp [measBasis, Fin.sum_univ_two, zsign, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
      ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The `Z` string left by the gadget outcomes `l`: `Σ_S l_S s`. -/
def gvec (l : (ι → Fin 2) → Fin 2) : ι → Fin 2 := fun i => ∑ s, l s * s i

theorem dot_gvec (l : (ι → Fin 2) → Fin 2) (p : ι → Fin 2) :
    dot (gvec l) p = ∑ s, l s * dot s p := by
  simp only [dot, gvec, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- **All gadgets**: with one ancilla per subset `S`, the outcome `l` and input `|p⟩`, the
ancillas contribute `∏_S e^{-iθ_S (-1)^{s · p}/2}` (rotated bases) times `(-1)^{g(l) · p}`. -/
theorem gadget_prod (θ : (ι → Fin 2) → ℝ) (b : Bool) (l : (ι → Fin 2) → Fin 2)
    (p : ι → Fin 2) :
    ∑ c : (ι → Fin 2) → Fin 2, (∏ s, star (measBasis (θ s) b (l s) (c s))) *
        zsign (∑ s, c s * dot s p) =
      (if b then rzDiag θ p else 1) * zsign (dot (gvec l) p) := by
  simp only [zsign_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s c => star (measBasis (θ s) b (l s) c) * zsign (c * dot s p))]
  simp only [gadget_sum, Finset.prod_mul_distrib, dot_gvec, zsign_sum]
  cases b <;> simp [rzDiag]

/-! ### The protocol -/

section Protocol

variable {X Y ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- The subsets of the qubits `ιA ⊕ ιB` (indicator vectors), one gadget ancilla each. -/
abbrev Sub (ιA ιB : Type) := Qb ιA ιB → Fin 2

/-- `|+⟩^{⊗ Sub}` on the ancillas. -/
noncomputable def plusCol : Matrix (Sub ιA ιB → Fin 2) Unit ℂ :=
  Matrix.of fun _ _ => bellScale (Sub ιA ιB)

theorem isIsometry_plusCol : IsIsometry (plusCol (ιA := ιA) (ιB := ιB)) := by
  ext u u'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, plusCol, Matrix.of_apply,
    star_bellScale, bellScale_mul_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Matrix.one_apply, Subsingleton.elim u u', ↓reduceIte]
  have hN : (Fintype.card (Sub ιA ιB → Fin 2) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- **The `CZ` network** `∏_S ∏_{j ∈ S} CZ_{A_j B_S}`: phase `(-1)^{Σ_S c_S (s · p)}` on
`|p⟩_A |c⟩_B`. -/
noncomputable def czNet :
    Matrix ((Qb ιA ιB → Fin 2) × (Sub ιA ιB → Fin 2)) ((Qb ιA ιB → Fin 2) × (Sub ιA ιB → Fin 2))
      ℂ :=
  diagonal fun r => zsign (∑ s, r.2 s * dot s r.1)

theorem isIsometry_czNet : IsIsometry (czNet (ιA := ιA) (ιB := ιB)) := by
  rw [IsIsometry, czNet, diagonal_conjTranspose, diagonal_mul_diagonal]
  convert diagonal_one with r
  simp [star_zsign, zsign_mul_self]

/-- **Alice's pre-processing** `V = C₁ · CZ-network · (C₀ ⊗ |+⟩^{⊗ Sub})`. -/
noncomputable def bcEncoder (C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ) :
    Matrix ((Qb ιA ιB → Fin 2) × (Sub ιA ιB → Fin 2)) (Qb ιA ιB → Fin 2) ℂ :=
  (C₁ ⊗ₖ (1 : Matrix (Sub ιA ιB → Fin 2) (Sub ιA ιB → Fin 2) ℂ)) * czNet *
    (C₀ ⊗ₖ plusCol).submatrix id (Equiv.prodUnique (Qb ιA ιB → Fin 2) Unit).symm

theorem isIsometry_bcEncoder {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : C₀ᴴ * C₀ = 1) (hC₁ : C₁ᴴ * C₁ = 1) : IsIsometry (bcEncoder C₀ C₁) :=
  ((show IsIsometry C₁ from hC₁).kronecker isIsometry_one |>.mul isIsometry_czNet).mul
    (((show IsIsometry C₀ from hC₀).kronecker isIsometry_plusCol).submatrix_equiv
      (Equiv.refl _) _)

theorem bcEncoder_apply (C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ)
    (p' : Qb ιA ιB → Fin 2) (c : Sub ιA ιB → Fin 2) (q : Qb ιA ιB → Fin 2) :
    bcEncoder C₀ C₁ (p', c) q =
      bellScale (Sub ιA ιB) * ∑ p, C₁ p' p * zsign (∑ s, c s * dot s p) * C₀ p q := by
  simp only [bcEncoder, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, czNet, diagonal_apply, Matrix.submatrix_apply, id_eq, plusCol,
    Matrix.of_apply, Prod.mk.injEq, Equiv.prodUnique_symm_apply]
  have h : ∀ x x₁, (∑ x₂, ∑ x₃, (C₁ p' x₂ * if c = x₃ then (1 : ℂ) else 0) *
      (if x₂ = x ∧ x₃ = x₁ then zsign (∑ s, x₃ s * dot s x₂) else 0)) =
      if x₁ = c then C₁ p' x * zsign (∑ s, c s * dot s x) else 0 := fun x x₁ => by
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
    rw [Finset.sum_eq_single c (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    by_cases hx : x₁ = c
    · simp [hx]
    · simp [hx, Ne.symm hx]
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- Bob's trivial inputs. -/
def bobOnes : Matrix (Unit × (Sub ιA ιB → Unit)) Unit ℂ := Matrix.of fun _ _ => 1

theorem isIsometry_bobOnes : IsIsometry (bobOnes (ιA := ιA) (ιB := ιB)) := isIsometry_ones

/-- **The second-round isometry of one party**: apply `corr l` for the gadget outcomes `l`,
keeping `l` as environment. -/
def bcCorrStine {T : Type} [DecidableEq T] (corr : (Sub ιA ιB → Fin 2) → Matrix T T ℂ) :
    Matrix (T × (Sub ιA ιB → Fin 2)) (T × (Sub ιA ιB → Fin 2)) ℂ :=
  fun r m => if r.2 = m.2 then corr m.2 r.1 m.1 else 0

theorem isIsometry_bcCorrStine {T : Type} [Fintype T] [DecidableEq T]
    {corr : (Sub ιA ιB → Fin 2) → Matrix T T ℂ} (hcorr : ∀ l, (corr l)ᴴ * corr l = 1) :
    IsIsometry (bcCorrStine corr) := by
  ext ⟨t, l⟩ ⟨t', l'⟩
  have h := congrFun (congrFun (hcorr l) t) t'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bcCorrStine, Fintype.sum_prod_type,
    Matrix.one_apply, star_ite', star_zero, ite_mul, mul_ite, zero_mul, mul_zero, Prod.mk.injEq]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hl : l = l'
  · subst hl
    simpa using h
  · simp [hl, Ne.symm hl]

/-- The Pauli string `C₀† Z^{g(l)} C₀` (`b = false`) or `C₁ Z^{g(l)} C₁†` (`b = true`):
its `X` part. -/
noncomputable def bcX {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁) (b : Bool) (l : Sub ιA ιB → Fin 2) :
    Qb ιA ιB → Fin 2 :=
  if b then hC₁.xpart 0 (gvec l) else hC₀.conjTranspose.xpart 0 (gvec l)

/-- Its `Z` part. -/
noncomputable def bcZ {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁) (b : Bool) (l : Sub ιA ιB → Fin 2) :
    Qb ιA ιB → Fin 2 :=
  if b then hC₁.zpart 0 (gvec l) else hC₀.conjTranspose.zpart 0 (gvec l)

/-- Its phase. -/
noncomputable def bcPhase {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁) (b : Bool) (l : Sub ιA ιB → Fin 2) : ℂ :=
  if b then hC₁.phase 0 (gvec l) else hC₀.conjTranspose.phase 0 (gvec l)

/-- The Pauli correction on the qubits `emb` of one party. -/
noncomputable def bcCorr {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (emb : κ' → Qb ιA ιB) (b : Bool) (l : Sub ιA ιB → Fin 2) :
    Matrix (κ' → Fin 2) (κ' → Fin 2) ℂ :=
  (pauli (fun i => bcX hC₀ hC₁ b l (emb i)) (fun i => bcZ hC₀ hC₁ b l (emb i)))ᴴ

theorem bcCorr_unitary {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (emb : κ' → Qb ιA ιB) (b : Bool) (l : Sub ιA ιB → Fin 2) :
    (bcCorr hC₀ hC₁ emb b l)ᴴ * bcCorr hC₀ hC₁ emb b l = 1 := by
  rw [bcCorr, conjTranspose_conjTranspose, pauli_mul_conjTranspose_self]

theorem bcPhase_unimodular {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁) (b : Bool) (l : Sub ιA ιB → Fin 2) :
    star (bcPhase hC₀ hC₁ b l) * bcPhase hC₀ hC₁ b l = 1 := by
  cases b
  · exact hC₀.conjTranspose.phase_unimodular _ _
  · exact hC₁.phase_unimodular _ _

/-- The ideal `f`-measure`(I, R_X(-θ))` channel (Bob's trivial input discarded). -/
noncomputable def measureRX (θ : ℝ) (b : Bool) :
    Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (measureCopy (measBasis θ b)).comp (ptraceB (Fin 2) Unit)

theorem isChannel_measureRX (θ : ℝ) (b : Bool) : IsChannel (measureRX θ b) := by
  rw [measureRX, ptraceB_eq_channelOf]
  exact (isChannel_measureCopy (measBasis_complete θ b)).comp (isChannel_channelOf isIsometry_one)

/-- **The construction of `thm:beyondClifford`**, from an `f`-unitary`(C₀† C₁†, I)` protocol
`O` and one `f`-measure`(I, R_X(-θ_S))` protocol `R S` per subset `S`. -/
noncomputable def beyondClifford {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁)
    (O : ControlledNLQC X Y (Qb ιA ιB → Fin 2) Unit (ιA → Fin 2) (ιB → Fin 2))
    (R : Sub ιA ιB → ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (f : X → Y → Bool) :
    ControlledNLQC X Y (Qb ιA ιB → Fin 2) Unit (ιA → Fin 2) (ιB → Fin 2) :=
  ((O.par (ControlledNLQC.parFamily R)).pre (fun _ => bcEncoder C₀ C₁) (fun _ => bobOnes)
      (fun _ => isIsometry_bcEncoder hC₀.1 hC₁.1) (fun _ => isIsometry_bobOnes)).post
    (fun x y => bcCorrStine (bcCorr hC₀ hC₁ Sum.inl (f x y)))
    (fun x y => bcCorrStine (bcCorr hC₀ hC₁ Sum.inr (f x y)))
    (fun _ _ => isIsometry_bcCorrStine (bcCorr_unitary hC₀ hC₁ _ _))
    (fun _ _ => isIsometry_bcCorrStine (bcCorr_unitary hC₀ hC₁ _ _))

/-- The local operations around the oracles: `Φ_O` for the `f`-unitary oracle, `Φ_F` for the
family of rotation-measurement oracles. -/
noncomputable def bcCtx {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁) (b : Bool)
    (ΦO : Matrix ((Qb ιA ιB → Fin 2) × Unit) ((Qb ιA ιB → Fin 2) × Unit) ℂ →ₗ[ℂ]
      Matrix ((ιA → Fin 2) × (ιB → Fin 2)) ((ιA → Fin 2) × (ιB → Fin 2)) ℂ)
    (ΦF : Matrix ((Sub ιA ιB → Fin 2) × (Sub ιA ιB → Unit))
        ((Sub ιA ιB → Fin 2) × (Sub ιA ιB → Unit)) ℂ →ₗ[ℂ]
      Matrix ((Sub ιA ιB → Fin 2) × (Sub ιA ιB → Fin 2))
        ((Sub ιA ιB → Fin 2) × (Sub ιA ιB → Fin 2)) ℂ) :
    Matrix ((Qb ιA ιB → Fin 2) × Unit) ((Qb ιA ιB → Fin 2) × Unit) ℂ →ₗ[ℂ]
      Matrix ((ιA → Fin 2) × (ιB → Fin 2)) ((ιA → Fin 2) × (ιB → Fin 2)) ℂ :=
  (kronMap (channelOf (bcCorrStine (bcCorr hC₀ hC₁ Sum.inl b)))
      (channelOf (bcCorrStine (bcCorr hC₀ hC₁ Sum.inr b)))).comp
    (((reindexMap (medialEquiv (ιA → Fin 2) (ιB → Fin 2) (Sub ιA ιB → Fin 2)
        (Sub ιA ιB → Fin 2))).comp
      ((kronMap ΦO ΦF).comp
        (reindexMap (medialEquiv (Qb ιA ιB → Fin 2) (Sub ιA ιB → Fin 2) Unit
          (Sub ιA ιB → Unit))))).comp
      (adConj (bcEncoder C₀ C₁ ⊗ₖ bobOnes)))

theorem channel_beyondClifford {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁)
    (O : ControlledNLQC X Y (Qb ιA ιB → Fin 2) Unit (ιA → Fin 2) (ιB → Fin 2))
    (R : Sub ιA ιB → ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (f : X → Y → Bool)
    (x : X) (y : Y) :
    (beyondClifford hC₀ hC₁ O R f).channel x y =
      bcCtx hC₀ hC₁ (f x y) (O.channel x y) ((ControlledNLQC.parFamily R).channel x y) := by
  rw [beyondClifford, ControlledNLQC.channel_post, ControlledNLQC.channel_pre,
    ControlledNLQC.channel_par]
  rfl

/-- The ideal family of rotation measurements, as `ImplementsControlled.parFamily` states it. -/
noncomputable def famTarget (θ : Sub ιA ιB → ℝ) (b : Bool) :
    Matrix ((Sub ιA ιB → Fin 2) × (Sub ιA ιB → Unit)) ((Sub ιA ιB → Fin 2) × (Sub ιA ιB → Unit))
      ℂ →ₗ[ℂ] Matrix ((Sub ιA ιB → Fin 2) × (Sub ιA ιB → Fin 2))
        ((Sub ιA ιB → Fin 2) × (Sub ιA ιB → Fin 2)) ℂ :=
  (reindexMap (ControlledNLQC.splitEquiv (Sub ιA ιB) (Fin 2) (Fin 2))).comp
    ((piKron fun s => measureRX (θ s) b).comp
      (reindexMap (ControlledNLQC.splitEquiv (Sub ιA ιB) (Fin 2) Unit).symm))

/-- **The ideal family is one product measurement**, outcomes `l` copied to both parties. -/
theorem famTarget_eq (θ : Sub ιA ιB → ℝ) (b : Bool) :
    famTarget θ b = measureMap (fun (l : Sub ιA ιB → Fin 2)
      (q : (Sub ιA ιB → Fin 2) × (Sub ιA ιB → Unit)) => ∏ s, measBasis (θ s) b (l s) (q.1 s))
      (fun l => (l, l)) := by
  simp only [famTarget, measureRX, measureCopy_comp_ptraceB_unit]
  rw [piKron_measureMap, ← LinearMap.comp_assoc, reindexMap_comp_measureMap,
    measureMap_comp_reindexMap]
  rfl

omit [DecidableEq ιA] [DecidableEq ιB] in
theorem pauli_zero_left (z : Qb ιA ιB → Fin 2) :
    pauli 0 z = diagonal fun p => zsign (dot z p) := by
  ext p p'
  simp only [pauli_apply, add_zero, diagonal_apply]
  split_ifs with h <;> simp [h]

/-- **The Kraus operator of the gadgets** on the register, for the outcomes `l`. -/
noncomputable def bcKraus (C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ)
    (θ : Sub ιA ιB → ℝ) (b : Bool) (l : Sub ιA ιB → Fin 2) :
    Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ :=
  fun p' q => ∑ c, star (∏ s, measBasis (θ s) b (l s) (c s)) * bcEncoder C₀ C₁ (p', c) q

theorem bcKraus_apply (C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ)
    (θ : Sub ιA ιB → ℝ) (b : Bool) (l : Sub ιA ιB → Fin 2) (p' q : Qb ιA ιB → Fin 2) :
    bcKraus C₀ C₁ θ b l p' q =
      ∑ c, star (∏ s, measBasis (θ s) b (l s) (c s)) * bcEncoder C₀ C₁ (p', c) q := rfl

/-- **Gadget teleportation** (`eq:RXandRZ`): the outcomes `l` leave `C₁ Z^{g(l)} D^b C₀`, with
`D = ∏_S R_{Z,S}(θ_S)`. -/
theorem bcKraus_eq (C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ)
    (θ : Sub ιA ιB → ℝ) (b : Bool) (l : Sub ιA ιB → Fin 2) :
    bcKraus C₀ C₁ θ b l = bellScale (Sub ιA ιB) •
      (C₁ * (pauli 0 (gvec l) * ((if b then diagonal (rzDiag θ) else 1) * C₀))) := by
  ext p' q
  have e : (C₁ * (pauli 0 (gvec l) * ((if b then diagonal (rzDiag θ) else 1) * C₀))) p' q =
      ∑ p, C₁ p' p * ((if b then rzDiag θ p else 1) * zsign (dot (gvec l) p)) * C₀ p q := by
    rw [pauli_zero_left, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases b <;> simp only [Matrix.mul_diagonal, Matrix.mul_one, ↓reduceIte,
      Bool.false_eq_true] <;> ring
  rw [Matrix.smul_apply, e, smul_eq_mul]
  simp only [← gadget_prod, bcKraus, bcEncoder_apply, star_prod, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-- **Undoing the Pauli string**: after the oracle `(C₀† C₁†)^{1 ⊕ f}` and the corrections,
the Kraus operator is a multiple of `I` (`f = 0`) or `C₁ D C₀` (`f = 1`). -/
theorem bc_alg {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁) (θ : Sub ιA ιB → ℝ) (b : Bool)
    (l : Sub ιA ιB → Fin 2) :
    (pauli (bcX hC₀ hC₁ b l) (bcZ hC₀ hC₁ b l))ᴴ *
        ((if b then 1 else C₀ᴴ * C₁ᴴ) * bcKraus C₀ C₁ θ b l) =
      (bellScale (Sub ιA ιB) * bcPhase hC₀ hC₁ b l) •
        (if b then C₁ * diagonal (rzDiag θ) * C₀ else 1) := by
  rw [bcKraus_eq]
  cases b
  · have h := hC₀.conjTranspose.conj_eq 0 (gvec l)
    rw [conjTranspose_conjTranspose] at h
    simp only [Matrix.mul_assoc] at h
    simp only [bcX, bcZ, bcPhase, Bool.false_eq_true, ↓reduceIte, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C₁ᴴ C₁, hC₁.1, Matrix.one_mul, h, Matrix.mul_smul,
      pauli_conjTranspose_mul_self, smul_smul]
  · have h := hC₁.conj_eq 0 (gvec l)
    have e : C₁ * (pauli 0 (gvec l) * (diagonal (rzDiag θ) * C₀)) =
        C₁ * pauli 0 (gvec l) * C₁ᴴ * (C₁ * diagonal (rzDiag θ) * C₀) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc C₁ᴴ C₁, hC₁.1, Matrix.one_mul]
    simp only [bcX, bcZ, bcPhase, ↓reduceIte, Matrix.one_mul, Matrix.mul_smul]
    rw [e, h, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      pauli_conjTranspose_mul_self, Matrix.one_mul, smul_smul]

theorem target_apply_unit {o : Type} (C : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ)
    (e : o ≃ (Qb ιA ιB → Fin 2)) (x : o) (q : Qb ιA ιB → Fin 2) (u : Unit) :
    (C.submatrix e id * dropUnit (Qb ιA ιB → Fin 2)) x (q, u) = C (e x) q := by
  cases u
  exact target_apply C e x q

set_option synthInstance.maxSize 1000 in
/-- The Kraus operator of encoding, the oracles (with `U` from the `f`-unitary oracle and the
outcomes `l` of the family) and regrouping. -/
theorem bc_mid_apply (C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ)
    (θ : Sub ιA ιB → ℝ) (b : Bool) (U : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ)
    (l : Sub ιA ιB → Fin 2) (tA : ιA → Fin 2) (aA : Sub ιA ιB → Fin 2) (tB : ιB → Fin 2)
    (aB : Sub ιA ιB → Fin 2) (q : Qb ιA ιB → Fin 2) :
    ((((U.submatrix (sumSplit ιA ιB).symm id * dropUnit (Qb ιA ιB → Fin 2)) ⊗ₖ
        (Matrix.of fun (o : (Sub ιA ιB → Fin 2) × (Sub ιA ιB → Fin 2))
          (q' : (Sub ιA ιB → Fin 2) × (Sub ιA ιB → Unit)) =>
            if o = (l, l) then star (∏ s, measBasis (θ s) b (l s) (q'.1 s)) else 0)).submatrix id
        (medialEquiv (Qb ιA ιB → Fin 2) (Sub ιA ιB → Fin 2) Unit (Sub ιA ιB → Unit))).submatrix
        (medialEquiv (ιA → Fin 2) (ιB → Fin 2) (Sub ιA ιB → Fin 2) (Sub ιA ιB → Fin 2)).symm id *
      (bcEncoder C₀ C₁ ⊗ₖ bobOnes (ιA := ιA) (ιB := ιB))) ((tA, aA), (tB, aB)) (q, ()) =
      if aA = l ∧ aB = l then (U * bcKraus C₀ C₁ θ b l) ((sumSplit ιA ιB).symm (tA, tB)) q
        else 0 := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.submatrix_apply, id_eq,
    Matrix.of_apply, bobOnes, mul_one, Equiv.prodProdProdComm_apply, Equiv.prodProdProdComm_symm,
    target_apply_unit, Finset.sum_singleton, Prod.mk.injEq,
    Finset.univ_unique]
  split_ifs with h
  · rw [Matrix.mul_apply]
    simp only [bcKraus_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  · simp

set_option synthInstance.maxSize 1000 in
theorem beyondClifford_exact {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁) (θ : Sub ιA ιB → ℝ) (b : Bool) :
    bcCtx hC₀ hC₁ b (unitaryTarget (C₀ᴴ * C₁ᴴ) 1 b) (famTarget θ b) =
      unitaryTarget 1 (C₁ * diagonal (rzDiag θ) * C₀) b := by
  rw [bcCtx, unitaryTarget_eq, famTarget_eq, measureMap_eq_krausSum,
    adConj_eq_krausSum (_ * dropUnit _), kronMap_krausSum, krausSum_comp_reindexMap,
    reindexMap_comp_krausSum, adConj_eq_krausSum (bcEncoder C₀ C₁ ⊗ₖ bobOnes), krausSum_comp,
    channelOf_eq_krausSum, channelOf_eq_krausSum, kronMap_krausSum, krausSum_comp,
    unitaryTarget_eq]
  refine krausSum_eq_adConj _ _ (fun (k : ((Sub ιA ιB → Fin 2) × (Sub ιA ιB → Fin 2)) ×
      ((Unit × (Sub ιA ιB → Fin 2)) × Unit)) => if k.1.1 = k.2.1.2 ∧ k.1.2 = k.2.1.2 then
        bellScale (Sub ιA ιB) * bcPhase hC₀ hC₁ b k.2.1.2 else 0) ?_ ?_
  · rintro ⟨⟨eA, eB⟩, ⟨⟨u, l⟩, u'⟩⟩
    ext ⟨oA, oB⟩ ⟨q, u''⟩
    cases u''
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.of_apply, bc_mid_apply]
    rw [Matrix.smul_apply, target_apply_unit, smul_eq_mul]
    simp only [bcCorrStine, ite_mul, zero_mul, mul_ite, mul_zero]
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hA : eA = l
    · by_cases hB : eB = l
      · simp only [hA, hB, ↓reduceIte]
        have e : ∀ x x₁, bcCorr hC₀ hC₁ Sum.inl b l oA x * bcCorr hC₀ hC₁ Sum.inr b l oB x₁ *
            ((if b then 1 else C₀ᴴ * C₁ᴴ) * bcKraus C₀ C₁ θ b l)
              ((sumSplit ιA ιB).symm (x, x₁)) q =
            (pauli (fun i => bcX hC₀ hC₁ b l (Sum.inl i))
                (fun i => bcZ hC₀ hC₁ b l (Sum.inl i)))ᴴ oA x *
              ((pauli (fun i => bcX hC₀ hC₁ b l (Sum.inr i))
                (fun i => bcZ hC₀ hC₁ b l (Sum.inr i)))ᴴ oB x₁ *
                ((if b then 1 else C₀ᴴ * C₁ᴴ) * bcKraus C₀ C₁ θ b l)
                  ((sumSplit ιA ιB).symm (x, x₁)) q) := fun x x₁ => by
          rw [bcCorr, bcCorr, mul_assoc]
        simp only [← ite_mul]
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => e x x₁,
          sum_split_correction, bc_alg, Matrix.smul_apply, smul_eq_mul]
      · simp [hB]
    · simp [hA]
  · have hs := bellScale_mul_self (ι := Sub ιA ιB)
    have hN : (Fintype.card (Sub ιA ιB → Fin 2) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp only [star_ite', star_zero, mul_ite, mul_zero, ite_mul, zero_mul,
      Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton]
    simp only [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have e : ∀ l, star (bellScale (Sub ιA ιB) * bcPhase hC₀ hC₁ b l) *
        (bellScale (Sub ιA ιB) * bcPhase hC₀ hC₁ b l) =
        (Fintype.card (Sub ιA ιB → Fin 2) : ℂ)⁻¹ := fun l => by
      rw [star_mul', star_bellScale, ← hs]
      linear_combination (bellScale (Sub ιA ιB) * bellScale (Sub ιA ιB)) *
        bcPhase_unimodular hC₀ hC₁ b l
    simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

set_option synthInstance.maxSize 1000 in
/-- **Error transfer**: if `O` implements `f`-unitary`(C₀† C₁†, I)` with error `ε` and each `R S`
implements `f`-measure`(I, R_X(-θ_S))` with error `δ_S`, the construction implements
`f`-unitary`(I, C₁ D C₀)`, `D = ∏_S R_{Z,S}(θ_S)`, with error `ε + Σ_S δ_S`. -/
theorem rotations_to_beyondClifford {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁)
    {O : ControlledNLQC X Y (Qb ιA ιB → Fin 2) Unit (ιA → Fin 2) (ιB → Fin 2)}
    {R : Sub ιA ιB → ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    {θ : Sub ιA ιB → ℝ} {ε : ℝ} {δ : Sub ιA ιB → ℝ}
    (hO : ImplementsControlled O f (unitaryTarget (C₀ᴴ * C₁ᴴ) 1) ε)
    (hR : ∀ s, ImplementsControlled (R s) f (measureRX (θ s)) (δ s)) :
    ImplementsControlled (beyondClifford hC₀ hC₁ O R f) f
      (unitaryTarget 1 (C₁ * diagonal (rzDiag θ) * C₀)) (ε + ∑ s, δ s) := by
  intro x y
  have hF := ImplementsControlled.parFamily (fun s b => isChannel_measureRX (θ s) b) hR x y
  have hU := (hC₀.conjTranspose.mul hC₁.conjTranspose).1
  rw [channel_beyondClifford, ← beyondClifford_exact hC₀ hC₁ θ (f x y), bcCtx, bcCtx]
  refine (diamondError_channel_comp_le ((isChannel_channelOf (isIsometry_bcCorrStine
      (bcCorr_unitary hC₀ hC₁ _ _))).kronMap (isChannel_channelOf (isIsometry_bcCorrStine
      (bcCorr_unitary hC₀ hC₁ _ _)))) _ _).trans
    ((diamondError_comp_channel_le (isChannel_adConj ((isIsometry_bcEncoder hC₀.1 hC₁.1).kronecker
      isIsometry_bobOnes)) _ _).trans
    ((diamondError_channel_comp_le (isChannel_reindexMap _) _ _).trans
    ((diamondError_comp_channel_le (isChannel_reindexMap _) _ _).trans
    ((diamondError_kronMap_le (ControlledNLQC.isChannel_channel _ x y)
      (isChannel_unitaryTarget hU (by simp) _)).trans ?_))))
  exact add_le_add (hO x y) hF

/-- **`thm:beyondClifford`, from rotation measurements**: let `U = C₁ D C₀` with `C₀, C₁`
Clifford on `n = |ιA| + |ιB|` qubits and `D = diag(d)` diagonal unitary, and let
`θ = fourierAngle d` (`lemma:Fourierdecomposition`). From an `f`-measure`(I, H)` protocol with
error `δ` (used `3n` times, through `f`-Bell and `thm:fcliffordunitary` for
`f`-unitary`(C₀† C₁†, I)`) and one `f`-measure`(I, R_X(-θ_S))` protocol with error `δ_S` per
subset `S` of the qubits (`2ⁿ` of them), the construction implements `f`-unitary`(I, U)` with
error `3n δ + Σ_S δ_S`. The paper further reduces each `f`-measure`(I, R_X(-θ_S))` to
`f`-measure`(I, H)` by `fmeasureEquivalence` in `MeasureEquivalence.lean`. -/
theorem fBB84_rotations_to_beyondClifford
    {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ} (hC₀ : IsClifford C₀)
    (hC₁ : IsClifford C₁) {d : (Qb ιA ιB → Fin 2) → ℂ} (hd : ∀ p, ‖d p‖ = 1)
    {f : X → Y → Bool} {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {δ : ℝ}
    (hP : ImplementsControlled P f (measureIH Unit) δ)
    {R : Sub ιA ιB → ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {δR : Sub ιA ιB → ℝ}
    (hR : ∀ s, ImplementsControlled (R s) f (measureRX (fourierAngle d s)) (δR s)) :
    ImplementsControlled (beyondClifford hC₀ hC₁
        (cliffUnitary (hC₀.conjTranspose.mul hC₁.conjTranspose) isClifford_one
          (cliffMeasure isClifford_bellSwitch0 isClifford_bellSwitch1
            (bellFamily (ι := Kb ιA ιB) (bellUnitBob (fBellOfMeasure f P))) f) f) R f) f
      (unitaryTarget 1 (C₁ * diagonal d * C₀))
      (3 * (Fintype.card ιA + Fintype.card ιB) * δ + ∑ s, δR s) := by
  have h := rotations_to_beyondClifford hC₀ hC₁
    (fBell_to_cliffordUnitary (hC₀.conjTranspose.mul hC₁.conjTranspose) isClifford_one
      (bellUnitBob_implements (fBB84_to_fBell f P hP))) hR
  rwa [rzDiag_fourierAngle hd] at h

end Protocol

end NLQC.Papers.BluhmBeyondClifford
