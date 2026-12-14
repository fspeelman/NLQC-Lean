module

public import NLQC.Core.CDQS.RouteRank
public import NLQC.Core.Protocols.QubitBases

@[expose] public section

/-!
# Rank lower bounds for one-sided-perfect `f`-BB84
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

section General

variable {Q M M' : Type} [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M]
  [Fintype M'] [DecidableEq M']

omit [DecidableEq M] in
theorem channelOf_single_apply {K E : Type} [Fintype E] (F : Matrix (K × E) Q ℂ) (a b : Q)
    (k l : K) : channelOf F (single a b 1) k l = ∑ e, F (k, e) a * star (F (l, e) b) := by
  simp only [channelOf_apply, ptraceB_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.single_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [ite_and, Finset.sum_ite_eq]

omit [DecidableEq M] [DecidableEq M'] in
/-- **Complementarity**: `Tr(C(E_{aa}) C(E_{bb})) = ‖Cᶜ(E_{ab})‖₂²` for the map `C` of an
operator `V : Q → M ⊗ M'` onto `M` and its complement `Cᶜ` onto `M'`. -/
theorem trace_channelOf_single_mul (V : Matrix (M × M') Q ℂ) (a b : Q) :
    (channelOf V (single a a 1) * channelOf V (single b b 1)).trace =
      ((∑ i, ∑ j, Complex.normSq
        (channelOf (V.submatrix (Equiv.prodComm M' M) id) (single a b 1) i j) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, channelOf_single_apply,
    Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id_eq, Complex.ofReal_sum,
    ← Complex.mul_conj, map_sum, map_mul, Complex.star_def, Complex.conj_conj, Finset.sum_mul,
    Finset.mul_sum]
  rw [NLQC.Math.sum_comm_pairs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring

/-- **Perfect discrimination kills the complementary coherence**: if decoding the `M` share
of `V` with `D` never outputs `o ≠ q` on `|q⟩`, then `Cᶜ(E_{q₁q₂}) = 0` for `q₁ ≠ q₂`. -/
theorem complement_single_eq_zero_of_perfect {E : Type} [Fintype E] [DecidableEq E]
    (V : Matrix (M × M') Q ℂ) {D : Matrix (Q × E) M ℂ} (hD : IsIsometry D)
    (hperf : ∀ q o, o ≠ q → ((channelOf D).comp (channelOf V) (single q q 1)) o o = 0)
    {q₁ q₂ : Q} (hq : q₁ ≠ q₂) :
    channelOf (V.submatrix (Equiv.prodComm M' M) id) (single q₁ q₂ 1) = 0 := by
  rw [channelOf_comp_channelOf] at hperf
  set S := stineComp D V
  have hzero : ∀ q o, o ≠ q → ∀ e m', S (o, (e, m')) q = 0 := by
    intro q o ho e m'
    have h := hperf q o ho
    rw [channelOf_single_apply] at h
    have h' : ∑ p : E × M', Complex.normSq (S (o, p) q) = 0 := by
      have := congrArg Complex.re h
      simpa [← Complex.mul_conj, Complex.normSq_eq_conj_mul_self, Complex.star_def,
        mul_comm, Complex.normSq_apply] using this
    have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => Complex.normSq_nonneg (S (o, p) q)).mp
      h' (e, m') (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.mp this
  let Vr : Matrix M (M' × Q) ℂ := Matrix.of fun m p => V (m, p.1) p.2
  have hSr : ∀ (p : Q × E) (m' : M') (q : Q), (D * Vr) p (m', q) = S (p.1, (p.2, m')) q := by
    intro p m' q
    simp [S, Vr, stineComp, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hgram : (D * Vr)ᴴ * (D * Vr) = Vrᴴ * Vr := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ,
      hD.conjTranspose_mul_self, Matrix.one_mul]
  ext m' n'
  rw [channelOf_single_apply, Matrix.zero_apply]
  have h := congrFun (congrFun hgram (n', q₂)) (m', q₁)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hSr] at h
  have hl : ∑ p : Q × E, star (S (p.1, (p.2, n')) q₂) * S (p.1, (p.2, m')) q₁ = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases h1 : p.1 = q₁
    · rw [hzero q₂ p.1 (h1 ▸ hq) p.2 n', star_zero, zero_mul]
    · rw [hzero q₁ p.1 h1 p.2 m', mul_zero]
  rw [hl] at h
  simp only [Vr, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, id_eq] at h ⊢
  rw [Finset.sum_congr rfl fun m _ => mul_comm _ _]
  exact h.symm

/-- **A coherence-free qubit map guesses the Hadamard basis at random**: if a trace-preserving
`Ψ` kills `E₀₁` and `E₁₀`, then `Σ_b ⟨b|Ψ(|h_b⟩⟨h_b|)|b⟩ = 1`, i.e. success probability `1/2`. -/
theorem sum_hadamard_eq_one {Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (htr : ∀ X, (Ψ X).trace = X.trace) (h01 : Ψ (single 0 1 1) = 0)
    (h10 : Ψ (single 1 0 1) = 0) :
    ∑ b, Ψ (vecMulVec (hadVec b) (star (hadVec b))) b b = 1 := by
  have hh := sqrt_two_inv_mul_self
  have hst := star_sqrt_two_inv
  have hdec : ∀ b, vecMulVec (hadVec b) (star (hadVec b)) =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (if b = 1 then (-1 / 2 : ℂ) else 1 / 2) • (single 0 1 1 + single 1 0 1) := by
    intro b
    ext i j
    fin_cases b <;> fin_cases i <;> fin_cases j <;>
      simp [hadVec, vecMulVec_apply, hst, hh] <;>
      first | linear_combination hh | linear_combination -hh | norm_num
  simp only [hdec, map_add, map_smul, h01, h10, add_zero, smul_zero, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  rw [← Finset.mul_sum]
  have := htr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at this
  rw [this]
  norm_num

end General

section Protocol

theorem channelOf_vecMulVec_apply_self {ι K E : Type} [Fintype ι] [Fintype E]
    (F : Matrix (K × E) ι ℂ) (w : ι → ℂ) (k : K) :
    channelOf F (vecMulVec w (star w)) k k = ((∑ e, Complex.normSq ((F *ᵥ w) (k, e)) : ℝ) : ℂ) := by
  simp only [channelOf_apply, ptraceB_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Complex.mul_conj, Matrix.mul_apply]
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.conjTranspose_apply, Pi.star_apply,
    mulVec, dotProduct, map_sum, map_mul, Complex.star_def, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem single_conj_symm {K E : Type} [Fintype E] (F : Matrix (K × E) (Fin 2) ℂ) (k l : K) :
    channelOf F (single 1 0 1) k l = star (channelOf F (single 0 1 1) l k) := by
  rw [channelOf_single_apply, channelOf_single_apply, star_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [star_mul', star_star, mul_comm]

namespace ControlledNLQC

variable {X Y : Type}

/-- The BB84 state `H^θ|b⟩⟨b|H^θ` (`θ = false`: computational, `true`: Hadamard). -/
noncomputable def bb84State (θ : Bool) (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  vecMulVec (qubitBasis θ b) (star (qubitBasis θ b))

theorem bb84State_false (b : Fin 2) : bb84State false b = single b b 1 := by
  ext i j
  fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [bb84State, qubitBasis, compVec, vecMulVec_apply]

/-- **`f`-BB84 success probability** on inputs `(x, y)` in basis `θ`: the probability that both
parties output `b` on input `H^θ|b⟩`, `b` uniform (outputs read in the computational basis). -/
noncomputable def bb84Success (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (θ : Bool)
    (x : X) (y : Y) : ℝ :=
  (1 / 2) * ∑ b, (P.channel x y (reindexMap (Equiv.prodUnique (Fin 2) Unit).symm
    (bb84State θ b)) (b, b) (b, b)).re

/-- The probability that one party (`false`: Alice, `true`: Bob) alone outputs `b`. -/
noncomputable def bb84Guess (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (party θ : Bool)
    (x : X) (y : Y) : ℝ :=
  (1 / 2) * ∑ b, (P.routeOutput party x y (bb84State θ b) b b).re

/-- **`(ε₀, ε₁)`-correct `f`-BB84** (Asadi–Culf–May `def:qubitfbb84`, Hasegawa–Mataraarachchi
§4): success probability at least `1 - ε₀` on the `0`-inputs (computational basis) and at least
`1 - ε₁` on the `1`-inputs (Hadamard basis). -/
def IsBB84Correct (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (f : X → Y → Bool)
    (ε₀ ε₁ : ℝ) : Prop :=
  ∀ x y, 1 - (if f x y then ε₁ else ε₀) ≤ bb84Success P (f x y) x y

theorem reindex_bb84State (θ : Bool) (b : Fin 2) :
    reindexMap (Equiv.prodUnique (Fin 2) Unit).symm (bb84State θ b) =
      vecMulVec (fun p : Fin 2 × Unit => qubitBasis θ b p.1)
        (star fun p : Fin 2 × Unit => qubitBasis θ b p.1) := by
  ext p q
  simp [bb84State, vecMulVec_apply]

theorem channel_entry_nonneg (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (θ : Bool)
    (b : Fin 2) (x : X) (y : Y) (o : Fin 2 × Fin 2) :
    0 ≤ (P.channel x y (reindexMap (Equiv.prodUnique (Fin 2) Unit).symm (bb84State θ b))
      o o).re := by
  rw [reindex_bb84State]
  change 0 ≤ (channelOf _ _ o o).re
  rw [channelOf_vecMulVec_apply_self, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Joint success is at most each party's guessing probability. -/
theorem bb84Success_le_guess (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (party θ : Bool) (x : X) (y : Y) : bb84Success P θ x y ≤ bb84Guess P party θ x y := by
  unfold bb84Success bb84Guess
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (by norm_num)
  cases party
  · simp only [routeOutput, Bool.false_eq_true, ↓reduceIte, LinearMap.comp_apply,
      ptraceB_apply, Complex.re_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun o _ => channel_entry_nonneg P θ b x y _)
  · simp only [routeOutput, ↓reduceIte, LinearMap.comp_apply, ptraceA_apply, Complex.re_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun o _ => channel_entry_nonneg P θ b x y _)

theorem routeOutput_eq_channelOf (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (party : Bool) (x : X) (y : Y) :
    ∃ (E : Type) (_ : Fintype E) (S : Matrix (Fin 2 × E) (Fin 2) ℂ), IsIsometry S ∧
      P.routeOutput party x y = channelOf S := by
  cases party
  · exact ⟨_, inferInstance, _, isIsometry_stineComp (P.decA_isometry x y)
      (P.isIsometry_aliceMid x y), by rw [routeOutput_false, channelOf_comp_channelOf]⟩
  · exact ⟨_, inferInstance, _, isIsometry_stineComp (P.decB_isometry x y)
      (P.isIsometry_bobMid x y), by rw [routeOutput_true, channelOf_comp_channelOf]⟩

/-- **Perfect guessing**: a guessing probability one in the computational basis means the party
never outputs `o ≠ b` on `|b⟩`. -/
theorem routeOutput_wrong_eq_zero (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (party : Bool) {x : X} {y : Y} (h : 1 ≤ bb84Guess P party false x y) (b o : Fin 2)
    (hob : o ≠ b) : P.routeOutput party x y (single b b 1) o o = 0 := by
  obtain ⟨E, _, S, hS, hSeq⟩ := P.routeOutput_eq_channelOf party x y
  have hent : ∀ c o' : Fin 2, P.routeOutput party x y (single c c 1) o' o' =
      ((∑ e, Complex.normSq ((S *ᵥ compVec c) (o', e)) : ℝ) : ℂ) := by
    intro c o'
    rw [hSeq, ← channelOf_vecMulVec_apply_self, ← bb84State_false]
    rfl
  have hnn : ∀ c o', 0 ≤ ∑ e, Complex.normSq ((S *ᵥ compVec c) (o', e)) := fun c o' =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have htr : ∀ c, ∑ o', ∑ e, Complex.normSq ((S *ᵥ compVec c) (o', e)) = 1 := by
    intro c
    have := trace_channelOf_isometry hS (single c c 1)
    rw [← hSeq, Matrix.trace_single_eq_same, Matrix.trace, Fin.sum_univ_two] at this
    simp only [Matrix.diag, hent] at this
    rw [Fin.sum_univ_two]
    exact_mod_cast this
  have hg : ∀ c, ∑ e, Complex.normSq ((S *ᵥ compVec c) (c, e)) ≤ 1 := fun c => by
    have := htr c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at this
    linarith [Finset.sum_nonneg fun o' (_ : o' ∈ Finset.univ.erase c) => hnn c o']
  have hguess : bb84Guess P party false x y =
      (1 / 2) * ∑ c, ∑ e, Complex.normSq ((S *ᵥ compVec c) (c, e)) := by
    unfold bb84Guess
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [bb84State_false, hent, Complex.ofReal_re]
  rw [hguess, Fin.sum_univ_two] at h
  have h0 := hg 0
  have h1 := hg 1
  have hb : ∑ e, Complex.normSq ((S *ᵥ compVec b) (b, e)) = 1 := by
    fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  have := htr b
  rw [Fin.sum_univ_two] at this
  have ho : ∑ e, Complex.normSq ((S *ᵥ compVec b) (o, e)) = 0 := by
    fin_cases b <;> fin_cases o <;> simp_all
  rw [hent, ho, Complex.ofReal_zero]

/-! ### The structure function -/

/-- The coherence `‖Cᶜ(|0⟩⟨1|)‖₂²` left in the system `K` of an operator `W : Q → K ⊗ E`. -/
noncomputable def coherence {K E : Type} [Fintype K] [Fintype E] (W : Matrix (K × E) (Fin 2) ℂ) :
    ℝ :=
  ∑ i, ∑ j, Complex.normSq (channelOf W (single 0 1 1) i j)

theorem coherence_nonneg {K E : Type} [Fintype K] [Fintype E] (W : Matrix (K × E) (Fin 2) ℂ) :
    0 ≤ coherence W :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem coherence_eq_zero_iff {K E : Type} [Fintype K] [Fintype E]
    (W : Matrix (K × E) (Fin 2) ℂ) : coherence W = 0 ↔ channelOf W (single 0 1 1) = 0 := by
  constructor
  · intro h
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Complex.normSq_nonneg (channelOf W (single 0 1 1) i j)).mp h i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Complex.normSq_nonneg (channelOf W (single 0 1 1) i j)).mp h1 j (Finset.mem_univ _)
    simpa using h2
  · intro h
    simp [coherence, h]

theorem bobMid_submatrix_prodComm (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (x : X)
    (y : Y) : (P.bobMid x y).submatrix (Equiv.prodComm _ _) id = P.aliceMid x y := by
  ext p q
  rfl

/-- **The structure function of `f`-BB84** (Asadi–Culf–May, Section 3.2):
`g(x, y) = Tr(ρ_M^0 ρ_M^1) + Tr(ρ_{M'}^0 ρ_{M'}^1)` with `ρ_M^b = ⟨b|ρ_{Q̄M}|b⟩` (unnormalized),
`M` Alice's and `M'` Bob's systems after the communication round. -/
noncomputable def bb84Structure (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (x : X)
    (y : Y) : ℝ :=
  (((((1 / 2 : ℂ) • channelOf (P.aliceMid x y) (single 0 0 1)) *
      ((1 / 2 : ℂ) • channelOf (P.aliceMid x y) (single 1 1 1))).trace +
    (((1 / 2 : ℂ) • channelOf (P.bobMid x y) (single 0 0 1)) *
      ((1 / 2 : ℂ) • channelOf (P.bobMid x y) (single 1 1 1))).trace)).re

/-- **Complementarity form**: `g = ¼ (‖coherence at Bob‖² + ‖coherence at Alice‖²)`. -/
theorem bb84Structure_eq (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (x : X) (y : Y) :
    P.bb84Structure x y = (1 / 4) * (coherence (P.bobMid x y) + coherence (P.aliceMid x y)) := by
  unfold bb84Structure
  simp only [smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  rw [trace_channelOf_single_mul, trace_channelOf_single_mul, bobMid_submatrix_prodComm]
  change ((1 / 2 * (1 / 2) : ℂ) * ((coherence (P.bobMid x y) : ℝ) : ℂ) +
    (1 / 2 * (1 / 2) : ℂ) * ((coherence (P.aliceMid x y) : ℝ) : ℂ)).re = _
  simp only [Complex.add_re, Complex.re_mul_ofReal]
  norm_num
  ring

theorem bb84Structure_nonneg (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (x : X)
    (y : Y) : 0 ≤ P.bb84Structure x y := by
  rw [bb84Structure_eq]
  exact mul_nonneg (by norm_num) (add_nonneg (coherence_nonneg _) (coherence_nonneg _))

/-- **Zero support**: on a `0`-input of a protocol perfect on the `0`-inputs, both parties
guess the computational basis perfectly, so both coherences vanish and `g = 0`. -/
theorem IsBB84Correct.bb84Structure_eq_zero {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {ε₁ : ℝ} (hP : IsBB84Correct P f 0 ε₁) {x : X} {y : Y}
    (hf : f x y = false) : P.bb84Structure x y = 0 := by
  have h := hP x y
  rw [hf] at h
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h
  have hA := h.trans (P.bb84Success_le_guess false false x y)
  have hB := h.trans (P.bb84Success_le_guess true false x y)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have cB : channelOf (P.bobMid x y) (single 0 1 1) = 0 := by
    have := complement_single_eq_zero_of_perfect (P.aliceMid x y) (P.decA_isometry x y)
      (fun q o hoq => by
        rw [← routeOutput_false]
        exact P.routeOutput_wrong_eq_zero false hA q o hoq) h01
    exact this
  have cA : channelOf (P.aliceMid x y) (single 0 1 1) = 0 := by
    have := complement_single_eq_zero_of_perfect (P.bobMid x y) (P.decB_isometry x y)
      (fun q o hoq => by
        rw [← routeOutput_true]
        exact P.routeOutput_wrong_eq_zero true hB q o hoq) h01
    rwa [bobMid_submatrix_prodComm] at this
  rw [bb84Structure_eq, (coherence_eq_zero_iff _).mpr cB, (coherence_eq_zero_iff _).mpr cA]
  norm_num

/-- **Positive support**: on a `1`-input, success probability above `1/2` (error `ε₁ < 1/2`)
forces `g > 0`: without coherence at Bob his Hadamard-basis guess is a coin flip. -/
theorem IsBB84Correct.bb84Structure_pos {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {ε₀ ε₁ : ℝ} (hP : IsBB84Correct P f ε₀ ε₁) (hε : ε₁ < 1 / 2) {x : X}
    {y : Y} (hf : f x y = true) : 0 < P.bb84Structure x y := by
  refine lt_of_le_of_ne (P.bb84Structure_nonneg x y) fun h0 => ?_
  rw [bb84Structure_eq] at h0
  have hcB : coherence (P.bobMid x y) = 0 := by
    have := coherence_nonneg (P.bobMid x y)
    have := coherence_nonneg (P.aliceMid x y)
    linarith
  have c01 := (coherence_eq_zero_iff _).mp hcB
  have c10 : channelOf (P.bobMid x y) (single 1 0 1) = 0 := by
    ext i j
    rw [single_conj_symm, c01, Matrix.zero_apply, star_zero, Matrix.zero_apply]
  have htr : ∀ Z, (P.routeOutput true x y Z).trace = Z.trace := by
    intro Z
    rw [routeOutput_true, channelOf_comp_channelOf]
    exact trace_channelOf_isometry (isIsometry_stineComp (P.decB_isometry x y)
      (P.isIsometry_bobMid x y)) Z
  have hsum := sum_hadamard_eq_one htr (by rw [routeOutput_true, LinearMap.comp_apply, c01,
    map_zero]) (by rw [routeOutput_true, LinearMap.comp_apply, c10, map_zero])
  have hguess : P.bb84Guess true true x y = 1 / 2 := by
    unfold bb84Guess
    have : ∀ b, bb84State true b = vecMulVec (hadVec b) (star (hadVec b)) := fun b => by
      simp [bb84State, qubitBasis]
    simp only [this]
    rw [← Complex.re_sum, hsum, Complex.one_re]
    norm_num
  have h := (hP x y).trans (P.bb84Success_le_guess true (f x y) x y)
  rw [hf] at h
  simp only [↓reduceIte] at h
  linarith

/-! ### The rank bound -/

/-- The regrouping `((k_B, m_A), (k_B', m_A')) ↦ ((m_A, m_A'), (k_B, k_B'))`. -/
def cohIndexEquiv (K M : Type) : (K × M) × (K × M) ≃ (M × M) × (K × K) where
  toFun p := ((p.1.2, p.2.2), (p.1.1, p.2.1))
  invFun w := ((w.2.1, w.1.1), (w.2.2, w.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bob's coherence separates: `‖B(|0⟩⟨1|)‖₂² = Σ_{u,v} |Σ_s 2 α_s^x(u) β_s^y(v)|²`. -/
theorem coherence_bobMid_eq_sum (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) {r : ℕ}
    (U : Matrix P.RA (Fin r) ℂ) (V : Matrix (Fin r) P.RB ℂ)
    (hUV : resourceMatrix P.resource = U * V) (x : X) (y : Y) :
    coherence (P.bobMid x y) = ∑ u : P.MA × P.MA, ∑ v : P.KB × P.KB, Complex.normSq
      (∑ s, (2 * routeGramA P U s x ((u.1, 0), (u.2, 1))) * routeGramB P V s y v) := by
  have hent : ∀ kB kB' mA mA', channelOf (P.bobMid x y) (single 0 1 1) (kB, mA) (kB', mA') =
      ∑ s, (2 * routeGramA P U s x ((mA, 0), (mA', 1))) * routeGramB P V s y (kB, kB') := by
    intro kB kB' mA mA'
    have h := choiMatrix_bobMid_apply P U V hUV x y kB kB' mA mA' 0 1
    rw [choiMatrix_apply, Fintype.card_fin, Nat.cast_ofNat] at h
    calc channelOf (P.bobMid x y) (single 0 1 1) (kB, mA) (kB', mA') =
        2 * ((2 : ℂ)⁻¹ * channelOf (P.bobMid x y) (single 0 1 1) (kB, mA) (kB', mA')) := by
          rw [← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
      _ = _ := by
          rw [h, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm
  set F : (P.MA × P.MA) × (P.KB × P.KB) → ℝ := fun w => Complex.normSq (∑ s,
    (2 * routeGramA P U s x ((w.1.1, 0), (w.1.2, 1))) * routeGramB P V s y w.2) with hF
  have key : ∑ p : (P.KB × P.MA) × (P.KB × P.MA),
      Complex.normSq (channelOf (P.bobMid x y) (single 0 1 1) p.1 p.2) = ∑ w, F w := by
    refine Fintype.sum_equiv (cohIndexEquiv P.KB P.MA) _ _ fun p => ?_
    obtain ⟨⟨kB, mA⟩, ⟨kB', mA'⟩⟩ := p
    rw [hent]
    rfl
  rw [coherence, ← Fintype.sum_prod_type', key]
  exact Fintype.sum_prod_type' fun u v => F (u, v)

theorem rank_coherenceMatrix_le [Fintype Y] (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) :
    (Matrix.of fun x y => coherence (P.bobMid x y)).rank ≤ schmidtRank P.resource ^ 4 := by
  obtain ⟨U, V, hUV⟩ := NLQC.Math.exists_eq_mul_rank (resourceMatrix P.resource)
  set A : Fin (resourceMatrix P.resource).rank × Fin (resourceMatrix P.resource).rank → X →
    P.MA × P.MA → ℂ := fun s x u => 2 * routeGramA P U s x ((u.1, 0), (u.2, 1))
  set B : Fin (resourceMatrix P.resource).rank × Fin (resourceMatrix P.resource).rank → Y →
    P.KB × P.KB → ℂ := fun s y v => routeGramB P V s y v
  have hrk := NLQC.Math.rank_normSq_sum_le A B
  have h : (Matrix.of fun x y => coherence (P.bobMid x y)) =
      Matrix.of fun x y => ∑ u, ∑ v, Complex.normSq (∑ s, A s x u * B s y v) := by
    ext x y
    exact coherence_bobMid_eq_sum P U V hUV x y
  rw [h]
  refine hrk.trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_fin, schmidtRank]
  ring

theorem swapRoles_bobMid_apply (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (x : X)
    (y : Y) (mB : P.MB) (kA : P.KA) (mA : P.MA) (kB : P.KB) (q : Fin 2) :
    P.swapRoles.bobMid x y ((mB, kA), (mA, kB)) q = P.aliceMid x y ((kA, mB), (kB, mA)) q :=
  rfl

/-- Alice's coherence is Bob's coherence of the role-swapped protocol. -/
theorem coherence_aliceMid_eq (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (x : X)
    (y : Y) : coherence (P.aliceMid x y) = coherence (P.swapRoles.bobMid x y) := by
  have hent : ∀ (mB mB' : P.MB) (kA kA' : P.KA),
      channelOf (P.swapRoles.bobMid x y) (single 0 1 1) (mB, kA) (mB', kA') =
        channelOf (P.aliceMid x y) (single 0 1 1) (kA, mB) (kA', mB') := by
    intro mB mB' kA kA'
    rw [channelOf_single_apply, channelOf_single_apply]
    exact Fintype.sum_equiv (Equiv.prodComm P.MA P.KB) _ _ fun _ => rfl
  unfold coherence
  refine Fintype.sum_equiv (Equiv.prodComm P.KA P.MB) _ _ fun i => ?_
  refine Fintype.sum_equiv (Equiv.prodComm P.KA P.MB) _ _ fun j => ?_
  obtain ⟨kA, mB⟩ := i
  obtain ⟨kA', mB'⟩ := j
  exact congrArg Complex.normSq (hent mB mB' kA kA').symm

/-- The structure function of `f`-BB84 as a real `X × Y` matrix. -/
noncomputable def bb84StructureMatrix (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) :
    Matrix X Y ℝ :=
  Matrix.of fun x y => P.bb84Structure x y

/-- **The `f`-BB84 rank bound** (Asadi–Culf–May, Section 3.2): `rank g ≤ 2 d_E⁴`. -/
theorem rank_bb84StructureMatrix_le [Fintype Y]
    (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) :
    P.bb84StructureMatrix.rank ≤ 2 * schmidtRank P.resource ^ 4 := by
  have h : P.bb84StructureMatrix = (1 / 4 : ℝ) • ((Matrix.of fun x y => coherence (P.bobMid x y)) +
      Matrix.of fun x y => coherence (P.swapRoles.bobMid x y)) := by
    ext x y
    simp [bb84StructureMatrix, bb84Structure_eq, coherence_aliceMid_eq]
  rw [h, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))]
  refine (NLQC.Math.rank_add_le _ _).trans ?_
  have h1 := P.rank_coherenceMatrix_le
  have h2 := P.swapRoles.rank_coherenceMatrix_le
  change _ ≤ schmidtRank P.resource ^ 4 at h2
  omega

/-! ### Sign rank, both one-sided settings -/

/-- **`f`-BB84 sign-rank bound** (perfect on the `0`-inputs): `signrank(S_f) ≤ 2 d_E⁴ + 1`. -/
theorem signRank_le_of_isBB84Correct [Fintype X] [Fintype Y]
    {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool} {ε : ℝ}
    (hP : IsBB84Correct P f 0 ε) (hε : ε < 1 / 2) :
    NLQC.Math.signRank f ≤ 2 * schmidtRank P.resource ^ 4 + 1 :=
  (NLQC.Math.signRank_le_rank_add_one f P.bb84StructureMatrix
    (fun _ _ hf => hP.bb84Structure_eq_zero hf) (fun _ _ hf => hP.bb84Structure_pos hε hf)).trans
    (Nat.add_le_add_right P.rank_bb84StructureMatrix_le 1)

/-- The Hadamard gate as a matrix: `H|i⟩ = hadVec i`. -/
noncomputable def hadMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun q i => hadVec i q

theorem hadMat_mulVec_qubitBasis (θ : Bool) (b : Fin 2) :
    hadMat *ᵥ qubitBasis θ b = qubitBasis (!θ) b := by
  have hh := sqrt_two_inv_mul_self
  ext q
  cases θ <;> fin_cases b <;> fin_cases q <;>
    simp [hadMat, qubitBasis, hadVec, compVec, mulVec, dotProduct, Fin.sum_univ_two] <;>
    linear_combination 2 * hh

theorem isIsometry_hadMat : IsIsometry hadMat := by
  have hh := sqrt_two_inv_mul_self
  have hst := star_sqrt_two_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadMat, hadVec, Matrix.mul_apply, Fin.sum_univ_two, hst] <;> linear_combination 2 * hh

/-- Alice first applies `H` to her qubit. -/
noncomputable def hadamardPre (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) :
    ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  P.pre (fun _ => hadMat) (fun _ => 1) (fun _ => isIsometry_hadMat) (fun _ => isIsometry_one)

theorem bb84Success_hadamardPre (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (θ : Bool)
    (x : X) (y : Y) : P.hadamardPre.bb84Success θ x y = P.bb84Success (!θ) x y := by
  unfold bb84Success
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun b _ => ?_)
  rw [hadamardPre, channel_pre, LinearMap.comp_apply, reindex_bb84State, reindex_bb84State,
    adConj_apply, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  have hv : (hadMat ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ (fun p : Fin 2 × Unit => qubitBasis θ b p.1) =
      fun p => qubitBasis (!θ) b p.1 := by
    ext ⟨q, u⟩
    rw [← hadMat_mulVec_qubitBasis]
    simp [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
  rw [hv]

/-- **Negating `f` by a Hadamard gate**: an `(ε₀, ε₁)`-correct protocol for `f` becomes, after
Alice applies `H`, an `(ε₁, ε₀)`-correct protocol for `¬f` with the same resource. -/
theorem IsBB84Correct.hadamardPre {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {ε₀ ε₁ : ℝ} (hP : IsBB84Correct P f ε₀ ε₁) :
    IsBB84Correct P.hadamardPre (fun x y => !f x y) ε₁ ε₀ := by
  intro x y
  rw [bb84Success_hadamardPre, Bool.not_not]
  have := hP x y
  cases hf : f x y <;> simpa [hf] using this

/-- **`f`-BB84 sign-rank bound**, perfect on the `1`-inputs. -/
theorem signRank_le_of_isBB84Correct' [Fintype X] [Fintype Y]
    {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool} {ε : ℝ}
    (hP : IsBB84Correct P f ε 0) (hε : ε < 1 / 2) :
    NLQC.Math.signRank f ≤ 2 * schmidtRank P.resource ^ 4 + 1 := by
  rw [← NLQC.Math.signRank_not]
  exact signRank_le_of_isBB84Correct (P := P.hadamardPre) hP.hadamardPre hε

/-- The logarithmic form: `signrank ≤ 2 d⁴ + 1` gives
`(log₂ max(1, signrank - 1) - 1)/4 ≤ log₂ d`. -/
theorem logb_max_signRank_le_two [Fintype Y] {f : X → Y → Bool} {d : ℕ} (hd : 1 ≤ d)
    (h : NLQC.Math.signRank f ≤ 2 * d ^ 4 + 1) :
    (Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) - 1) / 4 ≤ Real.logb 2 d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h' : (NLQC.Math.signRank f : ℝ) ≤ 2 * (d : ℝ) ^ 4 + 1 := by exact_mod_cast h
  have hmax : max 1 ((NLQC.Math.signRank f : ℝ) - 1) ≤ 2 * (d : ℝ) ^ 4 :=
    max_le (by nlinarith [one_le_pow₀ (n := 4) hd']) (by linarith)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
    Real.logb_pow] at hlog
  push_cast at hlog
  linarith

end ControlledNLQC

end Protocol

end NLQC.Core
