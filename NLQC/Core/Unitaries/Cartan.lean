module

public import NLQC.Core.Protocols.SymmetricUnitary

@[expose] public section

/-!
# The two-qubit Cartan (KAK) decomposition

Standard two-qubit Cartan (KAK) decomposition (Kraus–Cirac 2001; Zhang et al. 2003),
proved directly from the magic-basis representation.

Every two-qubit unitary is, up to a global phase,
`(A₁ ⊗ B₁) exp(i(a XX + b YY + c ZZ)) (A₂ ⊗ B₂)` (`cartan_decomposition`).
Proof: in the magic basis `U' = M† U M`, the symmetric unitary `U'ᵀ U'` is
`O D Oᵀ` with `O ∈ SO(4)`; then `U' = K E Oᵀ` with `E² = D` and `K` real
orthogonal, real orthogonal matrices of determinant one are local in the magic
basis (`magicLocal_of_orth`), and diagonal unitaries in the magic basis are
global phases times Cartan cores (`magic_conj_cartanCore`).
-/

namespace NLQC.Core

open Matrix Complex
open scoped Kronecker

/-- Sign patterns of `XX`, `YY`, `ZZ` on the magic basis. -/
def magicSgnX : Fin 4 → ℝ := ![1, -1, 1, -1]
/-- . -/
def magicSgnY : Fin 4 → ℝ := ![-1, 1, 1, -1]
/-- . -/
def magicSgnZ : Fin 4 → ℝ := ![1, 1, -1, -1]

theorem magic_conj_pauliXX : magicᴴ * pauliXX * magic = diagonal (fun k => (magicSgnX k : ℂ)) := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [magic, pauliXX, pauliX, magicSgnX, Matrix.mul_apply, Fintype.sum_prod_type,
      conj_invSqrtTwo] <;>
    ring_nf <;> simp only [I_sq, invSqrtTwo_pow_two] <;> norm_num

theorem magic_conj_pauliYY : magicᴴ * pauliYY * magic = diagonal (fun k => (magicSgnY k : ℂ)) := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [magic, pauliYY, pauliY, magicSgnY, Matrix.mul_apply, Fintype.sum_prod_type,
      conj_invSqrtTwo] <;>
    ring_nf <;> simp only [I_sq, invSqrtTwo_pow_two] <;> norm_num

theorem magic_conj_pauliZZ : magicᴴ * pauliZZ * magic = diagonal (fun k => (magicSgnZ k : ℂ)) := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [magic, pauliZZ, pauliZ, magicSgnZ, Matrix.mul_apply, Fintype.sum_prod_type,
      conj_invSqrtTwo] <;>
    ring_nf <;> simp only [I_sq, invSqrtTwo_pow_two] <;> norm_num

theorem magic_conj_mul (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    magicᴴ * (A * B) * magic = (magicᴴ * A * magic) * (magicᴴ * B * magic) := by
  calc magicᴴ * (A * B) * magic = magicᴴ * A * (magic * magicᴴ) * B * magic := by
        rw [magic_mul_conjTranspose_self]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem magic_conj_involutionRotation {P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    {σ : Fin 4 → ℝ} (hP : magicᴴ * P * magic = diagonal (fun k => (σ k : ℂ))) (t : ℝ) :
    magicᴴ * involutionRotation P t * magic =
      diagonal (fun k => (Real.cos t : ℂ) + I * Real.sin t * σ k) := by
  rw [involutionRotation_eq_cos_sin, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, magic_conjTranspose_mul_self, Matrix.mul_smul,
    Matrix.smul_mul, hP]
  ext k l
  by_cases h : k = l
  · subst h; simp
  · simp [h]

theorem cos_add_sin_sign (t σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (Real.cos t : ℂ) + I * Real.sin t * σ = exp (((t * σ : ℝ) : ℂ) * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rcases hσ with rfl | rfl
  · simp; ring
  · simp [Real.cos_neg, Real.sin_neg]; ring

/-- In the magic basis the Cartan core is the diagonal phase
`exp(i(a σX + b σY + c σZ))`. -/
theorem magic_conj_cartanCore (a b c : ℝ) :
    magicᴴ * cartanCore a b c * magic = diagonal (fun k =>
      exp (((a * magicSgnX k + b * magicSgnY k + c * magicSgnZ k : ℝ) : ℂ) * I)) := by
  rw [cartanCore, magic_conj_mul, magic_conj_mul,
    magic_conj_involutionRotation magic_conj_pauliXX,
    magic_conj_involutionRotation magic_conj_pauliYY,
    magic_conj_involutionRotation magic_conj_pauliZZ, diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  congr 1
  ext k
  have hX : magicSgnX k = 1 ∨ magicSgnX k = -1 := by fin_cases k <;> simp [magicSgnX]
  have hY : magicSgnY k = 1 ∨ magicSgnY k = -1 := by fin_cases k <;> simp [magicSgnY]
  have hZ : magicSgnZ k = 1 ∨ magicSgnZ k = -1 := by fin_cases k <;> simp [magicSgnZ]
  rw [cos_add_sin_sign a _ hX, cos_add_sin_sign b _ hY, cos_add_sin_sign c _ hZ,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Diagonal phases in the magic basis are Cartan cores** up to a global phase. -/
theorem magic_diagonal_eq_cartanCore (θ : Fin 4 → ℝ) :
    ∃ φ a b c : ℝ, magic * diagonal (fun k => exp (((θ k : ℝ) : ℂ) * I)) * magicᴴ =
      exp (((φ : ℝ) : ℂ) * I) • cartanCore a b c := by
  refine ⟨(θ 0 + θ 1 + θ 2 + θ 3) / 4, (θ 0 - θ 1 + θ 2 - θ 3) / 4,
    (-θ 0 + θ 1 + θ 2 - θ 3) / 4, (θ 0 + θ 1 - θ 2 - θ 3) / 4, ?_⟩
  set a := (θ 0 - θ 1 + θ 2 - θ 3) / 4
  set b := (-θ 0 + θ 1 + θ 2 - θ 3) / 4
  set c := (θ 0 + θ 1 - θ 2 - θ 3) / 4
  have hcore : cartanCore a b c = magic * (magicᴴ * cartanCore a b c * magic) * magicᴴ := by
    simp only [← Matrix.mul_assoc, magic_mul_conjTranspose_self, Matrix.one_mul]
    rw [Matrix.mul_assoc, magic_mul_conjTranspose_self, Matrix.mul_one]
  have hf : (fun k => exp (((θ k : ℝ) : ℂ) * I)) =
      exp ((((θ 0 + θ 1 + θ 2 + θ 3) / 4 : ℝ) : ℂ) * I) • (fun k =>
        exp (((a * magicSgnX k + b * magicSgnY k + c * magicSgnZ k : ℝ) : ℂ) * I)) := by
    funext k
    rw [Pi.smul_apply, smul_eq_mul, ← Complex.exp_add]
    congr 1
    fin_cases k <;> simp [magicSgnX, magicSgnY, magicSgnZ, a, b, c] <;> ring
  rw [hcore, magic_conj_cartanCore, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul, ← hf]

theorem transpose_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (h : U ∈ unitaryGroup n ℂ) : Uᵀ ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  have e : (Uᵀ)ᴴ = (Uᴴ)ᵀ := by ext i j; simp [conjTranspose_apply]
  rw [e, ← transpose_mul, ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp h, transpose_one]

/-- A unitary with `Kᵀ K = 1` is real. -/
theorem exists_real_of_transpose_mul_self {K : Matrix (Fin 4) (Fin 4) ℂ}
    (hK : K ∈ unitaryGroup (Fin 4) ℂ) (hKK : Kᵀ * K = 1) :
    ∃ Kr : Matrix (Fin 4) (Fin 4) ℝ, Krᵀ * Kr = 1 ∧ K = Kr.map (↑) := by
  have hKt : Kᵀ = Kᴴ := by
    calc Kᵀ = Kᵀ * (K * star K) := by rw [mem_unitaryGroup_iff.mp hK, Matrix.mul_one]
      _ = Kᴴ := by rw [← Matrix.mul_assoc, hKK, Matrix.one_mul, star_eq_conjTranspose]
  have him : ∀ i j, (K i j).im = 0 := fun i j => by
    have h := congrFun (congrFun hKt j) i
    simp only [transpose_apply, conjTranspose_apply] at h
    have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hKr : K = (K.map Complex.re).map (↑) := by
    ext i j; apply Complex.ext <;> simp [him]
  refine ⟨K.map Complex.re, ?_, hKr⟩
  apply Matrix.map_injective (f := ((↑) : ℝ → ℂ)) Complex.ofReal_injective
  change ((K.map Complex.re)ᵀ * K.map Complex.re).map ((↑) : ℝ → ℂ) =
    (1 : Matrix (Fin 4) (Fin 4) ℝ).map (↑)
  have e : ((K.map Complex.re)ᵀ * K.map Complex.re).map ((↑) : ℝ → ℂ) =
      ((K.map Complex.re).map (↑))ᵀ * (K.map Complex.re).map (↑) := by
    ext i j; simp [Matrix.mul_apply]
  rw [e, ← hKr, hKK]
  ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp

theorem det_orth_cases {R : Matrix (Fin 4) (Fin 4) ℝ} (h : Rᵀ * R = 1) :
    R.det = 1 ∨ R.det = -1 := by
  have := congrArg det h
  rw [det_mul, det_transpose, det_one] at this
  have h2 : (R.det - 1) * (R.det + 1) = 0 := by linear_combination this
  rcases mul_eq_zero.mp h2 with h' | h'
  · left; linarith
  · right; linarith

/-- `diag(-1, 1, 1, 1)`. -/
def flip4 : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![-1, 1, 1, 1]

theorem flip4_mul_self : flip4 * flip4 = 1 := by
  rw [flip4, diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem flip4_transpose : flip4ᵀ = flip4 := diagonal_transpose _

theorem flip4_det : flip4.det = -1 := by simp [flip4, det_diagonal, Fin.prod_univ_four]

theorem orth_mul_flip4 {R : Matrix (Fin 4) (Fin 4) ℝ} (h : Rᵀ * R = 1) :
    (R * flip4)ᵀ * (R * flip4) = 1 := by
  rw [transpose_mul, flip4_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, h, Matrix.one_mul,
    flip4_mul_self]

theorem ofReal_map_mul (R S : Matrix (Fin 4) (Fin 4) ℝ) :
    (R * S).map ((↑) : ℝ → ℂ) = R.map (↑) * S.map (↑) := by
  ext i j; simp [Matrix.mul_apply]

theorem ofReal_map_one : (1 : Matrix (Fin 4) (Fin 4) ℝ).map ((↑) : ℝ → ℂ) = 1 := by
  ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp

theorem ofReal_map_transpose (R : Matrix (Fin 4) (Fin 4) ℝ) :
    Rᵀ.map ((↑) : ℝ → ℂ) = (R.map (↑))ᵀ := rfl

theorem flip4_conj_diagonal (d : Fin 4 → ℂ) :
    flip4.map ((↑) : ℝ → ℂ) * diagonal d * flip4.map (↑) = diagonal d := by
  have hf : flip4.map ((↑) : ℝ → ℂ) = diagonal (fun k => ((![-1, 1, 1, 1] : Fin 4 → ℝ) k : ℂ)) := by
    ext i j; simp only [flip4, Matrix.map_apply, diagonal_apply]; split_ifs <;> simp
  rw [hf, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; ext k; fin_cases k <;> simp

theorem exp_mul_I_star_mul (r : ℝ) : star (exp ((r : ℂ) * I)) * exp ((r : ℂ) * I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal]

theorem exists_sqrt_phase {d : Fin 4 → ℂ} (hd : ∀ k, star (d k) * d k = 1) :
    ∃ θ : Fin 4 → ℝ, ∀ k, exp ((θ k : ℂ) * I) ^ 2 = d k := by
  refine ⟨fun k => Complex.arg (d k) / 2, fun k => ?_⟩
  have hn : ‖d k‖ = 1 := by
    have h := hd k
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    have h' : ‖d k‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg (d k)]
  rw [← Complex.exp_nat_mul]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (d k), hn]
  push_cast
  ring_nf

/-- **Two-qubit Cartan decomposition** (`eq:cartan`). Every two-qubit unitary is
`e^{iφ} (A₁ ⊗ B₁) exp(i(a XX + b YY + c ZZ)) (A₂ ⊗ B₂)` with single-qubit
unitaries `A₁, B₁, A₂, B₂` and real `φ, a, b, c`. -/
theorem cartan_decomposition {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ) :
    ∃ (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) (φ a b c : ℝ),
      A₁ ∈ unitaryGroup (Fin 2) ℂ ∧ B₁ ∈ unitaryGroup (Fin 2) ℂ ∧
      A₂ ∈ unitaryGroup (Fin 2) ℂ ∧ B₂ ∈ unitaryGroup (Fin 2) ℂ ∧
      U = exp ((φ : ℂ) * I) • ((A₁ ⊗ₖ B₁) * cartanCore a b c * (A₂ ⊗ₖ B₂)) := by
  set U' := magicᴴ * U * magic with hU'def
  have hU'u : U' ∈ unitaryGroup (Fin 4) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    simp only [U', conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc magic magicᴴ, magic_mul_conjTranspose_self, Matrix.one_mul,
      ← Matrix.mul_assoc Uᴴ U, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU,
      Matrix.one_mul, magic_conjTranspose_mul_self]
  have hUrec : U = magic * U' * magicᴴ := by
    simp only [U', ← Matrix.mul_assoc, magic_mul_conjTranspose_self, Matrix.one_mul]
    rw [Matrix.mul_assoc, magic_mul_conjTranspose_self, Matrix.mul_one]
  set W := U'ᵀ * U' with hWdef
  have hWs : Wᵀ = W := by rw [hWdef, transpose_mul, transpose_transpose]
  have hWu : W ∈ unitaryGroup (Fin 4) ℂ := mul_mem (transpose_mem_unitaryGroup hU'u) hU'u
  obtain ⟨O0, d, hO1, hO2, hd, hWd⟩ := exists_orthogonal_diag_of_symm_unitary hWs hWu
  obtain ⟨O, hOo, hOo', hOdet, hWO⟩ : ∃ O : Matrix (Fin 4) (Fin 4) ℝ, Oᵀ * O = 1 ∧
      O * Oᵀ = 1 ∧ O.det = 1 ∧ W = O.map (↑) * diagonal d * Oᵀ.map (↑) := by
    rcases det_orth_cases hO1 with h | h
    · exact ⟨O0, hO1, hO2, h, hWd⟩
    · refine ⟨O0 * flip4, orth_mul_flip4 hO1, ?_, ?_, ?_⟩
      · rw [transpose_mul, flip4_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc flip4,
          flip4_mul_self, Matrix.one_mul, hO2]
      · rw [det_mul, h, flip4_det]; norm_num
      · calc W = O0.map (↑) * (flip4.map (↑) * diagonal d * flip4.map (↑)) * O0ᵀ.map (↑) := by
              rw [flip4_conj_diagonal, hWd]
          _ = _ := by
              rw [transpose_mul, ofReal_map_mul, ofReal_map_mul, flip4_transpose]
              simp only [Matrix.mul_assoc]
  obtain ⟨θ, hθ⟩ := exists_sqrt_phase hd
  set e : Fin 4 → ℂ := fun k => exp ((θ k : ℂ) * I) with hedef
  have he : ∀ k, star (e k) * e k = 1 := fun k => exp_mul_I_star_mul (θ k)
  have hed : ∀ k, star (e k) * d k * star (e k) = 1 := fun k => by
    rw [← hθ k, sq]
    calc star (e k) * (e k * e k) * star (e k) = (star (e k) * e k) * (star (e k) * e k) := by
          ring
      _ = 1 := by rw [he k, one_mul]
  have hOc : Oᵀ.map ((↑) : ℝ → ℂ) * O.map (↑) = 1 := by
    rw [← ofReal_map_mul, hOo, ofReal_map_one]
  have hOc' : O.map ((↑) : ℝ → ℂ) * Oᵀ.map (↑) = 1 := by
    rw [← ofReal_map_mul, hOo', ofReal_map_one]
  set Es : Matrix (Fin 4) (Fin 4) ℂ := diagonal (fun k => star (e k))
  set K := U' * O.map (↑) * Es with hKdef
  have hKK : Kᵀ * K = 1 := by
    have hEs : Esᵀ = Es := diagonal_transpose _
    calc Kᵀ * K = Es * (Oᵀ.map (↑) * W * O.map (↑)) * Es := by
          rw [hKdef, transpose_mul, transpose_mul, hEs, ← ofReal_map_transpose, hWdef]
          simp only [Matrix.mul_assoc]
      _ = Es * diagonal d * Es := by
          rw [hWO]
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc Es (Oᵀ.map _) (O.map _), hOc, Matrix.mul_one,
            Matrix.mul_assoc (Es * diagonal d) (Oᵀ.map _) (O.map _), hOc, Matrix.mul_one]
      _ = 1 := by
          rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
          ext i j; simp only [diagonal_apply, Matrix.one_apply]
          split_ifs with h
          · exact hed i
          · rfl
  have hOu : O.map ((↑) : ℝ → ℂ) ∈ unitaryGroup (Fin 4) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose,
      show (O.map ((↑) : ℝ → ℂ))ᴴ = Oᵀ.map (↑) by ext i j; simp [conjTranspose_apply]]
    exact hOc
  have hEsu : Es ∈ unitaryGroup (Fin 4) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal]
    ext i j; simp only [diagonal_apply, Matrix.one_apply, Pi.star_apply, star_star]
    split_ifs with h
    · rw [mul_comm]; exact he i
    · rfl
  have hKu : K ∈ unitaryGroup (Fin 4) ℂ := mul_mem (mul_mem hU'u hOu) hEsu
  obtain ⟨Kr0, hKr0, hKeq⟩ := exists_real_of_transpose_mul_self hKu hKK
  have hU'K : U' = Kr0.map (↑) * diagonal e * Oᵀ.map (↑) := by
    rw [← hKeq, hKdef, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Es,
      diagonal_mul_diagonal]
    rw [show (fun k => star (e k) * e k) = fun _ => (1 : ℂ) from funext he, diagonal_one,
      Matrix.one_mul, Matrix.mul_assoc, hOc', Matrix.mul_one]
  obtain ⟨Kr, θ', hKr, hKrdet, hU'dec⟩ : ∃ (Kr : Matrix (Fin 4) (Fin 4) ℝ) (θ' : Fin 4 → ℝ),
      Krᵀ * Kr = 1 ∧ Kr.det = 1 ∧
      U' = Kr.map (↑) * diagonal (fun k => exp ((θ' k : ℂ) * I)) * Oᵀ.map (↑) := by
    rcases det_orth_cases hKr0 with h | h
    · exact ⟨Kr0, θ, hKr0, h, hU'K⟩
    · refine ⟨Kr0 * flip4, fun k => if k = 0 then θ k + Real.pi else θ k, orth_mul_flip4 hKr0,
        by rw [det_mul, h, flip4_det]; norm_num, ?_⟩
      have hflip : diagonal (fun k => exp (((if k = 0 then θ k + Real.pi else θ k : ℝ) : ℂ) * I)) =
          flip4.map (↑) * diagonal e := by
        rw [show flip4.map ((↑) : ℝ → ℂ) =
            diagonal (fun k => ((![-1, 1, 1, 1] : Fin 4 → ℝ) k : ℂ)) by
          ext i j; simp only [flip4, Matrix.map_apply, diagonal_apply]; split_ifs <;> simp,
          diagonal_mul_diagonal]
        congr 1; ext k
        fin_cases k
        · simp [hedef, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
        all_goals simp [hedef]
      rw [hflip, hU'K, ofReal_map_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (flip4.map _) (flip4.map _), ← ofReal_map_mul, flip4_mul_self,
        ofReal_map_one, Matrix.one_mul]
  obtain ⟨A₁, B₁, hA₁, hB₁, h₁⟩ := magicLocal_of_orth hKr hKrdet
  obtain ⟨A₂, B₂, hA₂, hB₂, h₂⟩ := magicLocal_of_orth (R := Oᵀ)
    (by rw [transpose_transpose]; exact hOo') (by rw [det_transpose]; exact hOdet)
  obtain ⟨φ, a, b, c, hmid⟩ := magic_diagonal_eq_cartanCore θ'
  refine ⟨A₁, B₁, A₂, B₂, φ, a, b, c, hA₁, hB₁, hA₂, hB₂, ?_⟩
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hmid, ← h₁, ← h₂, hUrec, hU'dec]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc magicᴴ magic, magic_conjTranspose_mul_self, Matrix.one_mul,
    ← Matrix.mul_assoc magicᴴ magic, magic_conjTranspose_mul_self, Matrix.one_mul]

end NLQC.Core
