module

public import NLQC.Core.Protocols.KroneckerSum
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Finset.NoncommProd

@[expose] public section

/-!
# Product-basis diagonal gates as commuting reflection rotations
-/

namespace NLQC.Core

open Matrix Complex
open scoped Kronecker

variable {ι κ α β γ : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- An orthogonal projective resolution of the identity on `α`, indexed by the
sectors `ι`. Projector ranks are arbitrary; zero projectors are allowed. -/
structure ProjectiveResolution (ι α : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] where
  /-- The projector onto sector `i`. -/
  proj : ι → Matrix α α ℂ
  isHermitian_proj : ∀ i, (proj i).IsHermitian
  proj_mul_proj : ∀ i j, proj i * proj j = if i = j then proj i else 0
  sum_proj : ∑ i, proj i = 1

namespace ProjectiveResolution

variable (P : ProjectiveResolution ι α)

/-- The operator `∑ i, a i • Pᵢ`, block diagonal with respect to `P`. -/
def spectral (a : ι → ℂ) : Matrix α α ℂ :=
  ∑ i, a i • P.proj i

theorem spectral_mul (a b : ι → ℂ) :
    P.spectral a * P.spectral b = P.spectral (a * b) := by
  simp only [spectral, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, P.proj_mul_proj,
    smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.mul_apply]

theorem spectral_one : P.spectral 1 = 1 := by
  simp [spectral, P.sum_proj]

theorem spectral_add (a b : ι → ℂ) :
    P.spectral a + P.spectral b = P.spectral (a + b) := by
  simp [spectral, add_smul, Finset.sum_add_distrib]

theorem smul_spectral (c : ℂ) (a : ι → ℂ) :
    c • P.spectral a = P.spectral (c • a) := by
  simp [spectral, Finset.smul_sum, smul_smul]

theorem spectral_sub (a b : ι → ℂ) :
    P.spectral a - P.spectral b = P.spectral (a - b) := by
  simp [spectral, sub_smul, Finset.sum_sub_distrib]

theorem spectral_const (c : ℂ) : P.spectral (fun _ => c) = c • 1 := by
  rw [← P.spectral_one, smul_spectral]
  congr 1
  funext i
  simp

theorem conjTranspose_spectral (a : ι → ℂ) :
    (P.spectral a)ᴴ = P.spectral (star a) := by
  simp [spectral, conjTranspose_sum, (P.isHermitian_proj _).eq]

theorem proj_eq_spectral (i : ι) :
    P.proj i = P.spectral (fun i' => if i' = i then 1 else 0) := by
  simp [spectral, ite_smul, Finset.sum_ite_eq']

theorem commute_spectral (a b : ι → ℂ) :
    Commute (P.spectral a) (P.spectral b) := by
  rw [Commute, SemiconjBy, spectral_mul, spectral_mul, mul_comm]

theorem spectral_mem_unitaryGroup {a : ι → ℂ} (ha : ∀ i, ‖a i‖ = 1) :
    P.spectral a ∈ unitaryGroup α ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_spectral, spectral_mul,
    ← P.spectral_one]
  congr 1
  funext i
  simp [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ha i]

/-- `spectral` as a monoid homomorphism from pointwise multiplication. -/
def spectralHom : (ι → ℂ) →* Matrix α α ℂ where
  toFun := P.spectral
  map_one' := P.spectral_one
  map_mul' a b := (P.spectral_mul a b).symm

theorem noncommProd_spectral (s : Finset γ) (g : γ → ι → ℂ) (comm) :
    s.noncommProd (fun x => P.spectral (g x)) comm = P.spectral (∏ x ∈ s, g x) := by
  have h := Finset.map_noncommProd s g (fun _ _ _ _ _ => Commute.all _ _) P.spectralHom
  rw [Finset.noncommProd_eq_prod] at h
  exact h.symm

/-- The reflection `Aᵢ = I - 2Pᵢ`. -/
def reflection (i : ι) : Matrix α α ℂ :=
  1 - (2 : ℂ) • P.proj i

theorem reflection_eq_spectral (i : ι) :
    P.reflection i = P.spectral (fun i' => if i' = i then -1 else 1) := by
  rw [reflection, P.proj_eq_spectral, ← P.spectral_one, smul_spectral, spectral_sub]
  congr 1
  funext i'
  by_cases h : i' = i
  · simp [h]
    norm_num
  · simp [h]

theorem reflection_mul_self (i : ι) : P.reflection i * P.reflection i = 1 := by
  rw [reflection_eq_spectral, spectral_mul, ← P.spectral_one]
  congr 1
  funext i'
  by_cases h : i' = i <;> simp [h]

theorem isHermitian_reflection (i : ι) : (P.reflection i).IsHermitian := by
  rw [IsHermitian, reflection_eq_spectral, conjTranspose_spectral]
  congr 1
  funext i'
  by_cases h : i' = i <;> simp [h]

/-- The product resolution `(Pᵢ ⊗ Qⱼ)` on `α × β`. -/
def prod (Q : ProjectiveResolution κ β) : ProjectiveResolution (ι × κ) (α × β) where
  proj x := P.proj x.1 ⊗ₖ Q.proj x.2
  isHermitian_proj x := by
    rw [IsHermitian, conjTranspose_kronecker, (P.isHermitian_proj _).eq,
      (Q.isHermitian_proj _).eq]
  proj_mul_proj x y := by
    rw [← mul_kronecker_mul, P.proj_mul_proj, Q.proj_mul_proj]
    obtain ⟨i, j⟩ := x
    obtain ⟨i', j'⟩ := y
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  sum_proj := by
    rw [Fintype.sum_prod_type]
    simp only [← kronecker_sum, ← sum_kronecker, P.sum_proj, Q.sum_proj, one_kronecker_one]

variable (Q : ProjectiveResolution κ β)

@[simp]
theorem prod_proj (x : ι × κ) : (P.prod Q).proj x = P.proj x.1 ⊗ₖ Q.proj x.2 :=
  rfl

theorem kronecker_spectral (a : ι → ℂ) (b : κ → ℂ) :
    P.spectral a ⊗ₖ Q.spectral b = (P.prod Q).spectral (fun x => a x.1 * b x.2) := by
  simp only [spectral, sum_kronecker, kronecker_sum, smul_kronecker, kronecker_smul,
    Fintype.sum_prod_type, prod_proj]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  congr 1
  funext i
  congr 1
  funext j
  rw [mul_comm]

end ProjectiveResolution

section Phases

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `exp(i φ E) = I + (exp(i φ) - 1) E` for a projector `E`. -/
noncomputable def projectorPhase (E : Matrix n n ℂ) (φ : ℝ) : Matrix n n ℂ :=
  1 + (exp (φ * I) - 1) • E

/-- `exp(i φ R) = cos φ I + i sin φ R` for an involution `R`, written with
exponentials of the scalar `φ`. See `involutionRotation_eq_cos_sin`. -/
noncomputable def involutionRotation (R : Matrix n n ℂ) (φ : ℝ) : Matrix n n ℂ :=
  ((exp (φ * I) + exp (-φ * I)) / 2) • 1 + ((exp (φ * I) - exp (-φ * I)) / 2) • R

omit [Fintype n] in
theorem involutionRotation_eq_cos_sin (R : Matrix n n ℂ) (φ : ℝ) :
    involutionRotation R φ = (Real.cos φ : ℂ) • 1 + (I * Real.sin φ) • R := by
  have hc : ((exp (φ * I) + exp (-φ * I)) / 2) = (Real.cos φ : ℂ) := by
    rw [Complex.ofReal_cos]
    rfl
  have hs : ((exp (φ * I) - exp (-φ * I)) / 2) = I * (Real.sin φ : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    linear_combination (exp (φ * I) - exp (-φ * I)) / 2 * Complex.I_mul_I
  rw [involutionRotation, hc, hs]

end Phases

namespace ProjectiveResolution

variable (P : ProjectiveResolution ι α)

theorem projectorPhase_proj (i : ι) (φ : ℝ) :
    projectorPhase (P.proj i) φ =
      P.spectral (fun i' => if i' = i then exp (φ * I) else 1) := by
  rw [projectorPhase, P.proj_eq_spectral, ← P.spectral_one, smul_spectral, spectral_add]
  congr 1
  funext i'
  by_cases h : i' = i <;> simp [h]

theorem involutionRotation_spectral (s : ι → ℂ) (φ : ℝ) :
    involutionRotation (P.spectral s) φ =
      P.spectral (fun i => (exp (φ * I) + exp (-φ * I)) / 2 +
        (exp (φ * I) - exp (-φ * I)) / 2 * s i) := by
  rw [involutionRotation, ← P.spectral_one, smul_spectral, smul_spectral, spectral_add]
  congr 1
  funext i
  simp

end ProjectiveResolution

open ProjectiveResolution

variable (P : ProjectiveResolution ι α) (Q : ProjectiveResolution κ β)

/-- The block-phase gate `D = ∑ i j, exp(i θᵢⱼ) Pᵢ ⊗ Qⱼ`. -/
noncomputable def blockPhase (θ : ι → κ → ℝ) : Matrix (α × β) (α × β) ℂ :=
  ∑ i, ∑ j, exp (θ i j * I) • (P.proj i ⊗ₖ Q.proj j)

theorem blockPhase_eq_spectral (θ : ι → κ → ℝ) :
    blockPhase P Q θ = (P.prod Q).spectral (fun x => exp (θ x.1 x.2 * I)) := by
  rw [blockPhase, spectral, Fintype.sum_prod_type]
  rfl

theorem blockPhase_mem_unitaryGroup (θ : ι → κ → ℝ) :
    blockPhase P Q θ ∈ unitaryGroup (α × β) ℂ := by
  rw [blockPhase_eq_spectral]
  exact (P.prod Q).spectral_mem_unitaryGroup fun x => norm_exp_ofReal_mul_I _

/-- The residual phase `δᵢⱼ = θᵢⱼ - θᵢⱼ₀ - θᵢ₀ⱼ + θᵢ₀ⱼ₀` left after removing
local row and column phases. -/
def residualPhase (θ : ι → κ → ℝ) (i₀ : ι) (j₀ : κ) (i : ι) (j : κ) : ℝ :=
  θ i j - θ i j₀ - θ i₀ j + θ i₀ j₀

/-- The sector pairs `(i, j)` with `i ≠ i₀` and `j ≠ j₀`. -/
def offReferencePairs (i₀ : ι) (j₀ : κ) : Finset (ι × κ) :=
  (Finset.univ.erase i₀) ×ˢ (Finset.univ.erase j₀)

theorem card_offReferencePairs (i₀ : ι) (j₀ : κ) :
    (offReferencePairs i₀ j₀).card = (Fintype.card ι - 1) * (Fintype.card κ - 1) := by
  simp [offReferencePairs, Finset.card_product, Finset.card_erase_of_mem]

theorem projectorPhase_kronecker_eq_spectral (x : ι × κ) (φ : ℝ) :
    projectorPhase (P.proj x.1 ⊗ₖ Q.proj x.2) φ =
      (P.prod Q).spectral (fun y => if y = x then exp (φ * I) else 1) := by
  rw [← prod_proj, projectorPhase_proj]

theorem commute_projectorPhase_kronecker (x y : ι × κ) (φ ψ : ℝ) :
    Commute (projectorPhase (P.proj x.1 ⊗ₖ Q.proj x.2) φ)
      (projectorPhase (P.proj y.1 ⊗ₖ Q.proj y.2) ψ) := by
  rw [projectorPhase_kronecker_eq_spectral, projectorPhase_kronecker_eq_spectral]
  exact commute_spectral _ _ _

/-- Removal of local row and column phases: `D` equals a global phase, times a
product of local block-phase gates, times the commuting factors
`exp(i δᵢⱼ Pᵢ ⊗ Qⱼ)` over the off-reference pairs. -/
theorem blockPhase_eq_mul_noncommProd (θ : ι → κ → ℝ) (i₀ : ι) (j₀ : κ) :
    blockPhase P Q θ =
      exp (θ i₀ j₀ * I) •
        ((P.spectral (fun i => exp ((θ i j₀ - θ i₀ j₀) * I)) ⊗ₖ
            Q.spectral (fun j => exp ((θ i₀ j - θ i₀ j₀) * I))) *
          (offReferencePairs i₀ j₀).noncommProd
            (fun x => projectorPhase (P.proj x.1 ⊗ₖ Q.proj x.2)
              (residualPhase θ i₀ j₀ x.1 x.2))
            (fun x _ y _ _ => commute_projectorPhase_kronecker P Q x y _ _)) := by
  simp_rw [projectorPhase_kronecker_eq_spectral]
  rw [noncommProd_spectral, kronecker_spectral, spectral_mul, smul_spectral,
    blockPhase_eq_spectral]
  congr 1
  funext ⟨i, j⟩
  simp only [Pi.smul_apply, Pi.mul_apply, Finset.prod_apply, Finset.prod_ite_eq,
    smul_eq_mul]
  split_ifs with h
  · simp only [← Complex.exp_add]
    congr 1
    simp only [residualPhase]
    push_cast
    ring
  · simp only [offReferencePairs, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
      and_true, not_and_or, not_not] at h
    simp only [mul_one, ← Complex.exp_add]
    congr 1
    rcases h with rfl | rfl <;> ring

/-- The two-sector identity, with `Aᵢ = I - 2Pᵢ` and `Bⱼ = I - 2Qⱼ`:
`exp(i δ Pᵢ ⊗ Qⱼ) = exp(i δ/4) (exp(-i δ Aᵢ/4) ⊗ exp(-i δ Bⱼ/4)) exp(i δ Aᵢ ⊗ Bⱼ/4)`. -/
theorem projectorPhase_kronecker (i : ι) (j : κ) (δ : ℝ) :
    projectorPhase (P.proj i ⊗ₖ Q.proj j) δ =
      exp ((δ / 4 : ℝ) * I) •
        ((involutionRotation (P.reflection i) (-(δ / 4)) ⊗ₖ
            involutionRotation (Q.reflection j) (-(δ / 4))) *
          involutionRotation (P.reflection i ⊗ₖ Q.reflection j) (δ / 4)) := by
  rw [projectorPhase_kronecker_eq_spectral P Q (i, j), reflection_eq_spectral,
    reflection_eq_spectral, kronecker_spectral, involutionRotation_spectral,
    involutionRotation_spectral, involutionRotation_spectral, kronecker_spectral, spectral_mul,
    smul_spectral]
  congr 1
  funext ⟨i', j'⟩
  set u := exp ((δ / 4 : ℝ) * I) with hu
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hneg : exp ((-(δ / 4) : ℝ) * I) = u⁻¹ := by
    rw [hu, ← Complex.exp_neg]
    push_cast
    ring_nf
  have hneg' : exp (-((-(δ / 4) : ℝ) : ℂ) * I) = u := by
    rw [hu]
    push_cast
    ring_nf
  have hneg'' : exp (-((δ / 4 : ℝ) : ℂ) * I) = u⁻¹ := by
    rw [hu, ← Complex.exp_neg]
    ring_nf
  have hδ : exp ((δ : ℂ) * I) = u ^ 4 := by
    rw [hu, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Prod.mk.injEq, hneg, hneg', hneg'',
    hδ]
  by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp only [hi, hj, and_true, and_false,
    ite_true, ite_false] <;> field_simp <;> ring

/-- Diagonal block-phase gates as reflection rotations: `D` is a global phase,
times local gates, times one rotation `exp(i δᵢⱼ Aᵢ ⊗ Bⱼ / 4)` and local
rotations for each of the `(p - 1)(r - 1)` off-reference pairs. -/
theorem blockPhase_eq_reflectionRotations (θ : ι → κ → ℝ) (i₀ : ι) (j₀ : κ) :
    blockPhase P Q θ =
      exp (θ i₀ j₀ * I) •
        ((P.spectral (fun i => exp ((θ i j₀ - θ i₀ j₀) * I)) ⊗ₖ
            Q.spectral (fun j => exp ((θ i₀ j - θ i₀ j₀) * I))) *
          (offReferencePairs i₀ j₀).noncommProd
            (fun x => exp ((residualPhase θ i₀ j₀ x.1 x.2 / 4 : ℝ) * I) •
              ((involutionRotation (P.reflection x.1) (-(residualPhase θ i₀ j₀ x.1 x.2 / 4)) ⊗ₖ
                  involutionRotation (Q.reflection x.2)
                    (-(residualPhase θ i₀ j₀ x.1 x.2 / 4))) *
                involutionRotation (P.reflection x.1 ⊗ₖ Q.reflection x.2)
                  (residualPhase θ i₀ j₀ x.1 x.2 / 4)))
            (fun x _ y _ _ => by
              simp only [Function.onFun]
              rw [← projectorPhase_kronecker, ← projectorPhase_kronecker]
              exact commute_projectorPhase_kronecker P Q x y _ _)) := by
  rw [blockPhase_eq_mul_noncommProd P Q θ i₀ j₀]
  congr 2
  exact Finset.noncommProd_congr rfl (fun x _ => projectorPhase_kronecker P Q x.1 x.2 _) _

/-- The product reflections `Aᵢ ⊗ Bⱼ` are Hermitian involutions. -/
theorem reflection_kronecker_mul_self (i : ι) (j : κ) :
    (P.reflection i ⊗ₖ Q.reflection j) * (P.reflection i ⊗ₖ Q.reflection j) = 1 := by
  rw [← mul_kronecker_mul, reflection_mul_self, reflection_mul_self, one_kronecker_one]

theorem isHermitian_reflection_kronecker (i : ι) (j : κ) :
    (P.reflection i ⊗ₖ Q.reflection j).IsHermitian := by
  rw [IsHermitian, conjTranspose_kronecker, (P.isHermitian_reflection i).eq,
    (Q.isHermitian_reflection j).eq]

/-- All product reflections commute, although they need not be local
reflections of commuting lists in each laboratory separately. -/
theorem commute_reflection_kronecker (i i' : ι) (j j' : κ) :
    Commute (P.reflection i ⊗ₖ Q.reflection j) (P.reflection i' ⊗ₖ Q.reflection j') := by
  simp only [reflection_eq_spectral, kronecker_spectral]
  exact commute_spectral _ _ _

/-- Real phases for any unit-modulus block-diagonal operator. -/
theorem sum_smul_kronecker_eq_blockPhase (f : ι → κ → ℂ) (hf : ∀ i j, ‖f i j‖ = 1) :
    ∑ i, ∑ j, f i j • (P.proj i ⊗ₖ Q.proj j) =
      blockPhase P Q (fun i j => arg (f i j)) := by
  unfold blockPhase
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  have h := Complex.norm_mul_exp_arg_mul_I (f i j)
  rw [hf i j, Complex.ofReal_one, one_mul] at h
  exact h.symm

/-- The computational-basis resolution `(|a⟩⟨a|)`. -/
def computationalBasis (α : Type*) [Fintype α] [DecidableEq α] :
    ProjectiveResolution α α where
  proj a := single a a 1
  isHermitian_proj a := by
    rw [IsHermitian, conjTranspose_single, star_one]
  proj_mul_proj a b := by
    by_cases h : a = b
    · subst h
      simp [single_mul_single_same]
    · simp [h]
  sum_proj := sum_single_one

/-- A unitary diagonal in a product computational basis is a block-phase gate
with one-dimensional sectors, so `p = d_A` and `r = d_B`. -/
theorem diagonal_eq_blockPhase (d : α × β → ℂ) (hd : ∀ x, ‖d x‖ = 1) :
    diagonal d =
      blockPhase (computationalBasis α) (computationalBasis β) (fun a b => arg (d (a, b))) := by
  rw [← sum_smul_kronecker_eq_blockPhase _ _ (fun a b => d (a, b)) (fun a b => hd (a, b)),
    ← sum_single_eq_diagonal, Fintype.sum_prod_type]
  simp [computationalBasis, single_kronecker_single, smul_single]

end NLQC.Core
