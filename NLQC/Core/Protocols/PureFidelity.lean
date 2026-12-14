module

public import NLQC.Core.Games.BroadcastUncertainty
public import NLQC.Core.CDQS.RouteRank
public import NLQC.Core.Models.ChoiMetrics
public import NLQC.Math.LinearAlgebra.TraceNormSpectral
public import NLQC.Math.LinearAlgebra.TraceNormReindex

@[expose] public section

/-!
# Root fidelity with a pure state

For the Uhlmann root fidelity `F(ρ, σ) = ‖√ρ √σ‖₁ = Tr √(√σ ρ √σ)`
(`NLQC.Core.Broadcast.rootFidelity`):

* `traceNorm_vecMulVec`: `‖|a⟩⟨b|‖₁ = ‖a‖ ‖b‖`;
* `rootFidelity_vecMulVec`: `F(ρ, |ψ⟩⟨ψ|) = √⟨ψ|ρ|ψ⟩` for positive `ρ` and a unit vector `ψ`;
* `rootFidelity_choiMatrix_maximallyEntangledInput`: the root fidelity of the Choi state
  `(Φ ⊗ id)(Ψ⁺)` with `Ψ⁺` is `√(scoreU 1 Φ)`, the square root of the entanglement fidelity.
  This identifies the fidelity convention of Asadi–Culf–May and Hasegawa–Mataraarachchi
  (`F(σ, Ψ⁺) ≥ 1 - ε`) with `NLQC.Core.ControlledNLQC.IsRouteFidelity`
  (`ControlledNLQC.isRouteRootFidelity_iff`).
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Math
open scoped ComplexOrder MatrixOrder

/-- The Euclidean norm `√(Σ |vᵢ|²)` of a complex vector. -/
noncomputable def vecNorm {m : Type*} [Fintype m] (v : m → ℂ) : ℝ :=
  √(∑ i, Complex.normSq (v i))

section RankOne

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Trace norm of a rank-one matrix**: `‖|a⟩⟨b̄|‖₁ = ‖a‖ ‖b‖`. -/
theorem traceNorm_vecMulVec (a : m → ℂ) (b : n → ℂ) :
    traceNorm (vecMulVec a b) = vecNorm a * vecNorm b := by
  have hsa : 0 ≤ ∑ i, Complex.normSq (a i) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  by_cases ha : vecNorm a = 0
  · have hsum : ∑ i, Complex.normSq (a i) = 0 := by
      rwa [vecNorm, Real.sqrt_eq_zero hsa] at ha
    have ha0 : a = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (a i)).mp hsum
        i (Finset.mem_univ _)
      simpa using this
    rw [ha, zero_mul, ha0]
    simp
  set na := vecNorm a with hnadef
  have hna : 0 < na := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ha)
  let J : Matrix m Unit ℂ := Matrix.of fun i _ => a i / (na : ℂ)
  let A : Matrix Unit n ℂ := Matrix.of fun _ j => (na : ℂ) * b j
  have hnaC : (na : ℂ) ≠ 0 := by exact_mod_cast ha
  have hJ : IsIsometry J := by
    ext u u'
    simp only [J, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Subsingleton.elim u u', ↓reduceIte]
    have hsq : (na : ℂ) ^ 2 = ((∑ i, Complex.normSq (a i) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, hnadef, vecNorm, Real.sq_sqrt hsa]
    have : ∀ i, star (a i / (na : ℂ)) * (a i / (na : ℂ)) =
        (Complex.normSq (a i) : ℂ) / (na : ℂ) ^ 2 := fun i => by
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.mul_conj, mul_comm (a i)]
      field_simp
    simp only [this, ← Finset.sum_div, ← Complex.ofReal_sum, hsq]
    exact div_self (by rw [← hsq]; exact pow_ne_zero 2 hnaC)
  have hJA : J * A = vecMulVec a b := by
    ext i j
    simp only [J, A, Matrix.mul_apply, Matrix.of_apply, vecMulVec_apply, Finset.univ_unique,
      Finset.sum_singleton]
    field_simp
  rw [← hJA, hJ.traceNorm_mul_eq]
  have hgram : A * Aᴴ =
      Matrix.diagonal fun _ => ((na ^ 2 * ∑ j, Complex.normSq (b j) : ℝ) : ℂ) := by
    ext u u'
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.diagonal_apply, Subsingleton.elim u u', ↓reduceIte, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.mul_conj]
    ring
  rw [traceNorm_eq_sum_sqrt_of_diagonal_gram A _ (fun _ => mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)) hgram]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hna.le]
  rfl

end RankOne

section Pure

variable {X : Type} [Fintype X] [DecidableEq X]

theorem msqrt_eq_self_of_idempotent {P : Matrix X X ℂ} (hP : P.PosSemidef) (hPP : P * P = P) :
    msqrt P = P := by
  apply cfc_eq_self hP
  intro x hx
  rcases IsIdempotentElem.spectrum_subset ℝ hPP hx with h | h
  · rw [Set.mem_singleton_iff.mp h, Real.sqrt_zero]
  · rw [Set.mem_singleton_iff.mp h, Real.sqrt_one]

omit [DecidableEq X] in
theorem sum_normSq_eq_re_dotProduct (v : X → ℂ) :
    ∑ i, Complex.normSq (v i) = (star v ⬝ᵥ v).re := by
  simp [dotProduct, Complex.re_sum, Complex.normSq_apply, mul_comm]

/-- **Root fidelity with a pure state**: `F(ρ, |ψ⟩⟨ψ|) = √⟨ψ|ρ|ψ⟩` for `ρ ≥ 0` and `‖ψ‖ = 1`. -/
theorem rootFidelity_vecMulVec {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef) {ψ : X → ℂ}
    (hψ : ∑ i, Complex.normSq (ψ i) = 1) :
    Broadcast.rootFidelity ρ (vecMulVec ψ (star ψ)) = √((star ψ ⬝ᵥ (ρ *ᵥ ψ)).re) := by
  have hdot : star ψ ⬝ᵥ ψ = 1 := by
    rw [dotProduct]
    simp_rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    rw [← Complex.ofReal_sum, hψ, Complex.ofReal_one]
  have hP : (vecMulVec ψ (star ψ)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ
  have hPP : vecMulVec ψ (star ψ) * vecMulVec ψ (star ψ) = vecMulVec ψ (star ψ) := by
    rw [vecMulVec_mul_vecMulVec, hdot, one_smul]
  rw [Broadcast.rootFidelity, msqrt_eq_self_of_idempotent hP hPP, Matrix.mul_vecMulVec,
    traceNorm_vecMulVec]
  have hnψ : vecNorm (star ψ) = 1 := by
    simp [vecNorm, hψ]
  rw [hnψ, mul_one, vecNorm, sum_normSq_eq_re_dotProduct]
  congr 2
  have hs := msqrt_mul_self hρ
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    (Broadcast.msqrt_isHermitian ρ).eq, hs]

end Pure

section Choi

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The maximally entangled vector `|Ψ⁺⟩ = d^{-1/2} Σ_q |q q⟩`. -/
noncomputable def maxEntVector (Q : Type) [Fintype Q] [DecidableEq Q] : Q × Q → ℂ :=
  fun p => (((√(Fintype.card Q : ℝ))⁻¹ : ℝ) : ℂ) * (1 : Matrix Q Q ℂ) p.1 p.2

omit [DecidableEq Q] in
theorem maxEntCoeff_mul_self :
    (((√(Fintype.card Q : ℝ))⁻¹ : ℝ) : ℂ) * (((√(Fintype.card Q : ℝ))⁻¹ : ℝ) : ℂ) =
      (Fintype.card Q : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_inv, Complex.ofReal_natCast]

/-- `Ψ⁺ = |Ψ⁺⟩⟨Ψ⁺|`, the Choi state of the identity. -/
theorem maximallyEntangledInput_eq_vecMulVec :
    maximallyEntangledInput Q = vecMulVec (maxEntVector Q) (star (maxEntVector Q)) := by
  ext p q
  rw [maximallyEntangledInput, choiMatrix_adConj, vecMulVec_apply]
  simp only [maxEntVector, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [← maxEntCoeff_mul_self]
  ring

theorem sum_normSq_maxEntVector [Nonempty Q] : ∑ p, Complex.normSq (maxEntVector Q p) = 1 := by
  have h : ∀ p : Q × Q, Complex.normSq (maxEntVector Q p) =
      (Fintype.card Q : ℝ)⁻¹ * (if p.1 = p.2 then 1 else 0) := by
    intro p
    simp only [maxEntVector, Complex.normSq_mul, Complex.normSq_ofReal, Matrix.one_apply]
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    split_ifs <;> simp
  simp only [h, ← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

/-- The entanglement fidelity is the overlap `⟨Ψ⁺|(Φ ⊗ id)(Ψ⁺)|Ψ⁺⟩`. -/
theorem scoreU_one_eq_dotProduct (Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ) :
    scoreU 1 Φ = (star (maxEntVector Q) ⬝ᵥ (choiMatrix Φ *ᵥ maxEntVector Q)).re := by
  rw [scoreU]
  congr 1
  simp only [dotProduct, mulVec, Pi.star_apply, maxEntVector, star_mul', Complex.star_def,
    Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [← maxEntCoeff_mul_self]
  ring

/-- **The paper's fidelity is the square root of the entanglement fidelity**: for a map with
positive Choi state, `F((Φ ⊗ id)(Ψ⁺), Ψ⁺) = √(scoreU 1 Φ)` (Uhlmann root fidelity). -/
theorem rootFidelity_choiMatrix_maximallyEntangledInput [Nonempty Q]
    {Φ : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ} (hΦ : (choiMatrix Φ).PosSemidef) :
    Broadcast.rootFidelity (choiMatrix Φ) (maximallyEntangledInput Q) = √(scoreU 1 Φ) := by
  rw [maximallyEntangledInput_eq_vecMulVec, rootFidelity_vecMulVec hΦ sum_normSq_maxEntVector,
    scoreU_one_eq_dotProduct]

end Choi

namespace ControlledNLQC

variable {X Y Q : Type} [Fintype Q] [DecidableEq Q]

theorem posSemidef_choiMatrix_routeOutput (P : ControlledNLQC X Y Q Unit Q Q) (b : Bool) (x : X)
    (y : Y) : (choiMatrix (P.routeOutput b x y)).PosSemidef := by
  cases b
  · rw [routeOutput_false, channelOf_comp_channelOf]
    exact posSemidef_choiMatrix_channelOf _
  · rw [routeOutput_true, channelOf_comp_channelOf]
    exact posSemidef_choiMatrix_channelOf _

/-- **`(ε₀, ε₁)`-correct `f`-routing, literally** (Asadi–Culf–May `def:qubitfrouting`,
Hasegawa–Mataraarachchi `def:f-routing`): on input `(x, y)` the decoded state
`σ = (D ∘ Tr ∘ N^{x,y} ⊗ id)(Ψ⁺)` of the receiving party satisfies
`F(σ, Ψ⁺) = Tr √(√Ψ⁺ σ √Ψ⁺) ≥ 1 - ε`, with `ε = ε₀` when `f x y = false` (Alice receives)
and `ε = ε₁` when `f x y = true` (Bob receives). -/
def IsRouteRootFidelity (P : ControlledNLQC X Y Q Unit Q Q) (f : X → Y → Bool) (ε₀ ε₁ : ℝ) :
    Prop :=
  ∀ x y, 1 - (if f x y then ε₁ else ε₀) ≤
    Broadcast.rootFidelity (choiMatrix (P.routeOutput (f x y) x y)) (maximallyEntangledInput Q)

theorem isRouteRootFidelity_iff [Nonempty Q] {P : ControlledNLQC X Y Q Unit Q Q}
    {f : X → Y → Bool} {ε₀ ε₁ : ℝ} :
    IsRouteRootFidelity P f ε₀ ε₁ ↔ IsRouteFidelity P f ε₀ ε₁ := by
  simp only [IsRouteRootFidelity, IsRouteFidelity,
    rootFidelity_choiMatrix_maximallyEntangledInput (posSemidef_choiMatrix_routeOutput _ _ _ _)]

end ControlledNLQC

end NLQC.Core
