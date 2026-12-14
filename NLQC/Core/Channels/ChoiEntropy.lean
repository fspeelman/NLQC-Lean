module

public import NLQC.Core.Protocols.GateTeleportation
public import NLQC.Core.Protocols.ResourceQubits

@[expose] public section

/-!
# The Choi entropy of a bipartite unitary

`choiEntropy U` is the entanglement entropy, across Alice and Bob, of the Choi
state `(U ⊗ I)|Φ_A⟩|Φ_B⟩` (`NLQC.Core.GateTeleportation`). It is the exact
LOSCC entanglement cost of every generalized Clifford gate (upper bound
`hasApproxLOSCCS_choi`; lower bound `NLQC.Entropy.choiEntropy_le_resourceEntropy`).

* `choiEntropy_local`: invariance under local unitaries before and after `U`;
* `choiEntropy_of_decomp`: for an operator Schmidt decomposition
  `U = ∑ₖ cₖ Xₖ ⊗ Yₖ` with trace-orthogonal families (`Tr Xₖ† Xₗ = |A| δₖₗ`,
  `Tr Yₖ† Yₗ = |B| δₖₗ`), the Choi entropy is the Shannon entropy of `|cₖ|²`;
* `choiEntropy_swapGate`: the swap of two `d`-dimensional systems has Choi
  entropy `2 log₂ d`.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

section Local

omit [DecidableEq A] [DecidableEq B] in
theorem choiVector_local (U : Matrix (A × B) (A × B) ℂ) (L : Matrix A A ℂ) (M : Matrix B B ℂ)
    (C : Matrix A A ℂ) (D : Matrix B B ℂ) :
    choiVector ((L ⊗ₖ M) * U * (C ⊗ₖ D)) = ((Cᵀ ⊗ₖ L) ⊗ₖ (Dᵀ ⊗ₖ M)) *ᵥ choiVector U := by
  funext ⟨⟨a, a'⟩, ⟨b, b'⟩⟩
  simp only [choiVector, Matrix.mulVec, dotProduct, Matrix.mul_apply, kronecker_apply,
    transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun y _ => by ring

/-- **Local invariance**: `S(Choi((L ⊗ M) U (C ⊗ D))) = S(Choi(U))` for local unitaries. -/
theorem choiEntropy_local (U : Matrix (A × B) (A × B) ℂ) {L C : Matrix A A ℂ}
    {M D : Matrix B B ℂ} (hL : L ∈ unitaryGroup A ℂ) (hM : M ∈ unitaryGroup B ℂ)
    (hC : C ∈ unitaryGroup A ℂ) (hD : D ∈ unitaryGroup B ℂ) :
    choiEntropy ((L ⊗ₖ M) * U * (C ⊗ₖ D)) = choiEntropy U := by
  rw [choiEntropy, choiVector_local]
  have hCt : (Cᵀ)ᴴ * Cᵀ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul,
      ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hC, transpose_one]
  have hDt : (Dᵀ)ᴴ * Dᵀ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul,
      ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hD, transpose_one]
  have hL' : Lᴴ * L = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hL
  have hM' : Mᴴ * M = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hM
  exact resourceEntropy_kronecker_mulVec _ _ (IsIsometry.kronecker hCt hL')
    (IsIsometry.kronecker hDt hM') _

end Local

section Decomp

variable {K : Type} [Fintype K] [DecidableEq K]

omit [DecidableEq B] in
/-- **Choi entropy from an operator Schmidt decomposition** `U = ∑ₖ cₖ Xₖ ⊗ Yₖ`
with `Tr Xₖ† Xₗ = |A| δₖₗ` and `Tr Yₖ† Yₗ = |B| δₖₗ`. -/
theorem choiEntropy_of_decomp (X : K → Matrix A A ℂ) (Y : K → Matrix B B ℂ)
    (hX : ∀ k l, ∑ i, ∑ j, star (X k i j) * X l i j = if k = l then (Fintype.card A : ℂ) else 0)
    (hY : ∀ k l, ∑ i, ∑ j, star (Y k i j) * Y l i j = if k = l then (Fintype.card B : ℂ) else 0)
    [Nonempty A] [Nonempty B] (c : K → ℂ) {U : Matrix (A × B) (A × B) ℂ}
    (hU : U = ∑ k, c k • (X k ⊗ₖ Y k)) :
    choiEntropy U = (∑ k, Real.negMulLog (Complex.normSq (c k))) / Real.log 2 := by
  set P : Matrix (A × A) K ℂ := of fun p k => X k p.2 p.1 * invSqrtCard A
  set Q : Matrix (B × B) K ℂ := of fun p k => star (Y k p.2 p.1) * invSqrtCard B
  have hA := invSqrtCard_sq_complex (A := A)
  have hB := invSqrtCard_sq_complex (A := B)
  have hP : Pᴴ * P = 1 := by
    ext k l
    simp only [P, Matrix.mul_apply, conjTranspose_apply, of_apply, star_mul', star_invSqrtCard,
      Fintype.sum_prod_type, Matrix.one_apply]
    have h : ∀ a a', star (X k a' a) * (invSqrtCard A : ℂ) * (X l a' a * invSqrtCard A) =
        (invSqrtCard A : ℂ) ^ 2 * (star (X k a' a) * X l a' a) := fun a a' => by ring
    simp only [h, ← Finset.mul_sum]
    rw [Finset.sum_comm, hX]
    split_ifs
    · exact hA
    · simp
  have hY' : ∀ k l, ∑ i, ∑ j, Y k i j * star (Y l i j) =
      if k = l then (Fintype.card B : ℂ) else 0 := by
    intro k l
    have h := congrArg star (hY k l)
    simp only [star_sum, star_mul', star_star, apply_ite star, star_zero, star_natCast] at h
    rw [← h]
  have hQ : Qᴴ * Q = 1 := by
    ext k l
    simp only [Q, Matrix.mul_apply, conjTranspose_apply, of_apply, star_mul', star_star,
      star_invSqrtCard, Fintype.sum_prod_type, Matrix.one_apply]
    have h : ∀ b b', Y k b' b * (invSqrtCard B : ℂ) * (star (Y l b' b) * invSqrtCard B) =
        (invSqrtCard B : ℂ) ^ 2 * (Y k b' b * star (Y l b' b)) := fun b b' => by ring
    simp only [h, ← Finset.mul_sum]
    rw [Finset.sum_comm, hY']
    split_ifs
    · exact hB
    · simp
  rw [choiEntropy, resourceEntropy_of_decomp (choiVector U) P Q hP hQ c]
  ext ⟨a, a'⟩ ⟨b, b'⟩
  simp only [resourceMatrix_apply, choiVector, hU, Matrix.sum_apply, Matrix.smul_apply,
    kronecker_apply, smul_eq_mul, P, Q, Matrix.mul_apply, Matrix.diagonal_apply,
    conjTranspose_apply, of_apply, star_mul', star_star, star_invSqrtCard, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end Decomp

section Swap

/-- The swap has Choi entropy `2 log₂ d`. -/
theorem choiEntropy_swapGate [Nonempty A] :
    choiEntropy (swapGate A) = 2 * Real.logb 2 (Fintype.card A) := by
  set Q : Matrix (A × A) (A × A) ℂ := of fun p k => if k = (p.2, p.1) then 1 else 0
  have hQ : Qᴴ * Q = 1 := by
    ext ⟨k₁, k₂⟩ ⟨l₁, l₂⟩
    simp only [Q, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : k₁ = l₁ <;> by_cases h2 : k₂ = l₂ <;> simp [h1, h2, ite_and]
  rw [choiEntropy, resourceEntropy_of_decomp (choiVector (swapGate A)) 1 Q (by simp) hQ
    (fun _ => (invSqrtCard A : ℂ) * invSqrtCard A)]
  · have hd : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    have hn : Complex.normSq ((invSqrtCard A : ℂ) * invSqrtCard A) = ((Fintype.card A : ℝ) ^ 2)⁻¹ := by
      rw [Complex.normSq_mul, Complex.normSq_ofReal, ← inv_pow,
        ← eq_inv_of_mul_eq_one_left (invSqrtCard_sq' (A := A))]
      ring
    simp only [hn, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
      Real.negMulLog, Real.log_inv, Real.log_pow, Real.logb]
    push_cast
    field_simp
  · ext ⟨a, a'⟩ ⟨b, b'⟩
    simp only [resourceMatrix_apply, choiVector, swapGate, of_apply, Q, Matrix.mul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, conjTranspose_apply, Prod.mk.injEq]
    have e : ∀ x y : A, (x = y) = (y = x) := fun x y => propext eq_comm
    by_cases h1 : a' = b <;> by_cases h2 : b' = a <;> simp [h1, h2, e a b']

end Swap

end NLQC.Core
