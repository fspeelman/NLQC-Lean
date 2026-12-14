module

public import NLQC.Core.Protocols.SchmidtMassBounds
public import NLQC.Core.Protocols.ControlledDilation
public import NLQC.Core.Models.ClassicalCommunication.FiniteMixed
public import NLQC.Core.Protocols.Truncation

@[expose] public section

/-!
# Trading quantum messages for entanglement
-/

namespace NLQC.Core

open Matrix NLQC ClassicalCommunication
open scoped Kronecker Matrix.Norms.Frobenius

section Teleport

variable {ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA' ιB' εA εB SA SB : Type}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
  [Fintype μA] [Fintype μB] [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB]
  [Fintype ιA'] [Fintype ιB'] [Fintype εA] [Fintype εB] [Fintype SA] [Fintype SB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA]
  [DecidableEq κB] [DecidableEq μA] [DecidableEq μB] [DecidableEq σA] [DecidableEq σB]
  [DecidableEq ηA] [DecidableEq ηB] [DecidableEq ιA'] [DecidableEq ιB'] [DecidableEq εA]
  [DecidableEq εB] [DecidableEq SA] [DecidableEq SB]
  (EA : UnitaryErrorBasis μA SA) (EB : UnitaryErrorBasis μB SB)

/-- Alice's Bell measurement on her message `m` and her half `a` of `Φ_{μA}`,
outcome `s`: `⟨β_s|_{ma} = ∑ W_s(a, m)/√|μA| ⟨m, a|`; her half `b'` of `Φ_{μB}`
is kept. Columns `((k, m), (a, b'))`, rows `((k, b'), ())`. -/
noncomputable def aliceTele (s : SA) :
    Matrix ((κA × μB) × Unit) ((κA × μA) × (μA × μB)) ℂ :=
  of fun r c => if r.1.1 = c.1.1 ∧ r.1.2 = c.2.2 then EA.W s c.2.1 c.1.2 * invSqrtCard μA else 0

/-- Bob's Bell measurement on his message `n` and his half `b` of `Φ_{μB}`. -/
noncomputable def bobTele (t : SB) :
    Matrix ((κB × μA) × Unit) ((κB × μB) × (μA × μB)) ℂ :=
  of fun r c => if r.1.1 = c.1.1 ∧ r.1.2 = c.2.1 then EB.W t c.2.2 c.1.2 * invSqrtCard μB else 0

theorem aliceTele_gram_apply (s : SA) (k k' : κA) (m m' a a' : μA) (b b' : μB) :
    ((aliceTele (κA := κA) (μB := μB) EA s)ᴴ * aliceTele EA s :
        Matrix ((κA × μA) × (μA × μB)) ((κA × μA) × (μA × μB)) ℂ) ((k, m), (a, b))
        ((k', m'), (a', b')) =
      if k = k' ∧ b = b' then
        star (EA.W s a m) * EA.W s a' m' * ((invSqrtCard μA : ℂ) ^ 2) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, aliceTele, of_apply, Fintype.sum_unique]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single b]
  · by_cases hk : k = k' <;> by_cases hb : b = b' <;>
      simp [hk, hb, star_invSqrtCard, sq, mul_comm, mul_left_comm, mul_assoc]
  · intro b₁ _ hb₁; simp [hb₁]
  · simp
  · intro k₁ _ hk₁
    refine Finset.sum_eq_zero fun b₁ _ => ?_
    simp [hk₁]
  · simp

theorem sum_aliceTele [Nonempty μA] :
    ∑ s, (aliceTele (κA := κA) (μB := μB) EA s)ᴴ * aliceTele EA s = 1 := by
  ext ⟨⟨k, m⟩, ⟨a, b⟩⟩ ⟨⟨k', m'⟩, ⟨a', b'⟩⟩
  rw [Matrix.sum_apply]
  simp only [aliceTele_gram_apply]
  have hd : (Fintype.card μA : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : ((invSqrtCard μA : ℂ)) ^ 2 * (Fintype.card μA : ℂ) = 1 := invSqrtCard_sq_complex
  by_cases hk : k = k' <;> by_cases hb : b = b' <;> simp only [hk, hb, and_self, and_true,
    and_false, ite_true, ite_false, Finset.sum_const_zero, Matrix.one_apply, Prod.mk.injEq, true_and,
    false_and]
  have e : ∑ s, star (EA.W s a m) * EA.W s a' m' * ((invSqrtCard μA : ℂ) ^ 2) =
      ((invSqrtCard μA : ℂ) ^ 2) * ∑ s, EA.W s a' m' * star (EA.W s a m) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  rw [e, EA.complete a' m' a m]
  by_cases h1 : a = a' <;> by_cases h2 : m = m'
  · subst h1 h2; simp [hc]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2, Ne.symm h1]
  · simp [h1, h2, Ne.symm h1]

theorem bobTele_gram_apply (t : SB) (l l' : κB) (n n' b b' : μB) (a a' : μA) :
    ((bobTele (κB := κB) (μA := μA) EB t)ᴴ * bobTele EB t :
        Matrix ((κB × μB) × (μA × μB)) ((κB × μB) × (μA × μB)) ℂ) ((l, n), (a, b))
        ((l', n'), (a', b')) =
      if l = l' ∧ a = a' then
        star (EB.W t b n) * EB.W t b' n' * ((invSqrtCard μB : ℂ) ^ 2) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, bobTele, of_apply, Fintype.sum_unique]
  rw [Finset.sum_eq_single l, Finset.sum_eq_single a]
  · by_cases hl : l = l' <;> by_cases ha : a = a' <;>
      simp [hl, ha, star_invSqrtCard, sq, mul_comm, mul_left_comm, mul_assoc]
  · intro a₁ _ ha₁; simp [ha₁]
  · simp
  · intro l₁ _ hl₁
    refine Finset.sum_eq_zero fun a₁ _ => ?_
    simp [hl₁]
  · simp

theorem sum_bobTele [Nonempty μB] :
    ∑ t, (bobTele (κB := κB) (μA := μA) EB t)ᴴ * bobTele EB t = 1 := by
  ext ⟨⟨l, n⟩, ⟨a, b⟩⟩ ⟨⟨l', n'⟩, ⟨a', b'⟩⟩
  rw [Matrix.sum_apply]
  simp only [bobTele_gram_apply]
  have hc : ((invSqrtCard μB : ℂ)) ^ 2 * (Fintype.card μB : ℂ) = 1 := invSqrtCard_sq_complex
  by_cases hl : l = l' <;> by_cases ha : a = a' <;> simp only [hl, ha, and_self, and_true,
    and_false, ite_true, ite_false, Finset.sum_const_zero, Matrix.one_apply, Prod.mk.injEq, true_and,
    false_and]
  have e : ∑ t, star (EB.W t b n) * EB.W t b' n' * ((invSqrtCard μB : ℂ) ^ 2) =
      ((invSqrtCard μB : ℂ) ^ 2) * ∑ t, EB.W t b' n' * star (EB.W t b n) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  rw [e, EB.complete b' n' b n]
  by_cases h1 : b = b' <;> by_cases h2 : n = n'
  · subst h1 h2; simp [hc]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2, Ne.symm h1]
  · simp [h1, h2, Ne.symm h1]

/-- A Kraus family followed by a complete family of measurements on its output
and an untouched register is again a Kraus family. -/
theorem sum_mul_kronecker_one {σ ε S κ ι κ' R : Type} [Fintype σ] [Fintype ε] [Fintype S]
    [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype R] [DecidableEq ι] [DecidableEq κ]
    [DecidableEq R] (T : S → Matrix κ' (κ × R) ℂ) (hT : ∑ s, (T s)ᴴ * T s = 1)
    (K : σ → ε → Matrix κ ι ℂ) (hK : ∑ x, ∑ e, (K x e)ᴴ * K x e = 1) :
    ∑ xs : σ × S, ∑ e, (T xs.2 * (K xs.1 e ⊗ₖ (1 : Matrix R R ℂ)))ᴴ *
      (T xs.2 * (K xs.1 e ⊗ₖ (1 : Matrix R R ℂ))) = 1 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ x, ∑ s, ∑ e, (T s * (K x e ⊗ₖ (1 : Matrix R R ℂ)))ᴴ *
      (T s * (K x e ⊗ₖ (1 : Matrix R R ℂ))) = ∑ e, ((K x e)ᴴ * K x e) ⊗ₖ (1 : Matrix R R ℂ) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_sum]
    have hs : ∑ s, (T s)ᴴ * (T s * (K x e ⊗ₖ (1 : Matrix R R ℂ))) =
        (∑ s, (T s)ᴴ * T s) * (K x e ⊗ₖ (1 : Matrix R R ℂ)) := by
      simp only [Matrix.sum_mul, Matrix.mul_assoc]
    rw [hs, hT, Matrix.one_mul, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul]
  simp only [h]
  rw [show ∑ x, ∑ e, ((K x e)ᴴ * K x e) ⊗ₖ (1 : Matrix R R ℂ) =
      (∑ x, ∑ e, (K x e)ᴴ * K x e) ⊗ₖ (1 : Matrix R R ℂ) by simp only [sum_kronecker],
    hK, one_kronecker_one]

/-- Regroup `ι × (R × ρ)` as `(ι × ρ) × R`. -/
def teleRegroup (ι ρ R : Type) : ι × (R × ρ) ≃ (ι × ρ) × R where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun q := (q.1.1, (q.2, q.1.2))
  left_inv := by rintro ⟨_, ⟨_, _⟩⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl

/-- Alice's teleporting Kraus operators: her instrument, then the Bell measurement. -/
noncomputable def teleOpA (K : σA → ηA → Matrix (κA × μA) (ιA × ρA) ℂ) (xs : σA × SA) (e : ηA) :
    Matrix ((κA × μB) × Unit) (ιA × ((μA × μB) × ρA)) ℂ :=
  (aliceTele EA xs.2 * (K xs.1 e ⊗ₖ (1 : Matrix (μA × μB) (μA × μB) ℂ))).submatrix
    id (teleRegroup ιA ρA (μA × μB))

omit [DecidableEq σA] [DecidableEq ηA] in
theorem teleOpA_normalized [Nonempty μA] (K : σA → ηA → Matrix (κA × μA) (ιA × ρA) ℂ)
    (hK : ∑ x, ∑ e, (K x e)ᴴ * K x e = 1) :
    ∑ xs, ∑ e, (teleOpA (μB := μB) EA K xs e)ᴴ * teleOpA EA K xs e = 1 := by
  have h := sum_mul_kronecker_one (R := μA × μB) (aliceTele (κA := κA) (μB := μB) EA)
    (sum_aliceTele EA) K hK
  have hterm : ∀ xs e, (teleOpA (μB := μB) EA K xs e)ᴴ * teleOpA EA K xs e =
      ((aliceTele EA xs.2 * (K xs.1 e ⊗ₖ (1 : Matrix (μA × μB) (μA × μB) ℂ)))ᴴ *
        (aliceTele EA xs.2 * (K xs.1 e ⊗ₖ (1 : Matrix (μA × μB) (μA × μB) ℂ)))).submatrix
          (teleRegroup ιA ρA (μA × μB)) (teleRegroup ιA ρA (μA × μB)) := fun xs e => by
    ext i j
    simp only [teleOpA, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id]
  simp only [hterm, ← submatrix_sum, h, submatrix_one_equiv]

/-- Bob's teleporting Kraus operators. -/
noncomputable def teleOpB (L : σB → ηB → Matrix (κB × μB) (ιB × ρB) ℂ) (yt : σB × SB) (f : ηB) :
    Matrix ((κB × μA) × Unit) (ιB × ((μA × μB) × ρB)) ℂ :=
  (bobTele EB yt.2 * (L yt.1 f ⊗ₖ (1 : Matrix (μA × μB) (μA × μB) ℂ))).submatrix
    id (teleRegroup ιB ρB (μA × μB))

omit [DecidableEq σB] [DecidableEq ηB] in
theorem teleOpB_normalized [Nonempty μB] (L : σB → ηB → Matrix (κB × μB) (ιB × ρB) ℂ)
    (hL : ∑ y, ∑ f, (L y f)ᴴ * L y f = 1) :
    ∑ yt, ∑ f, (teleOpB (μA := μA) EB L yt f)ᴴ * teleOpB EB L yt f = 1 := by
  have h := sum_mul_kronecker_one (R := μA × μB) (bobTele (κB := κB) (μA := μA) EB)
    (sum_bobTele EB) L hL
  have hterm : ∀ yt f, (teleOpB (μA := μA) EB L yt f)ᴴ * teleOpB EB L yt f =
      ((bobTele EB yt.2 * (L yt.1 f ⊗ₖ (1 : Matrix (μA × μB) (μA × μB) ℂ)))ᴴ *
        (bobTele EB yt.2 * (L yt.1 f ⊗ₖ (1 : Matrix (μA × μB) (μA × μB) ℂ)))).submatrix
          (teleRegroup ιB ρB (μA × μB)) (teleRegroup ιB ρB (μA × μB)) := fun yt f => by
    ext i j
    simp only [teleOpB, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id]
  simp only [hterm, ← submatrix_sum, h, submatrix_one_equiv]

theorem isIsometry_mul_one_kronecker_conjTranspose {o κ μ : Type} [Fintype o] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] {D : Matrix o (κ × μ) ℂ} (hD : IsIsometry D)
    {W : Matrix μ μ ℂ} (hW : W ∈ unitaryGroup μ ℂ) :
    IsIsometry ((D * ((1 : Matrix κ κ ℂ) ⊗ₖ Wᴴ)).submatrix id (Equiv.prodPUnit (κ × μ))) := by
  have hW' : IsIsometry Wᴴ := by
    unfold IsIsometry
    rw [conjTranspose_conjTranspose]
    exact mem_unitaryGroup_iff.mp hW
  simpa using (hD.mul (isIsometry_one.kronecker hW')).submatrix_equiv (Equiv.refl o)
    (Equiv.prodPUnit (κ × μ))

/-- **Teleporting the quantum messages** [note, `lem:teleport`]. -/
noncomputable def teleport [Nonempty μA] [Nonempty μB]
    (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA' ιB' εA εB) :
    FiniteClassicalProtocol ιA ιB ((μA × μB) × ρA) ((μA × μB) × ρB) (κA × μB) (κB × μA)
      Unit Unit (σA × SA) (σB × SB) ηA ηB ιA' ιB' εA εB where
  resource := prodResource (maxEntangled (μA × μB)) P.resource
  resource_unit := isUnitVector_prodResource isUnitVector_maxEntangled' P.resource_unit
  instrumentA := ⟨teleOpA EA P.instrumentA.operator, teleOpA_normalized EA _
    P.instrumentA.normalized⟩
  instrumentB := ⟨teleOpB EB P.instrumentB.operator, teleOpB_normalized EB _
    P.instrumentB.normalized⟩
  decA xs yt := (P.decA xs.1 yt.1 * ((1 : Matrix κA κA ℂ) ⊗ₖ (EB.W yt.2)ᴴ)).submatrix id
    (Equiv.prodPUnit (κA × μB))
  decB xs yt := (P.decB xs.1 yt.1 * ((1 : Matrix κB κB ℂ) ⊗ₖ (EA.W xs.2)ᴴ)).submatrix id
    (Equiv.prodPUnit (κB × μA))
  decA_isometry _ yt := isIsometry_mul_one_kronecker_conjTranspose (P.decA_isometry _ _)
    (EB.mem yt.2)
  decB_isometry xs _ := isIsometry_mul_one_kronecker_conjTranspose (P.decB_isometry _ _)
    (EA.mem xs.2)

omit [Fintype ιA] [Fintype ρA] [Fintype σA] [Fintype ηA] [DecidableEq ιA] [DecidableEq ρA]
  [DecidableEq σA] [DecidableEq ηA] in
theorem teleOpA_apply (K : σA → ηA → Matrix (κA × μA) (ιA × ρA) ℂ) (xs : σA × SA) (e : ηA)
    (k : κA) (b₁ : μB) (i : ιA) (a : μA) (b' : μB) (rA : ρA) :
    teleOpA EA K xs e ((k, b₁), ()) (i, ((a, b'), rA)) =
      if b₁ = b' then ∑ m, EA.W xs.2 a m * invSqrtCard μA * K xs.1 e (k, m) (i, rA) else 0 := by
  simp only [teleOpA, teleRegroup, submatrix_apply, id, Equiv.coe_fn_mk, Matrix.mul_apply,
    Fintype.sum_prod_type, aliceTele, of_apply, kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single k]
  · by_cases hb : b₁ = b'
    · subst hb
      simp only [true_and, ite_true]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b₁]
      · simp
      · intro b₂ _ hb₂; simp [hb₂, Ne.symm hb₂]
      · simp
      · intro a₂ _ ha₂
        refine Finset.sum_eq_zero fun b₂ _ => ?_
        simp [ha₂]
      · simp
    · simp only [hb, ite_false]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun a₂ _ =>
        Finset.sum_eq_zero fun b₂ _ => ?_
      by_cases h2 : b₁ = b₂
      · subst h2; simp [hb]
      · simp [h2]
  · intro k₂ _ hk₂
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun a₂ _ =>
      Finset.sum_eq_zero fun b₂ _ => ?_
    simp [Ne.symm hk₂]
  · simp

omit [Fintype ιB] [Fintype ρB] [Fintype σB] [Fintype ηB] [DecidableEq ιB] [DecidableEq ρB]
  [DecidableEq σB] [DecidableEq ηB] in
theorem teleOpB_apply (L : σB → ηB → Matrix (κB × μB) (ιB × ρB) ℂ) (yt : σB × SB) (f : ηB)
    (l : κB) (a₁ : μA) (j : ιB) (a' : μA) (b : μB) (rB : ρB) :
    teleOpB EB L yt f ((l, a₁), ()) (j, ((a', b), rB)) =
      if a₁ = a' then ∑ n, EB.W yt.2 b n * invSqrtCard μB * L yt.1 f (l, n) (j, rB) else 0 := by
  simp only [teleOpB, teleRegroup, submatrix_apply, id, Equiv.coe_fn_mk, Matrix.mul_apply,
    Fintype.sum_prod_type, bobTele, of_apply, kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single l]
  · by_cases ha : a₁ = a'
    · subst ha
      simp only [true_and, ite_true]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_eq_single a₁, Finset.sum_eq_single b]
      · simp
      · intro b₂ _ hb₂; simp [hb₂]
      · simp
      · intro a₂ _ ha₂
        refine Finset.sum_eq_zero fun b₂ _ => ?_
        simp [ha₂, Ne.symm ha₂]
      · simp
    · simp only [ha, ite_false]
      refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun a₂ _ =>
        Finset.sum_eq_zero fun b₂ _ => ?_
      by_cases h2 : a₁ = a₂
      · subst h2; simp [ha]
      · simp [h2]
  · intro l₂ _ hl₂
    refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun a₂ _ =>
      Finset.sum_eq_zero fun b₂ _ => ?_
    simp [Ne.symm hl₂]
  · simp

theorem decoder_tele_apply {o κ μ : Type} [Fintype κ] [Fintype μ] [DecidableEq κ]
    (D : Matrix o (κ × μ) ℂ) (W : Matrix μ μ ℂ) (p : o) (k : κ) (b₁ : μ) :
    (D * ((1 : Matrix κ κ ℂ) ⊗ₖ Wᴴ)).submatrix id (Equiv.prodPUnit (κ × μ)) p ((k, b₁), ()) =
      ∑ n, D p (k, n) * star (W b₁ n) := by
  simp only [submatrix_apply, id, Equiv.prodPUnit_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, Matrix.one_apply, conjTranspose_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k₂ _ hk₂; simp [hk₂]
  · simp

theorem invSqrtCard_prod (A B : Type) [Fintype A] [Fintype B] :
    (invSqrtCard (A × B) : ℂ) = invSqrtCard A * invSqrtCard B := by
  simp only [invSqrtCard, Fintype.card_prod, Nat.cast_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]
  push_cast
  ring

theorem sum_comm₄ {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm

omit [Fintype ιA] [Fintype ιB] [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq σA]
  [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] in
/-- **The teleportation step** on the encoded state: only the Bell-matched
ancilla values survive. -/
theorem encoded_teleport (K : σA → ηA → Matrix (κA × μA) (ιA × ρA) ℂ)
    (L : σB → ηB → Matrix (κB × μB) (ιB × ρB) ℂ) (η : ρA × ρB → ℂ)
    (xs : σA × SA) (yt : σB × SB) (e : ηA) (f : ηB) (k : κA) (b₁ : μB) (l : κB) (a₁ : μA)
    (i : ιA) (j : ιB) :
    ∑ rA' : (μA × μB) × ρA, ∑ rB' : (μA × μB) × ρB,
        (teleOpA EA K xs e ((k, b₁), ()) (i, rA') * teleOpB EB L yt f ((l, a₁), ()) (j, rB')) *
          prodResource (maxEntangled (μA × μB)) η (rA', rB') =
      ((invSqrtCard μA : ℂ) * invSqrtCard μB) ^ 2 * ∑ m, ∑ n,
        EA.W xs.2 a₁ m * EB.W yt.2 b₁ n *
          ∑ rA, ∑ rB, (K xs.1 e (k, m) (i, rA) * L yt.1 f (l, n) (j, rB)) * η (rA, rB) := by
  set cA : ℂ := (invSqrtCard μA : ℂ)
  set cB : ℂ := (invSqrtCard μB : ℂ)
  set SAf : μA → ρA → ℂ := fun a rA => ∑ m, EA.W xs.2 a m * cA * K xs.1 e (k, m) (i, rA)
  set SBf : μB → ρB → ℂ := fun b rB => ∑ n, EB.W yt.2 b n * cB * L yt.1 f (l, n) (j, rB)
  have hF : ∀ (rA' : (μA × μB) × ρA) (rB' : (μA × μB) × ρB),
      (teleOpA EA K xs e ((k, b₁), ()) (i, rA') * teleOpB EB L yt f ((l, a₁), ()) (j, rB')) *
          prodResource (maxEntangled (μA × μB)) η (rA', rB') =
        if rA'.1 = (a₁, b₁) then (if rB'.1 = (a₁, b₁) then
          (cA * cB) * (SAf a₁ rA'.2 * SBf b₁ rB'.2) * η (rA'.2, rB'.2) else 0) else 0 := by
    rintro ⟨⟨a, b'⟩, rA⟩ ⟨⟨a', b⟩, rB⟩
    simp only [teleOpA_apply, teleOpB_apply, prodResource, maxEntangled, Prod.mk.injEq,
      invSqrtCard_prod]
    by_cases h1 : b₁ = b' <;> by_cases h2 : a₁ = a' <;> by_cases h3 : a = a' <;>
      by_cases h4 : b' = b <;> simp [h1, h2, h3, h4, SAf, SBf, cA, cB] <;> grind
  simp only [hF, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (f := fun rB' : (μA × μB) × ρB => ite _ _ _),
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [SAf, SBf, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm₄ (fun m n rA rB => ((invSqrtCard μA : ℂ) * invSqrtCard μB) ^ 2 *
    (EA.W xs.2 a₁ m * EB.W yt.2 b₁ n * ((K xs.1 e (k, m) (i, rA) * L yt.1 f (l, n) (j, rB)) *
      η (rA, rB))))]
  refine Finset.sum_congr rfl fun rA _ => Finset.sum_congr rfl fun rB _ =>
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [cA, cB]
  ring

theorem sum_star_mul_errorBasis (s : SA) (m m' : μA) :
    ∑ a, star (EA.W s a m) * EA.W s a m' = if m = m' then 1 else 0 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.mp (EA.mem s)) m) m'
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Undoing `W_s` after the Bell measurement. -/
theorem sum_corrected {S μ : Type} [Fintype S] [DecidableEq S] [Fintype μ]
    [DecidableEq μ] (E : UnitaryErrorBasis μ S) (s : S) (D : μ → ℂ) (n' : μ) :
    ∑ b, (∑ n, D n * star (E.W s b n)) * E.W s b n' = D n' := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, sum_star_mul_errorBasis E s]
  simp

/-- The bilinear rearrangement behind `branchAmplitude_teleport`. -/
theorem sum_bilinear {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (X : α → ℂ) (Y : β → ℂ) (U : β → γ → ℂ) (V : α → δ → ℂ) (Z : γ → δ → ℂ) (c : ℂ) :
    ∑ a, ∑ b, X a * Y b * (c * ∑ m, ∑ n, U b m * V a n * Z m n) =
      c * ∑ m, ∑ n, (∑ a, X a * V a n) * (∑ b, Y b * U b m) * Z m n := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm₄ (fun a b m n => X a * Y b * (c * (U b m * V a n * Z m n)))]
  apply Finset.sum_congr rfl; intro m _
  apply Finset.sum_congr rfl; intro n _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  ring

omit [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] [DecidableEq ιA']
  [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB] in
/-- **Teleported branches** [note, `lem:teleport`]: each branch of the teleported
protocol is `(|μA| |μB|)^{-1/2}`-squared times the original branch. -/
theorem branchAmplitude_teleport [Nonempty μA] [Nonempty μB]
    (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA' ιB' εA εB)
    (x : σA) (s : SA) (y : σB) (t : SB) (e : ηA) (f : ηB) :
    (teleport EA EB P).branchAmplitude (x, s) (y, t) e f =
      (((invSqrtCard μA : ℂ) * invSqrtCard μB) ^ 2) • P.branchAmplitude x y e f := by
  ext ⟨p, q⟩ ⟨i, j⟩
  rw [FiniteClassicalProtocol.branchAmplitude, FiniteClassicalProtocol.branchAmplitude,
    Matrix.smul_apply, globalIsometry_entry, globalIsometry_entry]
  have hE := fun k b₁ l a₁ => encoded_teleport EA EB P.instrumentA.operator
    P.instrumentB.operator P.resource (x, s) (y, t) e f k b₁ l a₁ i j
  simp only [Fintype.sum_prod_type] at hE
  simp only [teleport, Fintype.sum_unique, PUnit.default_eq_unit, Fintype.sum_prod_type,
    decoder_tele_apply, hE]
  rw [smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l _
  rw [sum_bilinear (fun b₁ => ∑ n, P.decA x y p (k, n) * star (EB.W t b₁ n))
    (fun a₁ => ∑ m, P.decB x y q (l, m) * star (EA.W s a₁ m)) (EA.W s) (EB.W t)
    (fun m n => ∑ rA, ∑ rB, P.instrumentA.operator x e (k, m) (i, rA) *
      P.instrumentB.operator y f (l, n) (j, rB) * P.resource (rA, rB))]
  simp only [sum_corrected]
  congr 1
  rw [Finset.sum_comm]

/-- A unitary error basis on `A` has `|A|²` elements. -/
theorem card_errorBasis {A S : Type} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [Nonempty A] (E : UnitaryErrorBasis A S) : (Fintype.card S : ℂ) = (Fintype.card A : ℂ) ^ 2 := by
  have hd : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : ∑ s, ∑ i, ∑ j, star (E.W s i j) * E.W s i j =
      (Fintype.card S : ℂ) * Fintype.card A := by
    simp only [E.trace_orth, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ s, ∑ i, ∑ j, star (E.W s i j) * E.W s i j = (Fintype.card A : ℂ) ^ 3 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset S))]
    have : ∀ i j, ∑ s, star (E.W s i j) * E.W s i j = (Fintype.card A : ℂ) := fun i j => by
      have := E.complete i j i j
      simp only [and_self, ite_true] at this
      rw [← this]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h3 := h1.symm.trans h2
  have : (Fintype.card S : ℂ) * Fintype.card A = (Fintype.card A : ℂ) ^ 2 * Fintype.card A := by
    rw [h3]; ring
  exact mul_right_cancel₀ hd this

theorem channelOf_smul' {ι κ ε : Type} [Fintype ι] [Fintype κ] [Fintype ε] [DecidableEq ι]
    [DecidableEq κ] (c : ℂ) (F : Matrix (κ × ε) ι ℂ) :
    channelOf (c • F) = (c * star c) • channelOf F := by
  apply LinearMap.ext
  intro X
  simp only [channelOf_apply, LinearMap.smul_apply, Matrix.smul_mul, Matrix.mul_smul,
    conjTranspose_smul, map_smul, smul_smul]
  rw [mul_comm]

omit [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] [DecidableEq εA]
  [DecidableEq εB] in
/-- **[note, `lem:teleport`]**: the teleported LOSCC protocol has exactly the
channel of the original protocol with quantum messages. -/
theorem operationalChannel_teleport [Nonempty μA] [Nonempty μB]
    (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA' ιB' εA εB) :
    (teleport EA EB P).operationalChannel = P.operationalChannel := by
  set c : ℂ := ((invSqrtCard μA : ℂ) * invSqrtCard μB) ^ 2
  have hc : (Fintype.card SA : ℂ) * (Fintype.card SB : ℂ) * (c * star c) = 1 := by
    have hA := invSqrtCard_sq_complex (A := μA)
    have hB := invSqrtCard_sq_complex (A := μB)
    have hcc : c * star c = ((invSqrtCard μA : ℂ) ^ 2) ^ 2 * ((invSqrtCard μB : ℂ) ^ 2) ^ 2 := by
      simp only [c, star_pow, star_mul', star_invSqrtCard]
      ring
    rw [hcc, card_errorBasis EA, card_errorBasis EB]
    calc (Fintype.card μA : ℂ) ^ 2 * (Fintype.card μB : ℂ) ^ 2 *
          (((invSqrtCard μA : ℂ) ^ 2) ^ 2 * ((invSqrtCard μB : ℂ) ^ 2) ^ 2)
        = ((invSqrtCard μA : ℂ) ^ 2 * Fintype.card μA) ^ 2 *
            ((invSqrtCard μB : ℂ) ^ 2 * Fintype.card μB) ^ 2 := by ring
      _ = 1 := by rw [hA, hB]; norm_num
  have hsub : ∀ (d : ℂ) (M : Matrix ((ιA' × εA) × (ιB' × εB)) (ιA × ιB) ℂ),
      (d • M).submatrix (outputRegroup ιA' ιB' εA εB) id =
        d • M.submatrix (outputRegroup ιA' ιB' εA εB) id := fun d M => rfl
  unfold FiniteClassicalProtocol.operationalChannel
  simp only [Fintype.sum_prod_type, branchAmplitude_teleport, hsub, channelOf_smul',
    Finset.sum_const, Finset.card_univ, ← Finset.smul_sum, smul_smul]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  push_cast
  rw [hc, one_smul]

/-- The teleported decomposition: each component tensored with `Φ_{μA × μB}`. -/
noncomputable def teleportResource [Nonempty μA] [Nonempty μB] {n : ℕ}
    (m : MixedResource ρA ρB n) : MixedResource ((μA × μB) × ρA) ((μA × μB) × ρB) n where
  weight := m.weight
  weight_nonneg := m.weight_nonneg
  weight_sum := m.weight_sum
  component k := prodResource (maxEntangled (μA × μB)) (m.component k)
  component_unit k := isUnitVector_prodResource isUnitVector_maxEntangled' (m.component_unit k)

omit [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] [DecidableEq εA]
  [DecidableEq εB] in
/-- **[note, `lem:teleport`] for mixed resources.** -/
theorem mixedOperationalChannel_teleport [Nonempty μA] [Nonempty μB]
    (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA' ιB' εA εB) {n : ℕ}
    (m : MixedResource ρA ρB n) :
    (teleport EA EB P).mixedOperationalChannel (teleportResource m) =
      P.mixedOperationalChannel m := by
  unfold FiniteClassicalProtocol.mixedOperationalChannel
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (teleport EA EB P).componentProtocol (teleportResource m) k =
      teleport EA EB (P.componentProtocol m k) := rfl
  rw [h, operationalChannel_teleport]
  rfl

end Teleport

section KyFan

variable {a b m n : Type} [Fintype a] [Fintype b] [Fintype m] [Fintype n] [DecidableEq a]
  [DecidableEq b] [DecidableEq m] [DecidableEq n]

omit [DecidableEq a] [DecidableEq b] [DecidableEq m] [DecidableEq n] in
theorem frobInner_kronecker (A A' : Matrix a b ℂ) (X B : Matrix m n ℂ) :
    frobInner (A ⊗ₖ X) (A' ⊗ₖ B) = frobInner A A' * frobInner X B := by
  unfold frobInner
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro l _
  simp only [kronecker_apply, star_mul']
  ring

omit [DecidableEq a] [DecidableEq b] [DecidableEq m] [DecidableEq n] in
theorem norm_kronecker_eq_one {A : Matrix a b ℂ} {X : Matrix m n ℂ} (hA : ‖A‖ = 1)
    (hX : ‖X‖ = 1) : ‖A ⊗ₖ X‖ = 1 := by
  have h := frobInner_kronecker A A X X
  rw [frobInner_self_eq_norm_sq, frobInner_self_eq_norm_sq, frobInner_self_eq_norm_sq, hA, hX]
    at h
  have h2 : ((‖A ⊗ₖ X‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by rw [h]; push_cast; ring
  have h' : ‖A ⊗ₖ X‖ ^ 2 = 1 := by exact_mod_cast h2
  nlinarith [norm_nonneg (A ⊗ₖ X)]

theorem topWeightMass_mono {ι : Type*} [Fintype ι] (w : ι → ℝ) {K K' : ℕ} (h : K ≤ K') :
    topWeightMass K w ≤ topWeightMass K' w := by
  obtain ⟨S, hS, hsum⟩ := exists_topWeightMass_support K w
  rw [hsum]
  exact sum_le_topWeightMass w (hS.trans h)

omit [DecidableEq n] in
theorem schmidtMass_mono (M : Matrix m n ℂ) {K K' : ℕ} (h : K ≤ K') :
    schmidtMass K M ≤ schmidtMass K' M :=
  topWeightMass_mono _ h

/-- **Ky Fan sums under an entangled ancilla**: for a unit-norm `A` of rank
`r`, `Λ_ℓ(B) ≤ Λ_{rℓ}(A ⊗ B)`. -/
theorem schmidtMass_le_kronecker {A : Matrix a b ℂ} (hA : ‖A‖ = 1) (B : Matrix m n ℂ)
    (ℓ : ℕ) : schmidtMass ℓ B ≤ schmidtMass (A.rank * ℓ) (A ⊗ₖ B) := by
  rcases (schmidtMass_nonneg ℓ B).eq_or_lt with h0 | hpos
  · rw [← h0]; exact schmidtMass_nonneg _ _
  obtain ⟨X, hX, hXr, hXi⟩ := exists_schmidt_truncation B ℓ hpos
  have hW : ‖A ⊗ₖ X‖ = 1 := norm_kronecker_eq_one hA hX
  have hWr : (A ⊗ₖ X).rank ≤ A.rank * ℓ :=
    (rank_kronecker_le A X).trans (Nat.mul_le_mul_left _ hXr)
  have h := norm_frobInner_le_mul_sqrt_schmidtMass (A ⊗ₖ B) (A ⊗ₖ X) hWr
  rw [frobInner_kronecker, frobInner_self_eq_norm_sq, hA, hXi, hW, one_mul] at h
  have h2 : Real.sqrt (schmidtMass ℓ B) ≤ Real.sqrt (schmidtMass (A.rank * ℓ) (A ⊗ₖ B)) := by
    simpa [Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _)] using h
  exact (Real.sqrt_le_sqrt_iff (schmidtMass_nonneg _ _)).mp h2

end KyFan

section CyclicQuantum

variable {n : ℕ} {ρA ρB κA κB μA μB σA σB ηA ηB εA εB : Type}
  [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB] [Fintype μA] [Fintype μB]
  [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB] [Fintype εA] [Fintype εB]
  [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA] [DecidableEq κB] [DecidableEq μA]
  [DecidableEq μB] [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB]
  [DecidableEq εA] [DecidableEq εB] [Nonempty μA] [Nonempty μB]
  (P : FiniteClassicalProtocol (Fin 2) (Fin (2 ^ n)) ρA ρB κA κB μA μB σA σB ηA ηB
    (Fin 2) (Fin (2 ^ n)) εA εB)

omit [Nonempty μA] [Nonempty μB] [Fintype μA] [Fintype μB] in
/-- A maximally entangled ancilla of dimension `D ≤ 2^M` shifts Ky Fan sums by
`M` dyadic levels. -/
theorem schmidtMass_le_prodResource_maxEntangled {G : Type} [Fintype G] [DecidableEq G]
    [Nonempty G] {M : ℕ} (hG : Fintype.card G ≤ 2 ^ M) (η : ρA × ρB → ℂ) (ℓ : ℕ) :
    schmidtMass ℓ (resourceMatrix η) ≤
      schmidtMass (2 ^ M * ℓ) (resourceMatrix (prodResource (maxEntangled G) η)) := by
  rw [resourceMatrix_prodResource]
  have hA : ‖resourceMatrix (maxEntangled G)‖ = 1 :=
    (isUnitVector_iff_norm_resourceMatrix _).mp isUnitVector_maxEntangled'
  refine (schmidtMass_le_kronecker hA _ ℓ).trans (schmidtMass_mono _ ?_)
  exact Nat.mul_le_mul_right _ ((rank_le_card_width _).trans hG)

end CyclicQuantum

end NLQC.Core
