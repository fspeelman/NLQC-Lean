module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# The antisymmetric encoding of a qudit
-/

namespace NLQC.Math

open Matrix Equiv Finset Function

section LeviCivita

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix with columns `e_{f k}`. -/
def basisColMatrix (f : n → n) : Matrix n n ℂ := of fun a k => if f k = a then 1 else 0

/-- **The Levi-Civita symbol** `ε(f) = det [e_{f k}]ₖ`: `sign σ` for a permutation, else `0`. -/
noncomputable def leviCivita (f : n → n) : ℂ := (basisColMatrix f).det

theorem leviCivita_comp_perm (f : n → n) (σ : Perm n) :
    leviCivita (f ∘ σ) = Perm.sign σ * leviCivita f := by
  rw [leviCivita, leviCivita, ← det_permute']
  rfl

theorem leviCivita_eq_zero_of_not_injective {f : n → n} (h : ¬ Injective f) :
    leviCivita f = 0 := by
  simp only [Injective, not_forall] at h
  obtain ⟨i, j, hij, hne⟩ := h
  exact det_zero_of_column_eq hne fun k => by simp [basisColMatrix, hij]

theorem leviCivita_perm (σ : Perm n) : leviCivita σ = Perm.sign σ := by
  have : basisColMatrix σ = (σ.permMatrix ℂ)ᵀ := by
    ext a k
    simp [basisColMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  rw [leviCivita, this, det_transpose, det_permutation]

theorem leviCivita_mul_self_of_injective {f : n → n} (h : Injective f) :
    leviCivita f * leviCivita f = 1 := by
  have := leviCivita_perm (Equiv.ofBijective f (Finite.injective_iff_bijective.mp h))
  rw [coe_ofBijective] at this
  rw [this, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

theorem star_leviCivita (f : n → n) : star (leviCivita f) = leviCivita f := by
  by_cases h : Injective f
  · have := leviCivita_perm (Equiv.ofBijective f (Finite.injective_iff_bijective.mp h))
    rw [coe_ofBijective] at this
    rw [this]
    simp
  · rw [leviCivita_eq_zero_of_not_injective h, star_zero]

/-- Replacing the `k`-th label by `u` gives an adjugate entry. -/
theorem leviCivita_update (f : n → n) (k u : n) :
    leviCivita (update f k u) = adjugate (basisColMatrix f) k u := by
  have : basisColMatrix (update f k u) = updateCol (basisColMatrix f) k (Pi.single u 1) := by
    ext a l
    by_cases hl : l = k
    · subst hl; simp [basisColMatrix, Pi.single_apply, eq_comm]
    · simp [basisColMatrix, hl]
  rw [leviCivita, this, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one]
  rfl

/-- **Derivation identity**: `∑ₖ [f k = v] ε(f with k ↦ u) = [u = v] ε(f)`, from
`M adj M = det M · 1`. -/
theorem sum_leviCivita_update (f : n → n) (u v : n) :
    ∑ k, (if f k = v then leviCivita (update f k u) else 0) =
      if u = v then leviCivita f else 0 := by
  have h := congrFun (congrFun (mul_adjugate (basisColMatrix f)) v) u
  rw [Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply] at h
  simp only [leviCivita_update]
  calc ∑ k, (if f k = v then adjugate (basisColMatrix f) k u else 0) =
        ∑ k, basisColMatrix f v k * adjugate (basisColMatrix f) k u :=
        Finset.sum_congr rfl fun k _ => by simp [basisColMatrix]
    _ = if u = v then leviCivita f else 0 := by
        rw [h]
        by_cases huv : u = v
        · subst huv; simp [leviCivita]
        · simp [huv, Ne.symm huv]

end LeviCivita

section Encoding

variable {m : ℕ}

/-- The unnormalized encoding `⟨x|Ẽ|j⟩ = ε(j, x)`. -/
noncomputable def antisymEncodeRaw (m : ℕ) : Matrix (Fin m → Fin (m + 1)) (Fin (m + 1)) ℂ :=
  of fun x j => leviCivita (Fin.cons j x : Fin (m + 1) → Fin (m + 1))

/-- **The antisymmetric encoding** `⟨x|E|j⟩ = ε(j, x)/√(m!)` ([AN, Eq. (`encode`)]). -/
noncomputable def antisymEncode (m : ℕ) : Matrix (Fin m → Fin (m + 1)) (Fin (m + 1)) ℂ :=
  (((√(m.factorial : ℝ))⁻¹ : ℝ) : ℂ) • antisymEncodeRaw m

theorem antisymEncode_apply (x : Fin m → Fin (m + 1)) (j : Fin (m + 1)) :
    antisymEncode m x j =
      (((√(m.factorial : ℝ))⁻¹ : ℝ) : ℂ) * leviCivita (Fin.cons j x : Fin (m + 1) → Fin (m + 1)) :=
  rfl

theorem leviCivita_cons_mul_leviCivita_cons (i j : Fin (m + 1)) (x : Fin m → Fin (m + 1)) :
    leviCivita (Fin.cons i x : Fin (m + 1) → Fin (m + 1)) *
        leviCivita (Fin.cons j x : Fin (m + 1) → Fin (m + 1)) =
      if i = j ∧ Injective (Fin.cons i x : Fin (m + 1) → Fin (m + 1)) then 1 else 0 := by
  by_cases hinj : Injective (Fin.cons i x : Fin (m + 1) → Fin (m + 1))
  · by_cases hij : i = j
    · subst hij
      rw [leviCivita_mul_self_of_injective hinj]
      simp [hinj]
    · have hsurj := (Finite.injective_iff_bijective.mp hinj).2 j
      obtain ⟨k, hk⟩ := hsurj
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact hij (by simpa using hk)
      obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.mpr hk0
      have hnot : ¬ Injective (Fin.cons j x : Fin (m + 1) → Fin (m + 1)) := by
        intro h
        have : (Fin.cons j x : Fin (m + 1) → Fin (m + 1)) 0 =
            (Fin.cons j x : Fin (m + 1) → Fin (m + 1)) t.succ := by
          simp only [Fin.cons_zero, Fin.cons_succ]
          simpa using hk.symm
        exact Fin.succ_ne_zero t (h this).symm
      rw [leviCivita_eq_zero_of_not_injective hnot, mul_zero]
      simp [hij]
  · rw [leviCivita_eq_zero_of_not_injective hinj, zero_mul]
    simp [hinj]

theorem cons_tail_eq_of_apply_zero {i : Fin (m + 1)} (σ : Perm (Fin (m + 1))) (h : σ 0 = i) :
    (Fin.cons i (Fin.tail σ) : Fin (m + 1) → Fin (m + 1)) = σ := by
  rw [← h]; exact Fin.cons_self_tail _

/-- The permutations with `σ 0 = i` correspond to the `x` with `(i, x)` injective. -/
noncomputable def permFixZeroEquiv (i : Fin (m + 1)) :
    {σ : Perm (Fin (m + 1)) // σ 0 = i} ≃
      {x : Fin m → Fin (m + 1) // Injective (Fin.cons i x : Fin (m + 1) → Fin (m + 1))} where
  toFun σ := ⟨Fin.tail σ.1, by rw [cons_tail_eq_of_apply_zero σ.1 σ.2]; exact σ.1.injective⟩
  invFun x := ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp x.2), by simp⟩
  left_inv σ := Subtype.ext (Equiv.ext fun k => by
    simp only [coe_ofBijective]
    exact congrFun (cons_tail_eq_of_apply_zero σ.1 σ.2) k)
  right_inv x := by
    apply Subtype.ext
    funext t
    simp [Fin.tail]

theorem decomposeFin_fst (σ : Perm (Fin (m + 1))) : (Perm.decomposeFin σ).1 = σ 0 := by
  have := Perm.decomposeFin_symm_apply_zero (Perm.decomposeFin σ).1 (Perm.decomposeFin σ).2
  rw [Prod.mk.eta, Equiv.symm_apply_apply] at this
  exact this.symm

theorem card_injective_cons (i : Fin (m + 1)) :
    Fintype.card {x : Fin m → Fin (m + 1) //
      Injective (Fin.cons i x : Fin (m + 1) → Fin (m + 1))} = m.factorial := by
  rw [← Fintype.card_congr (permFixZeroEquiv i)]
  have e1 : {σ : Perm (Fin (m + 1)) // σ 0 = i} ≃
      {p : Fin (m + 1) × Perm (Fin m) // p.1 = i} :=
    Perm.decomposeFin.subtypeEquiv fun σ => by rw [decomposeFin_fst]
  have e2 : {p : Fin (m + 1) × Perm (Fin m) // p.1 = i} ≃ Perm (Fin m) :=
    { toFun := fun p => p.1.2
      invFun := fun τ => ⟨(i, τ), rfl⟩
      left_inv := fun ⟨⟨a, b⟩, h⟩ => by subst h; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_perm, Fintype.card_fin]

theorem sum_leviCivita_cons_mul (i j : Fin (m + 1)) :
    ∑ x : Fin m → Fin (m + 1), leviCivita (Fin.cons i x : Fin (m + 1) → Fin (m + 1)) *
        leviCivita (Fin.cons j x : Fin (m + 1) → Fin (m + 1)) =
      if i = j then (m.factorial : ℂ) else 0 := by
  simp only [leviCivita_cons_mul_leviCivita_cons]
  by_cases hij : i = j
  · simp only [hij, true_and, ite_true]
    rw [Finset.sum_boole, ← card_injective_cons j, Fintype.card_subtype]
  · simp [hij]

/-- **Orthonormality** ([AN, Section 3.1]): `E† E = 1`. -/
theorem conjTranspose_antisymEncode_mul_self :
    (antisymEncode m)ᴴ * antisymEncode m = 1 := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, antisymEncode_apply, star_mul', star_leviCivita,
    Complex.star_def, Complex.conj_ofReal]
  have : ∀ x : Fin m → Fin (m + 1),
      (((√(m.factorial : ℝ))⁻¹ : ℝ) : ℂ) * leviCivita (Fin.cons i x : Fin (m + 1) → Fin (m + 1)) *
        ((((√(m.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
          leviCivita (Fin.cons j x : Fin (m + 1) → Fin (m + 1))) =
      ((m.factorial : ℂ))⁻¹ * (leviCivita (Fin.cons i x : Fin (m + 1) → Fin (m + 1)) *
        leviCivita (Fin.cons j x : Fin (m + 1) → Fin (m + 1))) := fun x => by
    have hs : (((√(m.factorial : ℝ))⁻¹ : ℝ) : ℂ) * (((√(m.factorial : ℝ))⁻¹ : ℝ) : ℂ) =
        ((m.factorial : ℂ))⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hf.le]
      push_cast; rfl
    rw [← hs]; ring
  simp only [this, ← Finset.mul_sum, sum_leviCivita_cons_mul, Matrix.one_apply]
  have hf' : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  split_ifs <;> simp [hf']

/-- Relabelling the tensor factors by `swap s t` negates the encoding. -/
theorem antisymEncode_comp_swap (x : Fin m → Fin (m + 1)) {s t : Fin m} (hst : s ≠ t)
    (j : Fin (m + 1)) : antisymEncode m (x ∘ swap s t) j = -antisymEncode m x j := by
  have hc : (Fin.cons j (x ∘ swap s t) : Fin (m + 1) → Fin (m + 1)) =
      (Fin.cons j x : Fin (m + 1) → Fin (m + 1)) ∘ swap s.succ t.succ := by
    funext k
    refine Fin.cases ?_ (fun l => ?_) k
    · simp [swap_apply_of_ne_of_ne (Fin.succ_ne_zero s).symm (Fin.succ_ne_zero t).symm]
    · simp only [Fin.cons_succ, Function.comp_apply]
      rw [swap_apply_def, swap_apply_def]
      by_cases h1 : l = s
      · subst h1; simp
      · by_cases h2 : l = t
        · subst h2; simp [h1]
        · simp [h1, h2, Fin.succ_inj]
  rw [antisymEncode_apply, antisymEncode_apply, hc, leviCivita_comp_perm,
    Perm.sign_swap (fun h => hst (Fin.succ_injective _ h))]
  simp

/-- **Entry form of [AN, Fact `fact:antisymmetric-operator-identity`]** for `X = |u⟩⟨v|`:
`∑ₜ [xₜ = v] ⟨x[t ↦ u]|E|j⟩ = [u = v] ⟨x|E|j⟩ - [j = v] ⟨x|E|u⟩`. -/
theorem sum_antisymEncode_update (x : Fin m → Fin (m + 1)) (u v j : Fin (m + 1)) :
    ∑ t, (if x t = v then antisymEncode m (update x t u) j else 0) =
      (if u = v then antisymEncode m x j else 0) - (if j = v then antisymEncode m x u else 0) := by
  have h := sum_leviCivita_update (Fin.cons j x : Fin (m + 1) → Fin (m + 1)) u v
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update] at h
  have e : ∀ (p : Prop) [Decidable p] (a : ℂ),
      (if p then (((√(m.factorial : ℝ))⁻¹ : ℝ) : ℂ) * a else 0) =
        (((√(m.factorial : ℝ))⁻¹ : ℝ) : ℂ) * if p then a else 0 :=
    fun p _ a => by split_ifs <;> simp
  simp only [antisymEncode_apply, e, ← Finset.mul_sum, ← mul_sub]
  congr 1
  linear_combination h

end Encoding

section SiteSum

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- **The one-body operator** `∑ₜ X_{Cₜ}` on `(ι → α) → ℂ`. -/
def oneBodySiteSum (X : Matrix α α ℂ) : Matrix (ι → α) (ι → α) ℂ :=
  of fun z w => ∑ t, if ∀ s, s ≠ t → z s = w s then X (z t) (w t) else 0

theorem sum_ite_agree {M : Type*} [AddCommMonoid M] (z : ι → α) (t : ι) (g : (ι → α) → M) :
    ∑ w, (if ∀ s, s ≠ t → z s = w s then g w else 0) = ∑ b, g (update z t b) := by
  symm
  calc ∑ b, g (update z t b) = ∑ b, ∑ w, (if w = update z t b then g w else 0) := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ∑ w, ∑ b, (if w = update z t b then g w else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : ∀ s, s ≠ t → z s = w s
        · rw [ite_eq_left hw]
          have hwt : w = update z t (w t) := by
            funext s
            by_cases hs : s = t
            · subst hs; simp
            · simp [hs, hw s hs]
          rw [Finset.sum_eq_single (w t)]
          · rw [← hwt]; simp
          · intro b _ hb
            have : w ≠ update z t b := fun h => hb (by rw [h]; simp)
            simp [this]
          · simp
        · have : ∀ b, w ≠ update z t b := fun b h =>
            hw fun s hs => by rw [h, update_of_ne hs]
          simp [this, hw]

theorem oneBodySiteSum_mul_apply {κ : Type*} (X : Matrix α α ℂ) (A : Matrix (ι → α) κ ℂ)
    (z : ι → α) (c : κ) :
    ((oneBodySiteSum X : Matrix (ι → α) (ι → α) ℂ) * A) z c =
      ∑ t, ∑ b, X (z t) b * A (update z t b) c := by
  simp only [Matrix.mul_apply, oneBodySiteSum, of_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sum_ite_agree z t (fun w => X (z t) (w t) * A w c)]
  simp

end SiteSum

section Fact

variable {m : ℕ}

/-- **[AN, Fact `fact:antisymmetric-operator-identity`], intertwining form**:
`(∑ₜ X_{Cₜ}) E = E (Tr X · 1 - Xᵀ)`. -/
theorem oneBodySiteSum_mul_antisymEncode (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    oneBodySiteSum X * antisymEncode m = antisymEncode m * (trace X • 1 - Xᵀ) := by
  ext x j
  rw [oneBodySiteSum_mul_apply]
  have key : ∀ t b, X (x t) b * antisymEncode m (update x t b) j =
      ∑ v, if x t = v then X v b * antisymEncode m (update x t b) j else 0 := fun t b => by
    rw [Finset.sum_ite_eq]; simp
  have inner : ∀ b v, ∑ t, (if x t = v then X v b * antisymEncode m (update x t b) j else 0) =
      X v b * ((if b = v then antisymEncode m x j else 0) -
        (if j = v then antisymEncode m x b else 0)) := fun b v => by
    rw [← sum_antisymEncode_update, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  calc ∑ t, ∑ b, X (x t) b * antisymEncode m (update x t b) j
      = ∑ b, ∑ v, ∑ t, (if x t = v then X v b * antisymEncode m (update x t b) j else 0) := by
        simp only [key]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b, ∑ v, X v b * ((if b = v then antisymEncode m x j else 0) -
          (if j = v then antisymEncode m x b else 0)) := by simp only [inner]
    _ = trace X * antisymEncode m x j - ∑ b, X j b * antisymEncode m x b := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, trace, Matrix.diag_apply, Finset.sum_mul]
    _ = (antisymEncode m * (trace X • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - Xᵀ)) x j := by
        simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, transpose_apply,
          smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- **[AN, Fact `fact:antisymmetric-operator-identity`]**: `E† (∑ₜ X_{Cₜ}) E = Tr X · 1 - Xᵀ`. -/
theorem conjTranspose_antisymEncode_mul_oneBodySiteSum_mul
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    (antisymEncode m)ᴴ * oneBodySiteSum X * antisymEncode m = trace X • 1 - Xᵀ := by
  rw [Matrix.mul_assoc, oneBodySiteSum_mul_antisymEncode, ← Matrix.mul_assoc,
    conjTranspose_antisymEncode_mul_self, Matrix.one_mul]

end Fact

end NLQC.Math
