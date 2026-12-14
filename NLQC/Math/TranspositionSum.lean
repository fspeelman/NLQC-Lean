module

public import Mathlib.Algebra.Group.End
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Transposition sums have integral spectra
-/

namespace NLQC.Math

open Matrix Equiv Finset

section CommonEigenvector

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Common eigenvector of commuting matrices**: inside each eigenspace of `A`, a matrix `B`
commuting with `A` has an eigenvector. -/
theorem exists_common_eigenvector_of_commute {A B : Matrix n n ℂ} (hAB : Commute A B) {c : ℂ}
    {v : n → ℂ} (hv : v ≠ 0) (hAv : A *ᵥ v = c • v) :
    ∃ w : n → ℂ, w ≠ 0 ∧ A *ᵥ w = c • w ∧ ∃ e : ℂ, B *ᵥ w = e • w := by
  set V := Module.End.eigenspace (Matrix.toLin' A) c
  have hmaps : ∀ x ∈ V, Matrix.toLin' B x ∈ V := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hx ⊢
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hAB.eq, ← Matrix.mulVec_mulVec, hx,
      Matrix.mulVec_smul]
  have hvV : v ∈ V := by rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; exact hAv
  have : Nontrivial V := ⟨⟨⟨v, hvV⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  obtain ⟨e, he⟩ := Module.End.exists_eigenvalue ((Matrix.toLin' B).restrict hmaps)
  obtain ⟨w, hw⟩ := he.exists_hasEigenvector
  have hw0 : (w : n → ℂ) ≠ 0 := fun h => hw.2 (Subtype.ext h)
  refine ⟨w.1, hw0, ?_, e, ?_⟩
  · have := w.2
    rwa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at this
  · have := congrArg Subtype.val hw.apply_eq_smul
    simpa [LinearMap.restrict_apply, Matrix.toLin'_apply] using this

omit [Fintype n] [DecidableEq n] in
/-- A nonzero vector determines the scalar: `c • v = e • v` and `v ≠ 0` give `c = e`. -/
theorem eq_of_smul_eq_smul_of_ne_zero {c e : ℂ} {v : n → ℂ} (hv : v ≠ 0) (h : c • v = e • v) :
    c = e := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact mul_right_cancel₀ hi this

end CommonEigenvector

section JucysMurphy

variable {r : ℕ} {n : Type*} [Fintype n] [DecidableEq n] (ρ : Perm (Fin r) →* Matrix n n ℂ)

/-- **The Jucys–Murphy element** `X_k = ∑_{a<k} ρ(a k)`. -/
noncomputable def jucysMurphy (k : Fin r) : Matrix n n ℂ :=
  ∑ a ∈ univ.filter (· < k), ρ (swap a k)

/-- **The transposition sum** `K = ∑_{a<b} ρ(a b) = ∑_k X_k`. -/
noncomputable def transpositionSum : Matrix n n ℂ :=
  ∑ k, jucysMurphy ρ k

theorem map_swap_mul_self (a b : Fin r) : ρ (swap a b) * ρ (swap a b) = 1 := by
  rw [← map_mul, swap_mul_self, map_one]

/-- `ρ(τ)` commutes with `M` if `τ` is an involution with `ρ τ M ρ τ = M`. -/
theorem commute_of_conj_eq {M : Matrix n n ℂ} {τ : Perm (Fin r)} (hτ : τ * τ = 1)
    (h : ρ τ * M * ρ τ = M) : Commute M (ρ τ) := by
  have h1 : ρ τ * ρ τ = 1 := by rw [← map_mul, hτ, map_one]
  calc M * ρ τ = ρ τ * M * ρ τ * ρ τ := by rw [h]
    _ = ρ τ * M := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

/-- `X_j` commutes with `ρ(a b)` for `a, b < j`. -/
theorem commute_jucysMurphy_swap {a b j : Fin r} (ha : a < j) (hb : b < j) :
    Commute (jucysMurphy ρ j) (ρ (swap a b)) := by
  refine commute_of_conj_eq ρ (swap_mul_self a b) ?_
  have hτj : swap a b j = j := swap_apply_of_ne_of_ne (ne_of_gt ha) (ne_of_gt hb)
  simp only [jucysMurphy, Finset.mul_sum, Finset.sum_mul, ← map_mul]
  refine Finset.sum_equiv (swap a b) (fun x => ?_) (fun x _ => ?_)
  · simp only [mem_filter, mem_univ, true_and]
    rw [swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact ⟨fun _ => hb, fun _ => ha⟩
    · subst h2; exact ⟨fun _ => ha, fun _ => hb⟩
    · exact Iff.rfl
  · congr 1
    have := swap_apply_apply (swap a b) x j
    rw [hτj, swap_inv] at this
    exact this.symm

/-- `X_j` commutes with every Jucys–Murphy element `X_k`, `k < j`. -/
theorem commute_jucysMurphy_jucysMurphy {j k : Fin r} (hkj : k < j) :
    Commute (jucysMurphy ρ j) (jucysMurphy ρ k) :=
  Commute.sum_right _ _ _ fun _ ha =>
    commute_jucysMurphy_swap ρ (lt_trans (mem_filter.1 ha).2 hkj) hkj

theorem jucysMurphy_of_val_eq_zero {k : Fin r} (hk : (k : ℕ) = 0) : jucysMurphy ρ k = 0 := by
  refine Finset.sum_eq_zero fun a ha => absurd (mem_filter.1 ha).2 ?_
  rw [Fin.lt_def, hk]; exact Nat.not_lt_zero _

/-- The swap relation `(a k)(k k') = (k k')(a k')` for distinct `a, k, k'`. -/
theorem swap_mul_swap_eq_of_ne {a k k' : Fin r} (hak : a ≠ k) (hak' : a ≠ k') :
    swap a k * swap k k' = swap k k' * swap a k' := by
  have h := swap_apply_apply (swap k k') a k'
  rw [swap_apply_of_ne_of_ne hak hak', swap_apply_right, swap_inv] at h
  rw [h, mul_assoc _ (swap k k'), swap_mul_self, mul_one]

/-- **The Jucys–Murphy relation**: `X_k s + 1 = s X_{k+1}` for `s = ρ(k, k+1)`. -/
theorem jucysMurphy_mul_swap_add_one {k k' : Fin r} (hk : (k' : ℕ) = k + 1) :
    jucysMurphy ρ k * ρ (swap k k') + 1 = ρ (swap k k') * jucysMurphy ρ k' := by
  have hfil : (univ.filter (· < k') : Finset (Fin r)) = insert k (univ.filter (· < k)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff]
    omega
  have hk_notin : k ∉ (univ.filter (· < k) : Finset (Fin r)) := by simp
  rw [jucysMurphy, jucysMurphy, hfil, Finset.sum_insert hk_notin, Matrix.mul_add,
    map_swap_mul_self, Finset.sum_mul, Finset.mul_sum, add_comm _ (1 : Matrix n n ℂ)]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  have hak : a < k := (mem_filter.1 ha).2
  rw [← map_mul, ← map_mul, swap_mul_swap_eq_of_ne (ne_of_lt hak)
    (ne_of_lt (lt_of_lt_of_le hak (by rw [Fin.le_def]; omega)))]

/-- **Eigenvalue step**: if `v ≠ 0` has `X_k v = a v` and `X_{k+1} v = b v`, then `b` is an
eigenvalue of `X_k` or `b = a ± 1`. -/
theorem jucysMurphy_eigen_step {k k' : Fin r} (hk : (k' : ℕ) = k + 1) {v : n → ℂ} (hv : v ≠ 0)
    {a b : ℂ} (ha : jucysMurphy ρ k *ᵥ v = a • v) (hb : jucysMurphy ρ k' *ᵥ v = b • v) :
    (∃ w : n → ℂ, w ≠ 0 ∧ jucysMurphy ρ k *ᵥ w = b • w) ∨ b = a + 1 ∨ b = a - 1 := by
  set s := ρ (swap k k')
  have hXs : jucysMurphy ρ k *ᵥ (s *ᵥ v) + v = b • (s *ᵥ v) := by
    have h' : (jucysMurphy ρ k * s + 1) *ᵥ v = (s * jucysMurphy ρ k') *ᵥ v := by
      rw [jucysMurphy_mul_swap_add_one ρ hk]
    rwa [add_mulVec, ← mulVec_mulVec, one_mulVec, ← mulVec_mulVec, hb, mulVec_smul] at h'
  have hss : s *ᵥ (s *ᵥ v) = v := by
    rw [mulVec_mulVec, map_swap_mul_self, one_mulVec]
  by_cases hab : a = b
  · exact Or.inl ⟨v, hv, hab ▸ ha⟩
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  set w := s *ᵥ v + (a - b)⁻¹ • v with hw
  have hXw : jucysMurphy ρ k *ᵥ w = b • w := by
    ext i
    have h1 := congrFun hXs i
    have h2 := congrFun ha i
    simp only [hw, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h2]
    have h1' : (jucysMurphy ρ k *ᵥ (s *ᵥ v)) i = b * (s *ᵥ v) i - v i := by
      rw [← h1]; ring
    rw [h1']
    field_simp
    ring
  by_cases hw0 : w = 0
  · right
    have hsv : s *ᵥ v = (-(a - b)⁻¹) • v := by
      rw [hw, add_eq_zero_iff_eq_neg] at hw0
      rw [hw0, neg_smul]
    have hsq : ((a - b)⁻¹ * (a - b)⁻¹) • v = (1 : ℂ) • v := by
      have := hss
      rw [hsv, mulVec_smul, hsv, smul_smul] at this
      rw [one_smul, ← this]
      congr 1
      ring
    have h1 := eq_of_smul_eq_smul_of_ne_zero hv hsq
    have h2 : (a - b) * (a - b) = 1 := by
      have := congrArg (fun x => x * ((a - b) * (a - b))) h1
      rw [one_mul] at this
      rw [← this]
      field_simp
    have h3 : (a - b - 1) * (a - b + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h | h
    · right; linear_combination -h
    · left; linear_combination -h
  · exact Or.inl ⟨w, hw0, hXw⟩

theorem exists_int_of_jucysMurphy_mulVec_aux (m : ℕ) (hm : m < r) {v : n → ℂ} (hv : v ≠ 0)
    {c : ℂ} (hc : jucysMurphy ρ ⟨m, hm⟩ *ᵥ v = c • v) : ∃ z : ℤ, c = z ∧ |z| ≤ m := by
  induction m generalizing v c with
  | zero =>
    rw [jucysMurphy_of_val_eq_zero ρ rfl, zero_mulVec] at hc
    have h0 : c • v = (0 : ℂ) • v := by rw [zero_smul]; exact hc.symm
    exact ⟨0, by simpa using eq_of_smul_eq_smul_of_ne_zero hv h0, by simp⟩
  | succ m ih =>
    have hm' : m < r := by omega
    have hcomm : Commute (jucysMurphy ρ ⟨m + 1, hm⟩) (jucysMurphy ρ ⟨m, hm'⟩) :=
      commute_jucysMurphy_jucysMurphy ρ (by rw [Fin.lt_def]; simp)
    obtain ⟨w, hw0, hwc, a, hwa⟩ := exists_common_eigenvector_of_commute hcomm hv hc
    obtain ⟨za, rfl, hza⟩ := ih hm' hw0 hwa
    rcases jucysMurphy_eigen_step ρ (k := ⟨m, hm'⟩) (k' := ⟨m + 1, hm⟩) rfl hw0 hwa hwc with
      ⟨u, hu0, hu⟩ | h | h
    · obtain ⟨z, rfl, hz⟩ := ih hm' hu0 hu
      exact ⟨z, rfl, by push_cast; omega⟩
    · refine ⟨za + 1, by rw [h]; push_cast; ring, ?_⟩
      rw [abs_le] at hza ⊢
      push_cast
      constructor <;> omega
    · refine ⟨za - 1, by rw [h]; push_cast; ring, ?_⟩
      rw [abs_le] at hza ⊢
      push_cast
      constructor <;> omega

/-- **Integral spectra of the Jucys–Murphy elements**: every eigenvalue of `X_k` is an integer
`z` with `|z| ≤ k`. -/
theorem exists_int_of_jucysMurphy_mulVec (k : Fin r) {v : n → ℂ} (hv : v ≠ 0) {c : ℂ}
    (hc : jucysMurphy ρ k *ᵥ v = c • v) : ∃ z : ℤ, c = z ∧ |z| ≤ (k : ℕ) :=
  exists_int_of_jucysMurphy_mulVec_aux ρ k.1 k.2 hv hc

/-- The partial sums `∑_{k<m} X_k`. -/
noncomputable def jucysMurphyPartial (m : ℕ) : Matrix n n ℂ :=
  ∑ k ∈ univ.filter (fun k : Fin r => (k : ℕ) < m), jucysMurphy ρ k

theorem commute_jucysMurphyPartial (j : Fin r) :
    Commute (jucysMurphyPartial ρ j) (jucysMurphy ρ j) :=
  Commute.sum_left _ _ _ fun k hk =>
    (commute_jucysMurphy_jucysMurphy ρ (by
      rw [Fin.lt_def]; exact (mem_filter.1 hk).2)).symm

theorem jucysMurphyPartial_succ {m : ℕ} (hm : m < r) :
    jucysMurphyPartial ρ (m + 1) = jucysMurphyPartial ρ m + jucysMurphy ρ ⟨m, hm⟩ := by
  have hfil : univ.filter (fun k : Fin r => (k : ℕ) < m + 1) =
      insert ⟨m, hm⟩ (univ.filter (fun k : Fin r => (k : ℕ) < m)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [jucysMurphyPartial, hfil, Finset.sum_insert (by simp), add_comm]
  rfl

theorem jucysMurphyPartial_of_le {m : ℕ} (hm : r ≤ m) :
    jucysMurphyPartial ρ m = transpositionSum ρ := by
  rw [jucysMurphyPartial, transpositionSum]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, iff_true]
  omega

theorem exists_int_of_jucysMurphyPartial_mulVec (m : ℕ) {v : n → ℂ} (hv : v ≠ 0) {c : ℂ}
    (hc : jucysMurphyPartial ρ m *ᵥ v = c • v) :
    ∃ z : ℤ, c = z ∧ 2 * |z| ≤ (min m r : ℕ) * ((min m r : ℕ) - 1 : ℤ) := by
  induction m generalizing v c with
  | zero =>
    refine ⟨0, ?_, by simp⟩
    have h0 : jucysMurphyPartial ρ 0 = (0 : Matrix n n ℂ) := by
      refine Finset.sum_eq_zero fun k hk => absurd (mem_filter.1 hk).2 (Nat.not_lt_zero _)
    rw [h0, zero_mulVec] at hc
    have h0' : c • v = (0 : ℂ) • v := by rw [zero_smul]; exact hc.symm
    simpa using eq_of_smul_eq_smul_of_ne_zero hv h0'
  | succ m ih =>
    by_cases hm : m < r
    · set j : Fin r := ⟨m, hm⟩
      rw [jucysMurphyPartial_succ ρ hm] at hc
      have hcomm : Commute (jucysMurphyPartial ρ m + jucysMurphy ρ j) (jucysMurphy ρ j) :=
        (commute_jucysMurphyPartial ρ j).add_left (Commute.refl _)
      obtain ⟨w, hw0, hwc, e, hwe⟩ := exists_common_eigenvector_of_commute hcomm hv hc
      have hP : jucysMurphyPartial ρ m *ᵥ w = (c - e) • w := by
        rw [add_mulVec, hwe] at hwc
        rw [sub_smul, ← hwc, add_sub_cancel_right]
      obtain ⟨z, hz, hzb⟩ := ih hw0 hP
      obtain ⟨y, rfl, hyb⟩ := exists_int_of_jucysMurphy_mulVec ρ j hw0 hwe
      refine ⟨z + y, by push_cast; linear_combination hz, ?_⟩
      have h1 : min m r = m := min_eq_left hm.le
      have h2 : min (m + 1) r = m + 1 := min_eq_left hm
      rw [h1] at hzb
      rw [h2]
      simp only [j] at hyb
      push_cast at hzb hyb ⊢
      have := abs_add_le z y
      nlinarith [abs_nonneg z, abs_nonneg y]
    · rw [jucysMurphyPartial_of_le ρ (by omega)] at hc
      rw [← jucysMurphyPartial_of_le ρ (m := m) (by omega)] at hc
      obtain ⟨z, hz, hzb⟩ := ih hv hc
      refine ⟨z, hz, ?_⟩
      rwa [min_eq_right (by omega : r ≤ m + 1), ← min_eq_right (by omega : r ≤ m)]

/-- **Integral spectrum of a transposition sum**: every eigenvalue of
`K = ∑_{a<b} ρ(a b)` is an integer `z` with `2|z| ≤ r(r-1)`, i.e. `|z| ≤ (r choose 2)`. -/
theorem exists_int_of_transpositionSum_mulVec {v : n → ℂ} (hv : v ≠ 0) {c : ℂ}
    (hc : transpositionSum ρ *ᵥ v = c • v) :
    ∃ z : ℤ, c = z ∧ 2 * |z| ≤ (r : ℤ) * (r - 1) := by
  rw [← jucysMurphyPartial_of_le ρ le_rfl] at hc
  obtain ⟨z, hz, hb⟩ := exists_int_of_jucysMurphyPartial_mulVec ρ r hv hc
  refine ⟨z, hz, ?_⟩
  simpa using hb

/-- The transposition sum over ordered pairs is twice `K`. -/
theorem sum_offDiag_swap :
    ∑ a, ∑ b, (if a ≠ b then ρ (swap a b) else 0) = (2 : ℂ) • transpositionSum ρ := by
  have hsplit : ∀ a b : Fin r, (if a ≠ b then ρ (swap a b) else 0) =
      (if a < b then ρ (swap a b) else 0) + (if b < a then ρ (swap b a) else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · simp [h]
    · simp [h, ne_of_gt h, not_lt_of_gt h, swap_comm]
  simp only [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if b < a then ρ (swap b a) else 0), two_smul]
  simp only [transpositionSum, jucysMurphy, Finset.sum_filter]
  rw [Finset.sum_comm]

/-- **The transposition sum is central**: it commutes with every `ρ σ`. -/
theorem commute_transpositionSum (σ : Perm (Fin r)) :
    Commute (transpositionSum ρ) (ρ σ) := by
  have hQ : ρ σ * (∑ a, ∑ b, (if a ≠ b then ρ (swap a b) else 0)) * ρ σ⁻¹ =
      ∑ a, ∑ b, (if a ≠ b then ρ (swap a b) else 0) := by
    have hre : ∀ F : Fin r → Fin r → Matrix n n ℂ,
        ∑ a, ∑ b, F a b = ∑ a, ∑ b, F (σ a) (σ b) := fun F => by
      rw [← Equiv.sum_comp σ]
      exact Finset.sum_congr rfl fun a _ => (Equiv.sum_comp σ _).symm
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_).trans (hre _).symm
    simp only [σ.injective.ne_iff]
    split_ifs
    · rw [← map_mul, ← map_mul, swap_apply_apply]
    · simp
  rw [sum_offDiag_swap] at hQ
  have h1 : ρ σ * ρ σ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : ρ σ⁻¹ * ρ σ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hK : ρ σ * transpositionSum ρ * ρ σ⁻¹ = transpositionSum ρ := by
    have := congrArg (fun M => (1 / 2 : ℂ) • M) hQ
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at this
    norm_num at this
    exact this
  calc transpositionSum ρ * ρ σ = ρ σ * transpositionSum ρ * ρ σ⁻¹ * ρ σ := by rw [hK]
    _ = ρ σ * transpositionSum ρ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]

/-- If every `ρ σ` has adjoint `ρ σ⁻¹`, the transposition sum is Hermitian. -/
theorem transpositionSum_isHermitian (hρ : ∀ σ, (ρ σ)ᴴ = ρ σ⁻¹) :
    Matrix.IsHermitian (transpositionSum ρ) := by
  unfold transpositionSum jucysMurphy IsHermitian
  simp only [conjTranspose_sum, hρ, swap_inv]

end JucysMurphy

section TensorPerm

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- **The permutation representation on tensor factors**: `ρ(σ)|z⟩ = |z ∘ σ⁻¹⟩`, i.e.
`(ρ(σ) v)(z) = v(z ∘ σ)`. -/
def tensorPerm : Perm ι →* Matrix (ι → α) (ι → α) ℂ where
  toFun σ := of fun z w => if w = z ∘ σ then 1 else 0
  map_one' := by
    ext z w
    simp [Matrix.one_apply, eq_comm]
  map_mul' σ τ := by
    ext z w
    simp only [of_apply, Matrix.mul_apply, Perm.coe_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', mem_univ, ite_true]
    rfl

theorem tensorPerm_apply (σ : Perm ι) (z w : ι → α) :
    tensorPerm σ z w = if w = z ∘ σ then 1 else 0 := rfl

theorem tensorPerm_mul_apply {κ : Type*} (σ : Perm ι) (A : Matrix (ι → α) κ ℂ) (z : ι → α)
    (c : κ) : ((tensorPerm σ : Matrix (ι → α) (ι → α) ℂ) * A) z c = A (z ∘ σ) c := by
  simp [tensorPerm_apply, Matrix.mul_apply]

theorem conjTranspose_tensorPerm (σ : Perm ι) :
    (tensorPerm σ : Matrix (ι → α) (ι → α) ℂ)ᴴ = tensorPerm σ⁻¹ := by
  ext z w
  simp only [conjTranspose_apply, tensorPerm_apply]
  have : (z = w ∘ σ) ↔ (w = z ∘ ⇑σ⁻¹) := by
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  by_cases h : z = w ∘ σ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true (this.1 h))]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (this.2 h'))]; simp

end TensorPerm

end NLQC.Math
