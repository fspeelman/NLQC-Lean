module

public import NLQC.Core.Localization.VaidmanStructure

@[expose] public section

/-!
# Elements of `V̄₁` have stabilizer shapes

Source: Pauwels et al., arXiv:2408.00831v2, `app:vaidman`.

If every `N† P N` (`P` a two-qubit Pauli operator) is monomial, each `P` maps every column
of `N` to a multiple of a column (`col_action`). By pigeonhole two distinct non-identity Paulis
have a column as a common eigenvector (`exists_eigen_pair`); anticommuting Paulis have no
common eigenvector, so they commute and the column is a multiple of their joint stabilizer
state (`exists_stab_of_eigen`). The Paulis permute the stabilizer states of a basis
transitively, so all columns lie in one stabilizer basis and `N` has one of the 360 shapes
(`exists_allShape`).
-/

namespace NLQC.Core

open Matrix NLQC.Math NLQC.Math.ZOmega VaidmanData
open scoped Kronecker

local notation "Q2" => Fin 2 × Fin 2

/-- The normalized stabilizer state `j` as a vector. -/
noncomputable def stabCv (j : ℕ) : Q2 → ℂ := fun r => stabC j r

/-- `√k_j` as a complex number. -/
noncomputable abbrev sk (j : ℕ) : ℂ := toC (sqrtClass (classOf j))

theorem sk_ne_zero (j : ℕ) : sk j ≠ 0 := sqrtClass_ne_zero _

theorem sk_mul_self {j : ℕ} (hj : j < 60) : sk j * sk j = (classOf j : ℂ) := by
  rcases (states_spec hj).2.1 with h | h | h <;> rw [sk, h]
  · simp [sqrtClass]
  · simp only [sqrtClass, show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte, toC_sqrtTwo]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  · simp only [sqrtClass, show (4 : ℕ) ≠ 1 by norm_num, show (4 : ℕ) ≠ 2 by norm_num, ↓reduceIte]
    simp [toC]; norm_num

theorem star_sk (j : ℕ) : star (sk j) = sk j := conj_sqrtClass _

theorem stabCv_eq (j : ℕ) : stabCv j = (sk j)⁻¹ • fun r => toC (stabVec j r) := by
  ext r; simp [stabCv, stabC, stabVec, div_eq_inv_mul]

theorem toC_dotQ (v w : Q2 → ZOmega) :
    toC (dotQ v w) = star (fun r => toC (v r)) ⬝ᵥ fun r => toC (w r) := by
  rw [dotQ, ← toCHom_apply, map_list_sum, List.map_map]
  simp only [dotProduct, Pi.star_apply, ← sum_allQ2]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp [toC_mul, toC_conj]

/-! ### Complex forms of the tables -/

theorem pauli_stab (p : Pauli2) {j : ℕ} (hj : j < 60) :
    pauliCpx p *ᵥ stabCv j = toC (muT p j) • stabCv (tauT p j) := by
  obtain ⟨h1, -, -, h4⟩ := action_spec p hj
  rw [stabCv_eq, stabCv_eq, mulVec_smul, pauliCpx_mulVec, sk, sk, h4, smul_comm]
  congr 1
  ext r; simp [h1 r, toC_mul]

theorem dot_stabCv {j : ℕ} (hj : j < 60) : star (stabCv j) ⬝ᵥ stabCv j = 1 := by
  have h := congrArg toC (states_spec hj).1
  rw [toC_dotQ, toC_natCast] at h
  rw [stabCv_eq, star_smul, dotProduct_smul, smul_dotProduct, h, star_inv₀, star_sk, smul_eq_mul,
    smul_eq_mul, ← sk_mul_self hj]
  field_simp [sk_ne_zero j]

theorem dot_stabCv_ne {j j' : ℕ} (hj : j < 60) (hj' : j' < 60) (hne : j ≠ j') :
    (star (stabCv j) ⬝ᵥ stabCv j') * star (star (stabCv j) ⬝ᵥ stabCv j') ≠ 1 := by
  have h := (states_spec hj).2.2.2.2.2 j' hj' hne
  intro heq
  apply h
  apply toC_injective
  rw [toC_mul, toC_conj, toC_dotQ, toC_natCast]
  rw [stabCv_eq, stabCv_eq, star_smul, dotProduct_smul, smul_dotProduct, star_inv₀, star_sk,
    smul_eq_mul, smul_eq_mul] at heq
  have hk := sk_mul_self hj
  have hk' := sk_mul_self hj'
  have h0 := sk_ne_zero j
  have h0' := sk_ne_zero j'
  rw [star_mul', star_mul', star_inv₀, star_inv₀, star_sk, star_sk] at heq
  push_cast
  rw [← hk, ← hk']
  field_simp at heq
  linear_combination heq

/-! ### Pauli algebra -/

theorem pauli_add_self : ∀ p : Pauli2, p + p = 0 := by decide

theorem pauliCpx_mul_self (p : Pauli2) : pauliCpx p * pauliCpx p = toC (sgn p p) • 1 := by
  rw [pauliCpx_mul, pauli_add_self, pauliCpx_zero]

theorem toC_sgn_ne_zero (p q : Pauli2) : toC (sgn p q) ≠ 0 := fun h => by
  have := toC_sgn_sq p q; rw [h, zero_mul] at this; exact zero_ne_one this

theorem eq_of_smul_eq_smul {n : Q2 → ℂ} (hn : n ≠ 0) {a b : ℂ} (h : a • n = b • n) : a = b :=
  smul_left_injective ℂ hn h

theorem mulVec_ne_zero_of_unitary {P : Matrix Q2 Q2 ℂ} (hP : P ∈ unitaryGroup Q2 ℂ)
    {n : Q2 → ℂ} (hn : n ≠ 0) : P *ᵥ n ≠ 0 := fun h => by
  apply hn
  have : star P *ᵥ (P *ᵥ n) = n := by
    rw [mulVec_mulVec, (mem_unitaryGroup_iff').mp hP, one_mulVec]
  rw [← this, h, mulVec_zero]

/-! ### Step 1: Paulis permute the columns -/

theorem col_action {N : Matrix Q2 Q2 ℂ} (hN : N ∈ vbar pauliBasis 1) (p : Pauli2) (c : Q2) :
    ∃ c' : Q2, ∃ α : ℂ, ‖α‖ = 1 ∧ pauliCpx p *ᵥ colOf N c = α • colOf N c' := by
  have hm : IsMonomialUnitary (star N * pauliCpx p * N) := hN.2 p.1 p.2
  obtain ⟨f, hf⟩ := hm.exists_perm
  have hNN : N * star N = 1 := (mem_unitaryGroup_iff).mp hN.1
  have hPN : pauliCpx p * N = N * (star N * pauliCpx p * N) := by
    simp only [← Matrix.mul_assoc, hNN, Matrix.one_mul]
  refine ⟨f c, (star N * pauliCpx p * N) (f c) c, (hf c).1, ?_⟩
  rw [← colOf_mul, hPN, colOf_mul_monomial hf]

/-! ### Step 2: a common eigenvector of two Paulis -/

theorem eigen_of_same_column {n m : Q2 → ℂ} {p₁ p₂ : Pauli2} {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0)
    (h₁ : pauliCpx p₁ *ᵥ n = α₁ • m) (h₂ : pauliCpx p₂ *ᵥ n = α₂ • m) :
    pauliCpx (p₁ + p₂) *ᵥ n = (toC (sgn p₁ p₂) * toC (sgn p₁ p₁) * α₂ / α₁) • n := by
  have hm : m = α₁⁻¹ • (pauliCpx p₁ *ᵥ n) := by rw [h₁, smul_smul, inv_mul_cancel₀ hα₁, one_smul]
  have hP : pauliCpx (p₁ + p₂) = toC (sgn p₁ p₂) • (pauliCpx p₁ * pauliCpx p₂) := by
    rw [pauliCpx_mul, smul_smul, toC_sgn_sq, one_smul]
  rw [hP, smul_mulVec, ← mulVec_mulVec, h₂, mulVec_smul, hm, mulVec_smul, mulVec_mulVec,
    pauliCpx_mul_self, smul_mulVec, one_mulVec, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

theorem pauli_add_ne_zero {p q : Pauli2} (h : p ≠ q) : p + q ≠ 0 := fun h' =>
  h (pauli_add_eq_zero p q h')

theorem exists_eigen_pair {n : Q2 → ℂ} (m : Q2 → Q2 → ℂ)
    (h : ∀ p : Pauli2, ∃ c' : Q2, ∃ α : ℂ, ‖α‖ = 1 ∧ pauliCpx p *ᵥ n = α • m c') :
    ∃ u v : Pauli2, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ (∃ β : ℂ, pauliCpx u *ᵥ n = β • n) ∧
      ∃ γ : ℂ, pauliCpx v *ᵥ n = γ • n := by
  choose g α hα hg using h
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (Finset.univ : Finset Pauli2)) (t := (Finset.univ : Finset Q2)) (f := g) (n := 2)
    (fun _ _ => Finset.mem_univ _) (by decide)
  obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card_iff.mp hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂ h₃
  have hα₁ : α p₁ ≠ 0 := fun h0 => by have := hα p₁; rw [h0, norm_zero] at this; simp at this
  have e₂ := eigen_of_same_column hα₁ ((hg p₁).trans (by rw [h₁])) ((hg p₂).trans (by rw [h₂]))
  have e₃ := eigen_of_same_column hα₁ ((hg p₁).trans (by rw [h₁])) ((hg p₃).trans (by rw [h₃]))
  refine ⟨p₁ + p₂, p₁ + p₃, pauli_add_ne_zero h₁₂, pauli_add_ne_zero h₁₃,
    fun h => h₂₃ (add_left_cancel h), ⟨_, e₂⟩, ⟨_, e₃⟩⟩

/-! ### Step 3: a common eigenvector is a stabilizer state -/

theorem eigenvalue_cases {p : Pauli2} {β : ℂ} (h : β * β = toC (sgn p p)) :
    ∃ a < 4, β = toC (eigT a) ∧ eigT a * eigT a = sgn p p := by
  obtain ⟨e0, e1, e2, e3, m0, m1, m2, m3⟩ := eigT_values
  have hI : toC ⟨0, 0, 1, 0⟩ = Complex.I := by
    rw [← omegaC_sq]; simp [toC]
  rcases (sgn_cases p p).1 with hs | hs
  · rw [hs, toC_one] at h
    have : (β - 1) * (β + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact ⟨0, by norm_num, by rw [e0, toC_one]; linear_combination h', by rw [e0, hs]; rfl⟩
    · exact ⟨1, by norm_num, by rw [e1, toC_neg, toC_one]; linear_combination h', by
        rw [e1, hs, m1]⟩
  · rw [hs, toC_neg, toC_one] at h
    have : (β - Complex.I) * (β + Complex.I) = 0 := by linear_combination h - Complex.I_sq
    rcases mul_eq_zero.mp this with h' | h'
    · exact ⟨2, by norm_num, by rw [e2, hI]; linear_combination h', by rw [e2, hs, m2]⟩
    · refine ⟨3, by norm_num, ?_, by rw [e3, hs, m3]⟩
      rw [e3, show (⟨0, 0, -1, 0⟩ : ZOmega) = -⟨0, 0, 1, 0⟩ from rfl, toC_neg, hI]
      linear_combination h'

theorem star_eigT_mul {a : ℕ} {β : ℂ} (hβ : β = toC (eigT a)) (ha : a < 4) :
    toC (ZOmega.conj (eigT a)) * β = 1 := by
  subst hβ
  rw [← toC_mul, ← toC_one]
  congr 1
  interval_cases a <;> decide

theorem exists_stab_of_eigen {n : Q2 → ℂ} (hn : n ≠ 0) {u v : Pauli2} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : u ≠ v) {β γ : ℂ} (hβ : pauliCpx u *ᵥ n = β • n) (hγ : pauliCpx v *ᵥ n = γ • n) :
    ∃ j < 60, n = (star (stabCv j) ⬝ᵥ n) • stabCv j := by
  -- eigenvalues
  have hsq : ∀ (p : Pauli2) (δ : ℂ), pauliCpx p *ᵥ n = δ • n → δ * δ = toC (sgn p p) := by
    intro p δ hδ
    have : (pauliCpx p * pauliCpx p) *ᵥ n = (δ * δ) • n := by
      rw [← mulVec_mulVec, hδ, mulVec_smul, hδ, smul_smul]
    rw [pauliCpx_mul_self, smul_mulVec, one_mulVec] at this
    exact (eq_of_smul_eq_smul hn this).symm
  have hβ2 := hsq u β hβ
  have hγ2 := hsq v γ hγ
  have hβ0 : β ≠ 0 := fun h => by rw [h, zero_mul] at hβ2; exact toC_sgn_ne_zero u u hβ2.symm
  have hγ0 : γ ≠ 0 := fun h => by rw [h, zero_mul] at hγ2; exact toC_sgn_ne_zero v v hγ2.symm
  have huv' : (pauliCpx u * pauliCpx v) *ᵥ n = (γ * β) • n := by
    rw [← mulVec_mulVec, hγ, mulVec_smul, hβ, smul_smul]
  have hvu' : (pauliCpx v * pauliCpx u) *ᵥ n = (β * γ) • n := by
    rw [← mulVec_mulVec, hβ, mulVec_smul, hγ, smul_smul]
  -- anticommuting Paulis have no common eigenvector
  have hcomm : sgn u v = sgn v u := by
    rcases (sgn_cases u v).2 with h | h
    · exact h
    · exfalso
      rw [pauliCpx_mul] at huv' hvu'
      rw [add_comm v u, show sgn v u = -sgn u v by rw [h, neg_neg], toC_neg, neg_smul,
        neg_mulVec] at hvu'
      have h2 : (γ * β) • n = -((β * γ) • n) := by
        rw [← huv', smul_mulVec, ← hvu', smul_mulVec, neg_neg]
      have h4 : (β * γ) • n = 0 := by
        have h5 := h2
        rw [mul_comm γ β, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h5
        exact (smul_eq_zero.mp h5).resolve_left two_ne_zero
      rcases smul_eq_zero.mp h4 with h4 | h4
      · exact mul_ne_zero hβ0 hγ0 h4
      · exact hn h4
  obtain ⟨a, ha, rfl, ha'⟩ := eigenvalue_cases hβ2
  obtain ⟨b, hb, rfl, hb'⟩ := eigenvalue_cases hγ2
  obtain ⟨hj, hid⟩ := proj_spec hu hv huv hcomm ha hb ha' hb'
  set j := stabOfT u v a b
  refine ⟨j, hj, ?_⟩
  -- the projector identity, applied to `n`
  set ŝ : Q2 → ℂ := fun r => toC (stabVec j r)
  have hK : ((classOf j : ℂ) • (1 + toC (ZOmega.conj (eigT a)) • pauliCpx u +
      toC (ZOmega.conj (eigT b)) • pauliCpx v + (toC (ZOmega.conj (eigT a)) *
        toC (ZOmega.conj (eigT b)) * toC (sgn u v)) • pauliCpx (u + v))) =
      (4 : ℂ) • vecMulVec ŝ (star ŝ) := by
    ext r c
    have := congrArg toC (hid r c)
    simp only [toC_mul, toC_add, toC_natCast] at this
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, pauliCpx_apply, Matrix.one_apply,
      vecMulVec_apply, Pi.star_apply, ŝ, ← toC_conj]
    rw [show ((4 : ZOmega)) = ((4 : ℕ) : ZOmega) from rfl, toC_natCast] at this
    convert this using 2
    split_ifs <;> simp
  have hsuv : (toC (sgn u v)) • pauliCpx (u + v) = pauliCpx u * pauliCpx v := by
    rw [pauliCpx_mul]
  have e1 := star_eigT_mul (rfl : toC (eigT a) = toC (eigT a)) ha
  have e2 := star_eigT_mul (rfl : toC (eigT b) = toC (eigT b)) hb
  have hX : ((toC (ZOmega.conj (eigT a)) * toC (ZOmega.conj (eigT b)) * toC (sgn u v)) •
      pauliCpx (u + v)) *ᵥ n = ((toC (ZOmega.conj (eigT a)) * toC (eigT a)) *
        (toC (ZOmega.conj (eigT b)) * toC (eigT b))) • n := by
    rw [show (toC (ZOmega.conj (eigT a)) * toC (ZOmega.conj (eigT b)) * toC (sgn u v)) •
        pauliCpx (u + v) = (toC (ZOmega.conj (eigT a)) * toC (ZOmega.conj (eigT b))) •
          (toC (sgn u v) • pauliCpx (u + v)) by rw [smul_smul], smul_mulVec, hsuv, huv',
      smul_smul]
    congr 1; ring
  have hLHS : ((classOf j : ℂ) • (1 + toC (ZOmega.conj (eigT a)) • pauliCpx u +
      toC (ZOmega.conj (eigT b)) • pauliCpx v + (toC (ZOmega.conj (eigT a)) *
        toC (ZOmega.conj (eigT b)) * toC (sgn u v)) • pauliCpx (u + v))) *ᵥ n =
      ((classOf j : ℂ) * 4) • n := by
    rw [smul_mulVec, add_mulVec, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec, hβ,
      hγ, hX, smul_smul, smul_smul, e1, e2]
    module
  rw [hK, smul_mulVec, vecMulVec_mulVec] at hLHS
  have hk0 : (classOf j : ℂ) ≠ 0 := by
    rcases (states_spec hj).2.1 with h | h | h <;> rw [h] <;> norm_num
  have hnr : ∀ r, n r = ((classOf j : ℂ))⁻¹ * ((star ŝ ⬝ᵥ n) * ŝ r) := by
    intro r
    have hr := congrFun hLHS r
    simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at hr
    field_simp
    linear_combination -hr / 4
  have hsk := sk_mul_self hj
  have hs0 := sk_ne_zero j
  ext r
  rw [hnr r, stabCv_eq, star_smul, star_inv₀, star_sk, smul_dotProduct, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, ← hsk]
  field_simp
  simp only [ŝ, Pi.smul_apply, smul_eq_mul]
  field_simp


/-! ### Step 4: the columns lie in one stabilizer basis -/

theorem basis_length :
    ∀ L < 15, (stabBasis.getD L []).length = 4 ∧ (stabBasis.getD L []).Nodup := by
  decide

theorem dot_col {N : Matrix Q2 Q2 ℂ} (hN : N ∈ unitaryGroup Q2 ℂ) (c c' : Q2) :
    star (colOf N c) ⬝ᵥ colOf N c' = if c = c' then 1 else 0 := by
  have h := congrFun (congrFun ((mem_unitaryGroup_iff').mp hN) c) c'
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  simp [dotProduct, colOf, star_apply]

theorem norm_toC_unit {μ : ZOmega} (h : μ * ZOmega.conj μ = 1) : star (toC μ) * toC μ = 1 := by
  have := congrArg toC h
  rw [toC_mul, toC_conj, toC_one, mul_comm] at this
  exact this

/-- **Elements of `V̄₁` have stabilizer shapes.** -/
theorem exists_allShape {N : Matrix Q2 Q2 ℂ} (hN : N ∈ vbar pauliBasis 1) :
    ∃ j ∈ allShapes, ∃ q : Q2 → ℂ, (∀ c, ‖q c‖ = 1) ∧ N = shapeMat j q := by
  have hU := hN.1
  have hcol : ∀ c, ∃ j < 60, ∃ q : ℂ, star q * q = 1 ∧ colOf N c = q • stabCv j := by
    intro c
    have hn1 := dot_col hU c c
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hn1
    have hn : colOf N c ≠ 0 := fun h => by rw [h] at hn1; simp at hn1
    obtain ⟨u, v, hu, hv, huv, ⟨β, hβ⟩, ⟨γ, hγ⟩⟩ :=
      exists_eigen_pair (colOf N) (fun p => col_action hN p c)
    obtain ⟨j, hj, hjeq⟩ := exists_stab_of_eigen hn hu hv huv hβ hγ
    refine ⟨j, hj, _, ?_, hjeq⟩
    have := hn1
    rw [hjeq, star_smul, smul_dotProduct, dotProduct_smul, dot_stabCv hj, smul_eq_mul,
      smul_eq_mul, mul_one] at this
    exact this
  choose jf hjf qf hqf hcolf using hcol
  have hnorm : ∀ c, ‖qf c‖ = 1 := fun c => by
    have h := hqf c
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at h
    have h2 : ‖qf c‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg (qf c)]
  set J := [jf (0, 0), jf (0, 1), jf (1, 0), jf (1, 1)]
  have hJ : ∀ c, shapeCol J c = jf c := by
    intro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  have hshape : N = shapeMat J qf := by
    ext r c
    have := congrFun (hcolf c) r
    simp only [colOf, Pi.smul_apply, smul_eq_mul] at this
    rw [this, shapeMat, of_apply, hJ]
    rfl
  -- distinct states
  have hdist : ∀ c c', c ≠ c' → jf c ≠ jf c' := by
    intro c c' hcc h
    have h0 := dot_col hU c c'
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcc), hcolf c, hcolf c', h, star_smul,
      smul_dotProduct, dotProduct_smul,
      dot_stabCv (hjf c'), smul_eq_mul, smul_eq_mul, mul_one] at h0
    have h1 : ‖star (qf c) * qf c'‖ = 1 := by rw [norm_mul, norm_star, hnorm, hnorm, one_mul]
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  -- closure under the Pauli action
  have hclos : ∀ (p : Pauli2) (c : Q2), ∃ c', tauT p (jf c) = jf c' := by
    intro p c
    obtain ⟨c', α, hα, hPc⟩ := col_action hN p c
    refine ⟨c', ?_⟩
    obtain ⟨-, hμ, hτ, -⟩ := action_spec p (hjf c)
    by_contra hne
    have hP : pauliCpx p *ᵥ colOf N c = (qf c * toC (muT p (jf c))) • stabCv (tauT p (jf c)) := by
      rw [hcolf c, mulVec_smul, pauli_stab p (hjf c), smul_smul]
    rw [hP, hcolf c', smul_smul] at hPc
    have hμ' := norm_toC_unit hμ
    have hq : qf c * toC (muT p (jf c)) ≠ 0 := by
      refine mul_ne_zero (fun h => by have := hnorm c; rw [h, norm_zero] at this; simp at this) ?_
      intro h; rw [h, mul_zero] at hμ'; exact zero_ne_one hμ'
    have hs : stabCv (tauT p (jf c)) = ((qf c * toC (muT p (jf c)))⁻¹ * (α * qf c')) •
        stabCv (jf c') := by
      rw [← smul_smul, ← hPc, smul_smul, inv_mul_cancel₀ hq, one_smul]
    have hd := dot_stabCv_ne hτ (hjf c') hne
    rw [hs, star_smul, smul_dotProduct, dot_stabCv (hjf c'), smul_eq_mul, mul_one, star_star] at hd
    apply hd
    have hμn : ‖toC (muT p (jf c))‖ = 1 := by
      rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at hμ'
      have h2 : ‖toC (muT p (jf c))‖ ^ 2 = 1 := by exact_mod_cast hμ'
      nlinarith [norm_nonneg (toC (muT p (jf c)))]
    have hl : ‖(qf c * toC (muT p (jf c)))⁻¹ * (α * qf c')‖ = 1 := by
      rw [norm_mul, norm_inv, norm_mul, norm_mul, hnorm, hnorm, hμn, hα]; norm_num
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hl]
    norm_num
  -- the orbit of the first column is a whole stabilizer basis
  obtain ⟨-, -, hL, -, horb, -⟩ := states_spec (hjf (0, 0))
  set B := stabBasis.getD (jf (0, 0) / 4) []
  have hB : ∀ t ∈ B, ∃ c, jf c = t := by
    intro t ht
    obtain ⟨p, hp⟩ := horb t ht
    obtain ⟨c', hc'⟩ := hclos p (0, 0)
    exact ⟨c', by rw [← hc', hp]⟩
  obtain ⟨hlen, hnd⟩ := basis_length _ hL
  have hsub : B.toFinset ⊆ Finset.univ.image jf := by
    intro t ht
    obtain ⟨c, hc⟩ := hB t (List.mem_toFinset.mp ht)
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc⟩
  have hcard : (Finset.univ.image jf).card ≤ B.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, hlen]
    exact (Finset.card_image_le).trans (by simp)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : ∀ c, jf c ∈ B := fun c => by
    have : jf c ∈ Finset.univ.image jf := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [← heq] at this
    exact List.mem_toFinset.mp this
  refine ⟨J, basis_shapes hL (hmem _) (hmem _) (hmem _) (hmem _) (hdist _ _ (by decide))
    (hdist _ _ (by decide)) (hdist _ _ (by decide)) (hdist _ _ (by decide))
    (hdist _ _ (by decide)) (hdist _ _ (by decide)), qf, hnorm, hshape⟩

end NLQC.Core
