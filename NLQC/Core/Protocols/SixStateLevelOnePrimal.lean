module

public import NLQC.Core.Protocols.SixStateLevelOneData

@[expose] public section

/-!
# A feasible point of the first-level relaxation at `η = 3/4` with objective `5/8`

The matrix `primalM = (Mr + i Mi)/4096` (`NLQC.Core.SixStateLevelOneData`) on first-level letters
(`ε`, `(x, a)`, `(y, b)`, `a, b ∈ {0, 1, ⊥}`) and the referee qubit is admissible at `η = 3/4`
(`admissible_primalM`; every constraint is an integer identity checked by `decide +kernel`, and
positivity comes from an exact `LDLᵀ` certificate of its real block form), has objective exactly
`5/8` (`objective_primalM`) and no mismatch (`mismatch_primalM`).
-/

namespace NLQC.Core.SixStateLevelOne

open Matrix NLQC.Math NLQC.Core.LossMultiBasis NLQC.Core.LossBB84
open scoped ComplexOrder

set_option maxRecDepth 100000

/-- The code `0, …, 18` of a first-level letter (`⊥` letters last). -/
def codeL : Let1 → ℕ
  | none => 0
  | some (Sum.inl (x, some a)) => 1 + 2 * x.val + a.val
  | some (Sum.inr (y, some b)) => 7 + 2 * y.val + b.val
  | some (Sum.inl (x, none)) => 13 + x.val
  | some (Sum.inr (y, none)) => 16 + y.val

/-- The code `0, …, 37` of a first-level index. -/
def encL (p : Let1 × Fin 2) : ℕ := 2 * codeL p.1 + p.2.val

theorem encL_lt (p : Let1 × Fin 2) : encL p < 38 := by
  obtain ⟨s, r⟩ := p
  rcases s with _ | ⟨⟨x, _ | a⟩⟩ | ⟨⟨x, _ | a⟩⟩ <;> simp only [encL, codeL] <;> omega

/-- `4096 Re M`. -/
def pmr (p q : Let1 × Fin 2) : ℤ := dataZ primalMr (encL p) (encL q)

/-- `4096 Im M`. -/
def pmi (p q : Let1 × Fin 2) : ℤ := dataZ primalMi (encL p) (encL q)

/-- **The primal point** at `η = 3/4`. -/
noncomputable def primalM : Matrix (Let1 × Fin 2) (Let1 × Fin 2) ℂ :=
  Matrix.of fun p q => ((pmr p q : ℂ) + (pmi p q : ℂ) * Complex.I) / 4096

theorem primalM_sum {α : Type*} (s : Finset α) (p q : α → Let1 × Fin 2) (A B : ℤ)
    (hA : ∑ k ∈ s, pmr (p k) (q k) = A) (hB : ∑ k ∈ s, pmi (p k) (q k) = B) :
    ∑ k ∈ s, primalM (p k) (q k) = ((A : ℂ) + (B : ℂ) * Complex.I) / 4096 := by
  simp only [primalM, of_apply, ← Finset.sum_div]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hA, ← hB]
  push_cast
  rfl

theorem primalM_sum_eq {α : Type*} (s : Finset α) (p q : α → Let1 × Fin 2)
    (p₀ q₀ : Let1 × Fin 2)
    (h : ∑ k ∈ s, pmr (p k) (q k) = pmr p₀ q₀ ∧ ∑ k ∈ s, pmi (p k) (q k) = pmi p₀ q₀) :
    ∑ k ∈ s, primalM (p k) (q k) = primalM p₀ q₀ :=
  primalM_sum s p q _ _ h.1 h.2

theorem primalM_eq {p q p' q' : Let1 × Fin 2} (h : pmr p q = pmr p' q' ∧ pmi p q = pmi p' q') :
    primalM p q = primalM p' q' := by
  simp only [primalM, of_apply, h.1, h.2]

theorem primalM_eq_zero {p q : Let1 × Fin 2} (h : pmr p q = 0 ∧ pmi p q = 0) :
    primalM p q = 0 := by
  simp [primalM, h.1, h.2]

theorem re_div_4096 (a b : ℤ) : (((a : ℂ) + (b : ℂ) * Complex.I) / 4096).re = (a : ℝ) / 4096 := by
  have e : (4096 : ℂ) = ((4096 : ℝ) : ℂ) := by norm_num
  rw [e, Complex.div_ofReal_re]
  simp

/-! ### The integer identities -/

theorem primal_sum_right_a : ∀ (i : Let1 × Fin 2) (x : Fin 3) (r : Fin 2),
    ∑ a, pmr i (la x a, r) = pmr i (none, r) ∧ ∑ a, pmi i (la x a, r) = pmi i (none, r) := by
  decide +kernel

theorem primal_sum_left_a : ∀ (j : Let1 × Fin 2) (x : Fin 3) (r : Fin 2),
    ∑ a, pmr (la x a, r) j = pmr (none, r) j ∧ ∑ a, pmi (la x a, r) j = pmi (none, r) j := by
  decide +kernel

theorem primal_sum_right_b : ∀ (i : Let1 × Fin 2) (y : Fin 3) (r : Fin 2),
    ∑ b, pmr i (lb y b, r) = pmr i (none, r) ∧ ∑ b, pmi i (lb y b, r) = pmi i (none, r) := by
  decide +kernel

theorem primal_sum_left_b : ∀ (j : Let1 × Fin 2) (y : Fin 3) (r : Fin 2),
    ∑ b, pmr (lb y b, r) j = pmr (none, r) j ∧ ∑ b, pmi (lb y b, r) j = pmi (none, r) j := by
  decide +kernel

theorem primal_proj_a : ∀ (x : Fin 3) (a a' : Answer) (r r' : Fin 2),
    (a = a' → pmr (la x a, r) (la x a', r') = pmr (none, r) (la x a, r') ∧
      pmi (la x a, r) (la x a', r') = pmi (none, r) (la x a, r')) ∧
    (a ≠ a' → pmr (la x a, r) (la x a', r') = 0 ∧ pmi (la x a, r) (la x a', r') = 0) := by
  decide +kernel

theorem primal_proj_b : ∀ (y : Fin 3) (b b' : Answer) (r r' : Fin 2),
    (b = b' → pmr (lb y b, r) (lb y b', r') = pmr (none, r) (lb y b, r') ∧
      pmi (lb y b, r) (lb y b', r') = pmi (none, r) (lb y b, r')) ∧
    (b ≠ b' → pmr (lb y b, r) (lb y b', r') = 0 ∧ pmi (lb y b, r) (lb y b', r') = 0) := by
  decide +kernel

theorem primal_proj_a' : ∀ (x : Fin 3) (a : Answer) (r r' : Fin 2),
    pmr (la x a, r) (none, r') = pmr (none, r) (la x a, r') ∧
      pmi (la x a, r) (none, r') = pmi (none, r) (la x a, r') := by
  decide +kernel

theorem primal_proj_b' : ∀ (y : Fin 3) (b : Answer) (r r' : Fin 2),
    pmr (lb y b, r) (none, r') = pmr (none, r) (lb y b, r') ∧
      pmi (lb y b, r) (none, r') = pmi (none, r) (lb y b, r') := by
  decide +kernel

theorem primal_comm : ∀ (x : Fin 3) (a : Answer) (y : Fin 3) (b : Answer) (r r' : Fin 2),
    pmr (la x a, r) (lb y b, r') = pmr (lb y b, r) (la x a, r') ∧
      pmi (la x a, r) (lb y b, r') = pmi (lb y b, r) (la x a, r') := by
  decide +kernel

theorem primal_trace :
    ∑ r : Fin 2, pmr (none, r) (none, r) = 4096 ∧ ∑ r : Fin 2, pmi (none, r) (none, r) = 0 := by
  decide +kernel

theorem primal_loss :
    ∑ xr : Fin 3 × Fin 2, pmr (la xr.1 none, xr.2) (lb xr.1 none, xr.2) = 3072 ∧
      ∑ xr : Fin 3 × Fin 2, pmi (la xr.1 none, xr.2) (lb xr.1 none, xr.2) = 0 := by
  decide +kernel

theorem primal_objective :
    ∑ x : Fin 3, ∑ v : Fin 2, ∑ r : Fin 2, ∑ r' : Fin 2,
      (v2r x v r r' * pmr (la x (some v), r) (lb x (some v), r') -
        v2i x v r r' * pmi (la x (some v), r) (lb x (some v), r')) = 15360 := by
  decide +kernel

theorem primal_mismatch : ∀ (x : Fin 3) (a b : Answer), a ≠ b →
    ∑ r : Fin 2, pmr (la x a, r) (lb x b, r) = 0 := by
  decide +kernel

theorem primalPsd_check :
    primalPsd.check (2 * 38) (realBlockN 38 (dataZ primalMr) (dataZ primalMi)) = true := by
  decide +kernel

/-! ### Feasibility, objective, mismatch -/

theorem posSemidef_primalM : primalM.PosSemidef := by
  have h := posSemidef_of_realBlockN encL encL_lt (dataZ primalMr) (dataZ primalMi)
    (PsdCert.Data.posSemidef_of_check primalPsd_check)
  have hc : (0 : ℂ) ≤ ((1 / 4096 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
  convert h.smul hc using 1
  ext p q
  simp only [primalM, pmr, pmi, of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **The primal point is admissible at `η = 3/4`.** -/
theorem admissible_primalM : Admissible primalM (3 / 4) where
  psd := posSemidef_primalM
  trace_one := by
    rw [primalM_sum Finset.univ (fun r => (none, r)) (fun r => (none, r)) 4096 0 primal_trace.1
      primal_trace.2]
    norm_num
  sum_right_a i x r := primalM_sum_eq _ _ _ _ _ (primal_sum_right_a i x r)
  sum_left_a j x r := primalM_sum_eq _ _ _ _ _ (primal_sum_left_a j x r)
  sum_right_b i y r := primalM_sum_eq _ _ _ _ _ (primal_sum_right_b i y r)
  sum_left_b j y r := primalM_sum_eq _ _ _ _ _ (primal_sum_left_b j y r)
  proj_a x a a' r r' := by
    split_ifs with h
    · subst h
      exact primalM_eq ((primal_proj_a x a a r r').1 rfl)
    · exact primalM_eq_zero ((primal_proj_a x a a' r r').2 h)
  proj_a' x a r r' := primalM_eq (primal_proj_a' x a r r')
  proj_b y b b' r r' := by
    split_ifs with h
    · subst h
      exact primalM_eq ((primal_proj_b y b b r r').1 rfl)
    · exact primalM_eq_zero ((primal_proj_b y b b' r r').2 h)
  proj_b' y b r r' := primalM_eq (primal_proj_b' y b r r')
  comm x a y b r r' := primalM_eq (primal_comm x a y b r r')
  loss := by
    rw [← Fintype.sum_prod_type' (f := fun x r => primalM (la x none, r) (lb x none, r)),
      primalM_sum Finset.univ (fun xr : Fin 3 × Fin 2 => (la xr.1 none, xr.2))
        (fun xr => (lb xr.1 none, xr.2)) 3072 0 primal_loss.1 primal_loss.2]
    push_cast
    norm_num

/-- **The objective of the primal point is `5/8`.** -/
theorem objective_primalM : objective primalM = 5 / 8 := by
  have key : ∀ (x : Fin 3) (v : Fin 2),
      (∑ r, ∑ r', sixState x v r r' * primalM (la x (some v), r) (lb x (some v), r')).re =
        ((∑ r : Fin 2, ∑ r' : Fin 2, (v2r x v r r' * pmr (la x (some v), r) (lb x (some v), r') -
          v2i x v r r' * pmi (la x (some v), r) (lb x (some v), r')) : ℤ) : ℝ) / 8192 := by
    intro x v
    rw [Complex.re_sum]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [sixState_apply, primalM, of_apply]
    have e : ((v2r x v r r' : ℂ) + (v2i x v r r' : ℂ) * Complex.I) / 2 *
        (((pmr (la x (some v), r) (lb x (some v), r') : ℂ) +
          (pmi (la x (some v), r) (lb x (some v), r') : ℂ) * Complex.I) / 4096) =
        (((v2r x v r r' * pmr (la x (some v), r) (lb x (some v), r') -
          v2i x v r r' * pmi (la x (some v), r) (lb x (some v), r') : ℤ) : ℂ) +
          ((v2r x v r r' * pmi (la x (some v), r) (lb x (some v), r') +
            v2i x v r r' * pmr (la x (some v), r) (lb x (some v), r') : ℤ) : ℂ) * Complex.I) /
          8192 := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have e2 : (8192 : ℂ) = ((8192 : ℝ) : ℂ) := by norm_num
    rw [e, e2, Complex.div_ofReal_re]
    simp
  rw [objective]
  simp only [key]
  simp only [← Finset.sum_div]
  have h := primal_objective
  have h' : ((∑ x : Fin 3, ∑ v : Fin 2, ∑ r : Fin 2, ∑ r' : Fin 2,
      (v2r x v r r' * pmr (la x (some v), r) (lb x (some v), r') -
        v2i x v r r' * pmi (la x (some v), r) (lb x (some v), r')) : ℤ) : ℝ) = 15360 := by
    exact_mod_cast h
  push_cast at h' ⊢
  rw [h']
  norm_num

/-- **The primal point has no mismatch** (so it is also feasible for `G^{3-bases}_{C,η}`). -/
theorem mismatch_primalM : mismatch primalM = 0 := by
  rw [mismatch]
  have h : ∀ (x : Fin 3) (a b : Answer), (if a = b then (0 : ℝ) else
      (∑ r, primalM (la x a, r) (lb x b, r)).re) = 0 := by
    intro x a b
    split_ifs with hab
    · rfl
    · rw [primalM_sum Finset.univ (fun r => (la x a, r)) (fun r => (lb x b, r)) 0
        (∑ r : Fin 2, pmi (la x a, r) (lb x b, r)) (primal_mismatch x a b hab) rfl, re_div_4096]
      simp
  rw [Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    h x a b, zero_div]

end NLQC.Core.SixStateLevelOne
