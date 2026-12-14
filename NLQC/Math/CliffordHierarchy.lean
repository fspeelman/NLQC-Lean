module

public import NLQC.Math.WalshMonomial
public import NLQC.Math.PauliString

@[expose] public section

/-!
# The Weyl–Heisenberg Clifford hierarchy
-/

namespace NLQC.Math

open Matrix Complex FourierMonomial

section WeylAlgebra

variable (N : ℕ) [NeZero N] (ι : Type*) [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem piWeyl_zero_zero : piWeyl N ι 0 0 = 1 := by
  ext i j
  simp only [piWeyl, of_apply, add_zero, zero_dotProduct, AddChar.map_zero_eq_one, Matrix.one_apply]

variable {N ι}

omit [DecidableEq ι] in
theorem piWeyl_apply (a b i j : ι → ZMod N) :
    piWeyl N ι a b i j = if i = j + a then (ZMod.stdAddChar (b ⬝ᵥ j) : ℂ) else 0 := rfl

/-- `W(a, b) W(a', b') = χ(b · a') W(a + a', b + b')`. -/
theorem piWeyl_mul_piWeyl (a b a' b' : ι → ZMod N) :
    piWeyl N ι a b * piWeyl N ι a' b' =
      (ZMod.stdAddChar (b ⬝ᵥ a') : ℂ) • piWeyl N ι (a + a') (b + b') := by
  ext i l
  rw [piWeyl_mul_apply, Matrix.smul_apply, piWeyl_apply, piWeyl_apply, smul_eq_mul]
  by_cases h : i = l + (a + a')
  · subst h
    have h' : l + (a + a') - a = l + a' := by abel
    simp only [h', ↓reduceIte]
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, dotProduct_add, add_dotProduct]
    congr 1
    ring
  · have h' : ¬ i - a = l + a' := fun e => h (by rw [← sub_add_cancel i a, e]; abel)
    simp only [h', h, ↓reduceIte, mul_zero]

/-- `(W(a, b) v)_x = χ(b · (x - a)) v_{x - a}`. -/
theorem piWeyl_mulVec_apply (a b : ι → ZMod N) (v : (ι → ZMod N) → ℂ) (x : ι → ZMod N) :
    (piWeyl N ι a b *ᵥ v) x = ZMod.stdAddChar (b ⬝ᵥ (x - a)) * v (x - a) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (x - a)]
  · rw [piWeyl_apply, ite_eq_left (by abel)]
  · intro y _ hy
    rw [piWeyl_apply, ite_eq_right (fun h => hy (by rw [h]; abel)), zero_mul]
  · simp

omit [DecidableEq ι] in
/-- `W(a, b)† = χ(a · b) W(-a, -b)`. -/
theorem conjTranspose_piWeyl (a b : ι → ZMod N) :
    (piWeyl N ι a b)ᴴ = (ZMod.stdAddChar (a ⬝ᵥ b) : ℂ) • piWeyl N ι (-a) (-b) := by
  ext i j
  rw [conjTranspose_apply, Matrix.smul_apply, piWeyl_apply, piWeyl_apply, smul_eq_mul]
  by_cases h : j = i + a
  · subst h
    have h' : i = i + a + -a := by abel
    simp only [← h', ↓reduceIte]
    rw [star_stdAddChar, ← AddChar.map_add_eq_mul]
    congr 1
    rw [neg_dotProduct, dotProduct_add, dotProduct_comm a b]
    ring
  · have h' : ¬ i = j + -a := fun e => h (by rw [e]; abel)
    simp only [h, h', ↓reduceIte, star_zero, mul_zero]

theorem piWeyl_mem_unitaryGroup (a b : ι → ZMod N) :
    piWeyl N ι a b ∈ unitaryGroup (ι → ZMod N) ℂ :=
  (isMonomialUnitary_piWeyl N a b).mem_unitaryGroup

/-- `Tr W(a, b) = |G| [a = 0 ∧ b = 0]`. -/
theorem trace_piWeyl (a b : ι → ZMod N) :
    trace (piWeyl N ι a b) = if a = 0 ∧ b = 0 then (Fintype.card (ι → ZMod N) : ℂ) else 0 := by
  simp only [trace, diag, piWeyl_apply]
  by_cases ha : a = 0
  · subst ha
    simp only [add_zero, ite_true, true_and]
    have := sum_stdAddChar_dotProduct N b
    simp only [dotProduct_comm] at this ⊢
    exact this
  · have : ∀ j : ι → ZMod N, ¬ j = j + a := fun j e => ha (by
      have := congrArg (fun x => x - j) e
      simpa using this.symm)
    simp [this, ha]

/-- **Trace orthogonality**: `Tr(W_t† W_s) = |G| [s = t]`. -/
theorem trace_conjTranspose_piWeyl_mul (s t : (ι → ZMod N) × (ι → ZMod N)) :
    trace ((piWeyl N ι t.1 t.2)ᴴ * piWeyl N ι s.1 s.2) =
      if s = t then (Fintype.card (ι → ZMod N) : ℂ) else 0 := by
  rw [conjTranspose_piWeyl, Matrix.smul_mul, piWeyl_mul_piWeyl, smul_smul, trace_smul,
    trace_piWeyl, smul_eq_mul]
  have e1 : -t.1 + s.1 = 0 ∧ -t.2 + s.2 = 0 ↔ s = t := by
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext (by linear_combination h1) (by linear_combination h2)
    · rintro rfl
      exact ⟨neg_add_cancel _, neg_add_cancel _⟩
  simp only [e1]
  split_ifs with h
  · have e2 : ∀ u v : ι → ZMod N,
        (ZMod.stdAddChar (u ⬝ᵥ v) : ℂ) * ZMod.stdAddChar (-v ⬝ᵥ u) = 1 := fun u v => by
      rw [← AddChar.map_add_eq_mul, neg_dotProduct, dotProduct_comm v u, add_neg_cancel,
        AddChar.map_zero_eq_one]
    rw [h, e2, one_mul]
  · rw [mul_zero]

omit [DecidableEq ι] in
theorem piWeyl_ne_zero (a b : ι → ZMod N) : piWeyl N ι a b ≠ 0 := by
  intro h
  have := congrFun (congrFun h a) 0
  rw [piWeyl_apply, zero_add, Matrix.zero_apply] at this
  simp only [↓reduceIte] at this
  have h1 := norm_stdAddChar N (b ⬝ᵥ 0)
  rw [this, norm_zero] at h1
  exact zero_ne_one h1

/-- A unimodular multiple of a unitary is unitary. -/
theorem smul_mem_unitaryGroup' {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) {c : ℂ} (hc : ‖c‖ = 1) : c • U ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    (mem_unitaryGroup_iff).mp hU, mul_comm, IsMonomialUnitary.star_mul_self_of_norm hc,
    one_smul]

/-- If `c • U` and `U` are unitary then `|c| = 1`. -/
theorem norm_eq_one_of_smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) {c : ℂ}
    (hcU : c • U ∈ unitaryGroup n ℂ) : ‖c‖ = 1 := by
  have h := (mem_unitaryGroup_iff').mp hcU
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, (mem_unitaryGroup_iff').mp hU]
    at h
  obtain ⟨i⟩ := ‹Nonempty n›
  have h1 := congrFun (congrFun h i) i
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h1
  have h2 : ‖star c * c‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, norm_star, ← sq] at h2
  have := norm_nonneg c
  nlinarith [sq_nonneg (‖c‖ - 1)]

end WeylAlgebra

/-! ### The Weyl–Heisenberg group -/

section WeylPhases

variable (N : ℕ) [NeZero N] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The Weyl–Heisenberg group `{c W(a, b) | |c| = 1}` of `ι → ℤ/N` (all unimodular phases). -/
def weylPhases : Set (Matrix (ι → ZMod N) (ι → ZMod N) ℂ) :=
  {U | ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ a b, U = c • piWeyl N ι a b}

variable {N ι}

omit [DecidableEq ι] in
theorem piWeyl_mem_weylPhases (a b : ι → ZMod N) : piWeyl N ι a b ∈ weylPhases N ι :=
  ⟨1, norm_one, a, b, (one_smul _ _).symm⟩

omit [DecidableEq ι] in
theorem one_mem_weylPhases : (1 : Matrix (ι → ZMod N) (ι → ZMod N) ℂ) ∈ weylPhases N ι := by
  rw [← piWeyl_zero_zero N ι]
  exact piWeyl_mem_weylPhases 0 0

omit [DecidableEq ι] in
theorem weylPhases_smul {U : Matrix (ι → ZMod N) (ι → ZMod N) ℂ} (hU : U ∈ weylPhases N ι)
    {c : ℂ} (hc : ‖c‖ = 1) : c • U ∈ weylPhases N ι := by
  obtain ⟨c', hc', a, b, rfl⟩ := hU
  exact ⟨c * c', by rw [norm_mul, hc, hc', one_mul], a, b, by rw [smul_smul]⟩

theorem weylPhases_mul {U V : Matrix (ι → ZMod N) (ι → ZMod N) ℂ} (hU : U ∈ weylPhases N ι)
    (hV : V ∈ weylPhases N ι) : U * V ∈ weylPhases N ι := by
  obtain ⟨c, hc, a, b, rfl⟩ := hU
  obtain ⟨c', hc', a', b', rfl⟩ := hV
  rw [Matrix.smul_mul, Matrix.mul_smul, piWeyl_mul_piWeyl, smul_smul, smul_smul]
  exact ⟨_, by rw [norm_mul, norm_mul, hc, hc', norm_stdAddChar, one_mul, one_mul], _, _, rfl⟩

omit [DecidableEq ι] in
theorem weylPhases_star {U : Matrix (ι → ZMod N) (ι → ZMod N) ℂ} (hU : U ∈ weylPhases N ι) :
    star U ∈ weylPhases N ι := by
  obtain ⟨c, hc, a, b, rfl⟩ := hU
  rw [star_smul, star_eq_conjTranspose, conjTranspose_piWeyl, smul_smul]
  exact ⟨_, by rw [norm_mul, norm_star, hc, norm_stdAddChar, one_mul], _, _, rfl⟩

theorem weylPhases_mem_unitaryGroup {U : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
    (hU : U ∈ weylPhases N ι) : U ∈ unitaryGroup (ι → ZMod N) ℂ := by
  obtain ⟨c, hc, a, b, rfl⟩ := hU
  exact smul_mem_unitaryGroup' (piWeyl_mem_unitaryGroup a b) hc

omit [DecidableEq ι] in
theorem weylPhases_isMonomialUnitary {U : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
    (hU : U ∈ weylPhases N ι) : IsMonomialUnitary U := by
  obtain ⟨c, hc, a, b, rfl⟩ := hU
  exact (isMonomialUnitary_piWeyl N a b).smul hc

/-- Conjugating a Weyl phase by a Weyl phase gives a Weyl phase. -/
theorem weylPhases_conj {P U : Matrix (ι → ZMod N) (ι → ZMod N) ℂ} (hP : P ∈ weylPhases N ι)
    (hU : U ∈ weylPhases N ι) : P * U * star P ∈ weylPhases N ι :=
  weylPhases_mul (weylPhases_mul hP hU) (weylPhases_star hP)

end WeylPhases

/-! ### The hierarchy -/

section Hierarchy

variable (N : ℕ) [NeZero N] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **The Clifford hierarchy**, numbered from `0`: `cliffordLevel k = 𝒞_{k+1}`.
`cliffordLevel 0` is the Weyl–Heisenberg group and
`cliffordLevel (k + 1) = {U unitary | U W(a, b) U† ∈ cliffordLevel k for all a, b}`. -/
def cliffordLevel : ℕ → Set (Matrix (ι → ZMod N) (ι → ZMod N) ℂ)
  | 0 => weylPhases N ι
  | k + 1 => {U | U ∈ unitaryGroup (ι → ZMod N) ℂ ∧
      ∀ a b, U * piWeyl N ι a b * star U ∈ cliffordLevel k}

variable {N ι}

theorem cliffordLevel_zero : cliffordLevel N ι 0 = weylPhases N ι := rfl

theorem mem_cliffordLevel_succ {k : ℕ} {U : Matrix (ι → ZMod N) (ι → ZMod N) ℂ} :
    U ∈ cliffordLevel N ι (k + 1) ↔ U ∈ unitaryGroup (ι → ZMod N) ℂ ∧
      ∀ a b, U * piWeyl N ι a b * star U ∈ cliffordLevel N ι k := Iff.rfl

theorem mem_unitaryGroup_of_mem_cliffordLevel {k : ℕ} {U : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
    (hU : U ∈ cliffordLevel N ι k) : U ∈ unitaryGroup (ι → ZMod N) ℂ := by
  cases k with
  | zero => exact weylPhases_mem_unitaryGroup hU
  | succ k => exact hU.1

/-- Every level is closed under unimodular scalars. -/
theorem smul_mem_cliffordLevel {k : ℕ} {U : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
    (hU : U ∈ cliffordLevel N ι k) {c : ℂ} (hc : ‖c‖ = 1) : c • U ∈ cliffordLevel N ι k := by
  cases k with
  | zero => exact weylPhases_smul hU hc
  | succ k =>
    refine ⟨smul_mem_unitaryGroup' hU.1 hc, fun a b => ?_⟩
    have e : c • U * piWeyl N ι a b * star (c • U) =
        (star c * c) • (U * piWeyl N ι a b * star U) := by
      rw [star_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm c]
    rw [e, IsMonomialUnitary.star_mul_self_of_norm hc, one_smul]
    exact hU.2 a b

/-- The defining property for all Weyl phases. -/
theorem conj_mem_of_mem_weylPhases {k : ℕ} {U P : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
    (hU : U ∈ cliffordLevel N ι (k + 1)) (hP : P ∈ weylPhases N ι) :
    U * P * star U ∈ cliffordLevel N ι k := by
  obtain ⟨c, hc, a, b, rfl⟩ := hP
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact smul_mem_cliffordLevel (hU.2 a b) hc

/-- Every level contains the Weyl–Heisenberg group. -/
theorem weylPhases_subset_cliffordLevel (k : ℕ) : weylPhases N ι ⊆ cliffordLevel N ι k := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    intro P hP
    exact ⟨weylPhases_mem_unitaryGroup hP, fun a b =>
      ih (weylPhases_conj hP (piWeyl_mem_weylPhases a b))⟩

theorem one_mem_cliffordLevel (k : ℕ) :
    (1 : Matrix (ι → ZMod N) (ι → ZMod N) ℂ) ∈ cliffordLevel N ι k :=
  weylPhases_subset_cliffordLevel k one_mem_weylPhases

/-- The levels increase: `𝒞_{k+1} ⊆ 𝒞_{k+2}`. -/
theorem cliffordLevel_succ_subset (k : ℕ) : cliffordLevel N ι k ⊆ cliffordLevel N ι (k + 1) := by
  induction k with
  | zero => exact weylPhases_subset_cliffordLevel 1
  | succ k ih => exact fun U hU => ⟨hU.1, fun a b => ih (hU.2 a b)⟩

theorem cliffordLevel_mono {k k' : ℕ} (h : k ≤ k') :
    cliffordLevel N ι k ⊆ cliffordLevel N ι k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (cliffordLevel_succ_subset _)

/-- Every level is closed under right multiplication by Weyl phases. -/
theorem mul_weylPhases_mem {k : ℕ} {U P : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
    (hU : U ∈ cliffordLevel N ι k) (hP : P ∈ weylPhases N ι) : U * P ∈ cliffordLevel N ι k := by
  cases k with
  | zero => exact weylPhases_mul hU hP
  | succ k =>
    refine ⟨mul_mem hU.1 (weylPhases_mem_unitaryGroup hP), fun a b => ?_⟩
    rw [star_mul, show U * P * piWeyl N ι a b * (star P * star U) =
      U * (P * piWeyl N ι a b * star P) * star U by simp only [Matrix.mul_assoc]]
    exact conj_mem_of_mem_weylPhases hU (weylPhases_conj hP (piWeyl_mem_weylPhases a b))

/-! ### The Clifford group -/

/-- `𝒞₂` is the projective normalizer of the Weyl operators. -/
theorem mem_cliffordLevel_one_iff {C : Matrix (ι → ZMod N) (ι → ZMod N) ℂ} :
    C ∈ cliffordLevel N ι 1 ↔
      IsProjNormalizer (fun s : (ι → ZMod N) × (ι → ZMod N) => piWeyl N ι s.1 s.2) C := by
  constructor
  · rintro ⟨hC, h⟩
    refine ⟨hC, fun s => ?_⟩
    obtain ⟨c, _, a, b, hab⟩ := h s.1 s.2
    exact ⟨c, (a, b), hab⟩
  · rintro ⟨hC, h⟩
    refine ⟨hC, fun a b => ?_⟩
    obtain ⟨c, t, ht⟩ := h (a, b)
    have hu : C * piWeyl N ι a b * star C ∈ unitaryGroup (ι → ZMod N) ℂ :=
      mul_mem (mul_mem hC (piWeyl_mem_unitaryGroup a b)) (Unitary.star_mem hC)
    rw [ht] at hu
    exact ⟨c, norm_eq_one_of_smul_mem_unitaryGroup (piWeyl_mem_unitaryGroup t.1 t.2) hu,
      t.1, t.2, ht⟩

theorem clifford_mul_mem {C D : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
    (hC : C ∈ cliffordLevel N ι 1) (hD : D ∈ cliffordLevel N ι 1) :
    C * D ∈ cliffordLevel N ι 1 := by
  rw [mem_cliffordLevel_one_iff] at *
  exact hC.mul hD

/-- The Clifford group is closed under adjoints (counting argument). -/
theorem clifford_star_mem {C : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
    (hC : C ∈ cliffordLevel N ι 1) : star C ∈ cliffordLevel N ι 1 := by
  rw [mem_cliffordLevel_one_iff] at *
  exact hC.star (card_ne_zero N) trace_conjTranspose_piWeyl_mul

/-- **Clifford conjugation preserves every level.** -/
theorem clifford_conj_mem {C : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
    (hC : C ∈ cliffordLevel N ι 1) (k : ℕ) {V : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
    (hV : V ∈ cliffordLevel N ι k) : C * V * star C ∈ cliffordLevel N ι k := by
  induction k generalizing V with
  | zero =>
    obtain ⟨c, hc, a, b, rfl⟩ := hV
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact weylPhases_smul (hC.2 a b) hc
  | succ k ih =>
    refine ⟨mul_mem (mul_mem hC.1 hV.1) (Unitary.star_mem hC.1), fun a b => ?_⟩
    have hCs := clifford_star_mem hC
    have hW : star C * piWeyl N ι a b * C ∈ weylPhases N ι := by
      have := hCs.2 a b
      rwa [star_star] at this
    have hCC : C * star C = 1 := (mem_unitaryGroup_iff).mp hC.1
    have e : C * V * star C * piWeyl N ι a b * star (C * V * star C) =
        C * (V * (star C * piWeyl N ι a b * C) * star V) * star C := by
      simp only [star_mul, star_star, Matrix.mul_assoc]
    rw [e]
    exact ih (conj_mem_of_mem_weylPhases hV hW)

/-- For `k ≥ 1`, left multiplication by a Clifford preserves `𝒞_{k+1}`. -/
theorem clifford_mul_mem_succ {C : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
    (hC : C ∈ cliffordLevel N ι 1) {k : ℕ} {U : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
    (hU : U ∈ cliffordLevel N ι (k + 1)) : C * U ∈ cliffordLevel N ι (k + 1) := by
  refine ⟨mul_mem hC.1 hU.1, fun a b => ?_⟩
  rw [star_mul, show C * U * piWeyl N ι a b * (star U * star C) =
    C * (U * piWeyl N ι a b * star U) * star C by simp only [Matrix.mul_assoc]]
  exact clifford_conj_mem hC k (hU.2 a b)

/-- For `k ≥ 1`, right multiplication by a Clifford preserves `𝒞_{k+1}`. -/
theorem mul_clifford_mem_succ {C : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
    (hC : C ∈ cliffordLevel N ι 1) {k : ℕ} {U : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
    (hU : U ∈ cliffordLevel N ι (k + 1)) : U * C ∈ cliffordLevel N ι (k + 1) := by
  refine ⟨mul_mem hU.1 hC.1, fun a b => ?_⟩
  rw [star_mul, show U * C * piWeyl N ι a b * (star C * star U) =
    U * (C * piWeyl N ι a b * star C) * star U by simp only [Matrix.mul_assoc]]
  exact conj_mem_of_mem_weylPhases hU (hC.2 a b)

/-- `C U C'` with Cliffords `C`, `C'` stays in `𝒞_{k+1}` for `k ≥ 1`. -/
theorem clifford_sandwich_mem {C C' U : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
    (hC : C ∈ cliffordLevel N ι 1) (hC' : C' ∈ cliffordLevel N ι 1) {k : ℕ}
    (hU : U ∈ cliffordLevel N ι (k + 1)) : C * U * C' ∈ cliffordLevel N ι (k + 1) :=
  mul_clifford_mem_succ hC' (clifford_mul_mem_succ hC hU)

/-- The Fourier matrix of `(ℤ/N)^ι` is a Clifford. -/
theorem piFourier_mem_cliffordLevel_one : piFourier N ι ∈ cliffordLevel N ι 1 := by
  refine ⟨piFourier_mem_unitaryGroup N, fun a b => ?_⟩
  rw [star_eq_conjTranspose, piFourier_mul_piWeyl_mul_conjTranspose]
  exact weylPhases_smul (piWeyl_mem_weylPhases _ _) (norm_stdAddChar N _)

theorem piWeyl_mem_cliffordLevel (k : ℕ) (a b : ι → ZMod N) :
    piWeyl N ι a b ∈ cliffordLevel N ι k :=
  weylPhases_subset_cliffordLevel k (piWeyl_mem_weylPhases a b)

end Hierarchy

end NLQC.Math
