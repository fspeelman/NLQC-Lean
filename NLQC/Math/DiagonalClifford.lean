module

public import NLQC.Math.CliffordHierarchy

@[expose] public section

/-!
# Diagonal gates in the Clifford hierarchy

For a unimodular `d : (ι → ℤ/N) → ℂ` let `D = diag(d)` and `Δ_a d (x) = d(x) d̄(x - a)`
(`diagShift`). Then `D W(a, b) D† = diag(Δ_a d) W(a, b)`
(`diagonal_mul_piWeyl_mul_star`), and since every level is closed under multiplication by
Weyl phases:

* **Recursion** (`diagonal_mem_cliffordLevel_succ_iff`): `D ∈ 𝒞_{k+2}` iff
  `diag(Δ_a d) ∈ 𝒞_{k+1}` for every `a`.
* **The diagonal part of every level is a group** (`diagonal_mul_mem_cliffordLevel`,
  `diagonal_star_mem_cliffordLevel`): `Δ_a(d d') = Δ_a d · Δ_a d'` and `Δ_a d̄ = conj Δ_a d`.
  (The whole level `𝒞_k`, `k ≥ 3`, is not closed under products.)
* **Weyl-phase diagonals** (`diagonal_mem_weylPhases_iff`): `d = c χ(b · x)`.
* **Qubit phase ratios** (`ratio_pow_eq_one`, `N = 2`): if `diag(d) ∈ 𝒞_{k+1}` then every ratio
  `d(x) d̄(0)` is a `2^{k+1}`-th root of unity; applied to `Δ_a d`, the second differences
  `d(x) d̄(x+a) d̄(0) d(a)` of a gate in `𝒞_{k+2}` are `2^{k+1}`-th roots of unity
  (`secondRatio_pow_eq_one`). These give lower bounds on the level of explicit gates.
-/

namespace NLQC.Math

open Matrix Complex FourierMonomial

variable {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Δ_a d (x) = d(x) d̄(x - a)`. -/
def diagShift (d : (ι → ZMod N) → ℂ) (a : ι → ZMod N) : (ι → ZMod N) → ℂ :=
  fun x => d x * star (d (x - a))

/-- Unimodular vectors. -/
def IsUnimodular (d : (ι → ZMod N) → ℂ) : Prop := ∀ x, ‖d x‖ = 1

omit [NeZero N] [Fintype ι] [DecidableEq ι] in
theorem IsUnimodular.diagShift {d : (ι → ZMod N) → ℂ} (hd : IsUnimodular d) (a : ι → ZMod N) :
    IsUnimodular (diagShift d a) := fun x => by
  rw [NLQC.Math.diagShift, norm_mul, norm_star, hd, hd, one_mul]

omit [NeZero N] [Fintype ι] [DecidableEq ι] in
theorem IsUnimodular.mul {d d' : (ι → ZMod N) → ℂ} (hd : IsUnimodular d)
    (hd' : IsUnimodular d') : IsUnimodular (d * d') := fun x => by
  rw [Pi.mul_apply, norm_mul, hd, hd', one_mul]

omit [NeZero N] [Fintype ι] [DecidableEq ι] in
theorem IsUnimodular.star {d : (ι → ZMod N) → ℂ} (hd : IsUnimodular d) :
    IsUnimodular (star d) := fun x => by
  rw [Pi.star_apply, norm_star, hd]

theorem diagonal_mem_unitaryGroup {d : (ι → ZMod N) → ℂ} (hd : IsUnimodular d) :
    diagonal d ∈ unitaryGroup (ι → ZMod N) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext x
  rw [Pi.star_apply, mul_comm, IsMonomialUnitary.star_mul_self_of_norm (hd x)]

/-- `D W(a, b) D† = diag(Δ_a d) W(a, b)`. -/
theorem diagonal_mul_piWeyl_mul_star (d : (ι → ZMod N) → ℂ) (a b : ι → ZMod N) :
    diagonal d * piWeyl N ι a b * star (diagonal d) =
      diagonal (diagShift d a) * piWeyl N ι a b := by
  ext i j
  rw [star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal, diagonal_mul, diagonal_mul,
    piWeyl_apply, diagShift]
  by_cases h : i = j + a
  · rw [ite_eq_left h, show i - a = j by rw [h]; abel, Pi.star_apply]
    ring
  · rw [ite_eq_right h]
    ring

/-- **The diagonal recursion**: `diag(d) ∈ 𝒞_{k+2} ↔ ∀ a, diag(Δ_a d) ∈ 𝒞_{k+1}`. -/
theorem diagonal_mem_cliffordLevel_succ_iff {d : (ι → ZMod N) → ℂ} (hd : IsUnimodular d)
    (k : ℕ) :
    diagonal d ∈ cliffordLevel N ι (k + 1) ↔
      ∀ a, diagonal (diagShift d a) ∈ cliffordLevel N ι k := by
  constructor
  · intro h a
    have h1 := h.2 a 0
    rw [diagonal_mul_piWeyl_mul_star] at h1
    have h2 := mul_weylPhases_mem h1 (weylPhases_star (piWeyl_mem_weylPhases a 0))
    rwa [Matrix.mul_assoc, (mem_unitaryGroup_iff).mp (piWeyl_mem_unitaryGroup a 0),
      Matrix.mul_one] at h2
  · intro h
    refine ⟨diagonal_mem_unitaryGroup hd, fun a b => ?_⟩
    rw [diagonal_mul_piWeyl_mul_star]
    exact mul_weylPhases_mem (h a) (piWeyl_mem_weylPhases a b)

/-- `X^a diag(e) X^{-a} = diag(e(· - a))`. -/
theorem piWeyl_mul_diagonal_mul_star (a : ι → ZMod N) (e : (ι → ZMod N) → ℂ) :
    piWeyl N ι a 0 * diagonal e * star (piWeyl N ι a 0) = diagonal fun x => e (x - a) := by
  ext x x'
  rw [star_eq_conjTranspose, Matrix.mul_assoc, piWeyl_mul_apply, mul_conjTranspose_piWeyl_apply]
  simp only [zero_dotProduct, AddChar.map_zero_eq_one, one_mul, star_one, mul_one,
    diagonal_apply, sub_left_inj]

omit [NeZero N] [Fintype ι] [DecidableEq ι] in
theorem diagShift_add {d : (ι → ZMod N) → ℂ} (hd : IsUnimodular d) (a b x : ι → ZMod N) :
    diagShift d (a + b) x = diagShift d a x * diagShift d b (x - a) := by
  simp only [diagShift]
  have h := IsMonomialUnitary.star_mul_self_of_norm (hd (x - a))
  rw [show x - a - b = x - (a + b) by abel]
  linear_combination (-(d x * star (d (x - (a + b))))) * h


theorem diagonal_mul_mem_cliffordLevel (k : ℕ) {d d' : (ι → ZMod N) → ℂ} (hd : IsUnimodular d)
    (hd' : IsUnimodular d') (h : diagonal d ∈ cliffordLevel N ι k)
    (h' : diagonal d' ∈ cliffordLevel N ι k) : diagonal (d * d') ∈ cliffordLevel N ι k := by
  induction k generalizing d d' with
  | zero =>
    have := weylPhases_mul h h'
    rwa [diagonal_mul_diagonal] at this
  | succ k ih =>
    rw [diagonal_mem_cliffordLevel_succ_iff (hd.mul hd')]
    rw [diagonal_mem_cliffordLevel_succ_iff hd] at h
    rw [diagonal_mem_cliffordLevel_succ_iff hd'] at h'
    intro a
    have e : diagShift (d * d') a = diagShift d a * diagShift d' a := by
      funext x
      simp only [diagShift, Pi.mul_apply, star_mul']
      ring
    rw [e]
    exact ih (hd.diagShift a) (hd'.diagShift a) (h a) (h' a)

/-- **Adjoints of diagonal gates of a level stay in the level.** -/
theorem diagonal_star_mem_cliffordLevel (k : ℕ) {d : (ι → ZMod N) → ℂ} (hd : IsUnimodular d)
    (h : diagonal d ∈ cliffordLevel N ι k) : diagonal (star d) ∈ cliffordLevel N ι k := by
  induction k generalizing d with
  | zero =>
    have := weylPhases_star h
    rwa [star_eq_conjTranspose, diagonal_conjTranspose] at this
  | succ k ih =>
    rw [diagonal_mem_cliffordLevel_succ_iff hd.star]
    rw [diagonal_mem_cliffordLevel_succ_iff hd] at h
    intro a
    have e : diagShift (star d) a = star (diagShift d a) := by
      funext x
      simp only [diagShift, Pi.star_apply, star_mul', star_star]
    rw [e]
    exact ih (hd.diagShift a) (h a)

/-- **Single sites suffice**: if `diag(Δ_{e_i} d) ∈ 𝒞_{k+1}` for every site `i` then
`diag(d) ∈ 𝒞_{k+2}`. (`Δ_{a+b} d = Δ_a d · X^a (Δ_b d) X^{-a}`.) -/
theorem diagonal_mem_cliffordLevel_succ_of_single {d : (ι → ZMod N) → ℂ} (hd : IsUnimodular d)
    (k : ℕ) (h : ∀ i, diagonal (diagShift d (Pi.single i 1)) ∈ cliffordLevel N ι k) :
    diagonal d ∈ cliffordLevel N ι (k + 1) := by
  rw [diagonal_mem_cliffordLevel_succ_iff hd]
  let P : (ι → ZMod N) → Prop := fun a => diagonal (diagShift d a) ∈ cliffordLevel N ι k
  have h0 : P 0 := by
    have : diagShift d 0 = 1 := by
      funext x
      simp only [diagShift, sub_zero, Pi.one_apply]
      rw [mul_comm]
      exact IsMonomialUnitary.star_mul_self_of_norm (hd x)
    simp only [P, this]
    exact one_mem_cliffordLevel k
  have hadd : ∀ a b, P a → P b → P (a + b) := by
    intro a b ha hb
    have hshift : diagonal (fun x => diagShift d b (x - a)) ∈ cliffordLevel N ι k := by
      rw [← piWeyl_mul_diagonal_mul_star]
      exact clifford_conj_mem (piWeyl_mem_cliffordLevel 1 a 0) k hb
    have e : diagShift d (a + b) = diagShift d a * fun x => diagShift d b (x - a) := by
      funext x
      rw [diagShift_add hd, Pi.mul_apply]
    show diagonal (diagShift d (a + b)) ∈ _
    rw [e]
    exact diagonal_mul_mem_cliffordLevel k (hd.diagShift a) (fun x => (hd.diagShift b) _) ha
      hshift
  have hnsmul : ∀ (m : ℕ) a, P a → P (m • a) := by
    intro m a ha
    induction m with
    | zero => rw [zero_smul]; exact h0
    | succ m ih => rw [succ_nsmul]; exact hadd _ _ ih ha
  intro a
  have ha : a = ∑ i, (a i).val • (Pi.single i 1 : ι → ZMod N) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · intro i _ hij
      rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hij), smul_zero]
    · simp
  rw [ha]
  have : ∀ s : Finset ι, P (∑ i ∈ s, (a i).val • (Pi.single i 1 : ι → ZMod N)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact h0
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact hadd _ _ (hnsmul _ _ (h j)) ih
  exact this Finset.univ

theorem star_diagonal_mem_cliffordLevel (k : ℕ) {d : (ι → ZMod N) → ℂ} (hd : IsUnimodular d)
    (h : diagonal d ∈ cliffordLevel N ι k) : star (diagonal d) ∈ cliffordLevel N ι k := by
  rw [star_eq_conjTranspose, diagonal_conjTranspose]
  exact diagonal_star_mem_cliffordLevel k hd h

omit [DecidableEq ι] in
/-- **Weyl-phase diagonals** are the characters times a phase: `d(x) = c χ(b · x)`. -/
theorem diagonal_mem_weylPhases_iff {d : (ι → ZMod N) → ℂ} (hd : IsUnimodular d) :
    diagonal d ∈ weylPhases N ι ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ b : ι → ZMod N, ∀ x, d x = c * ZMod.stdAddChar (b ⬝ᵥ x) := by
  constructor
  · rintro ⟨c, hc, a, b, hab⟩
    have ha : a = 0 := by
      by_contra ha
      have h0 := congrFun (congrFun hab 0) 0
      rw [diagonal_apply_eq, Matrix.smul_apply, piWeyl_apply, ite_eq_right (by
        intro h; apply ha; simpa using h.symm), smul_zero] at h0
      have := hd 0
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    subst ha
    refine ⟨c, hc, b, fun x => ?_⟩
    have := congrFun (congrFun hab x) x
    rwa [diagonal_apply_eq, Matrix.smul_apply, piWeyl_apply, add_zero, ite_eq_left rfl,
      smul_eq_mul] at this
  · rintro ⟨c, hc, b, hb⟩
    refine ⟨c, hc, 0, b, ?_⟩
    ext x y
    rw [Matrix.smul_apply, piWeyl_apply, add_zero, smul_eq_mul, diagonal_apply]
    by_cases h : x = y
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, hb]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-! ### Qubit phase ratios -/

section Qubit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem stdAddChar_zmod_two_sq (t : ZMod 2) : (ZMod.stdAddChar t : ℂ) ^ 2 = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, two_nsmul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]

/-- **Qubit phase ratios**: if `diag(d) ∈ 𝒞_{k+1}` then `(d(x) d̄(0))^{2^{k+1}} = 1`. -/
theorem ratio_pow_eq_one (k : ℕ) {d : (ι → ZMod 2) → ℂ} (hd : IsUnimodular d)
    (h : diagonal d ∈ cliffordLevel 2 ι k) (x : ι → ZMod 2) :
    (d x * star (d 0)) ^ (2 ^ (k + 1)) = 1 := by
  induction k generalizing d x with
  | zero =>
    obtain ⟨c, hc, b, hb⟩ := (diagonal_mem_weylPhases_iff hd).mp h
    have hcc : c * star c = 1 := by
      rw [mul_comm]
      exact IsMonomialUnitary.star_mul_self_of_norm hc
    rw [hb x, hb 0, dotProduct_zero, AddChar.map_zero_eq_one, mul_one, zero_add, pow_one,
      mul_comm c, mul_assoc, hcc, mul_one, stdAddChar_zmod_two_sq]
  | succ k ih =>
    rw [diagonal_mem_cliffordLevel_succ_iff hd] at h
    have := ih (hd.diagShift x) (h x) x
    have e1 : diagShift d x x * star (diagShift d x 0) = (d x * star (d 0)) ^ 2 := by
      simp only [diagShift, sub_self, zero_sub, star_mul', star_star]
      rw [show -x = x from funext fun i => ZMod.neg_eq_self_mod_two (x i)]
      ring
    rw [e1, ← pow_mul, ← pow_succ'] at this
    exact this

/-- **Second differences**: if `diag(d) ∈ 𝒞_{k+2}` then
`(d(x) d̄(x + a) d̄(0) d(a))^{2^{k+1}} = 1`. -/
theorem secondRatio_pow_eq_one (k : ℕ) {d : (ι → ZMod 2) → ℂ} (hd : IsUnimodular d)
    (h : diagonal d ∈ cliffordLevel 2 ι (k + 1)) (a x : ι → ZMod 2) :
    (d x * star (d (x + a)) * star (d 0) * d a) ^ (2 ^ (k + 1)) = 1 := by
  have h1 := ratio_pow_eq_one k (hd.diagShift a)
    ((diagonal_mem_cliffordLevel_succ_iff hd k).mp h a) x
  have hneg : ∀ y : ι → ZMod 2, -y = y := fun y => funext fun i => ZMod.neg_eq_self_mod_two _
  have e : diagShift d a x * star (diagShift d a 0) =
      d x * star (d (x + a)) * star (d 0) * d a := by
    simp only [diagShift, star_mul', star_star, sub_eq_add_neg, hneg, zero_add]
    ring
  rwa [e] at h1

end Qubit

end NLQC.Math
