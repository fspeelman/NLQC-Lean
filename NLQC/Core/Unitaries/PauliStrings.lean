module

public import NLQC.Core.Channels.PiChannels

@[expose] public section

/-!
# Pauli strings, Bell states and Clifford unitaries on qubit registers

A register of qubits labelled by a finite type `ι` has basis `ι → Fin 2`.

* `zsign k = (-1)^k` and `dot z c = Σ_i z_i c_i` over `Fin 2`.
* `pauli x z = X^x Z^z`: `|c⟩ ↦ (-1)^{z·c} |c + x⟩`. Products (`pauli_mul`), adjoints
  (`pauli_conjTranspose`), transposes, unitarity.
* `sum_zsign_dot`: character orthogonality `Σ_b (-1)^{b·c} = 2^n [c = 0]`.
* `bellN a b`: the Bell state `(X^a Z^b ⊗ 1)|Φ⟩`, `|Φ⟩ = 2^{-n/2} Σ_c |c, c⟩`; an
  orthonormal basis (`bellN_complete`).
* `IsClifford U`: `U` is unitary and conjugation by `U` and by `U†` maps Pauli strings to
  Pauli strings up to phases. Closed under products and adjoints.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

/-! ### Signs and dot products over `Fin 2` -/

/-- `(-1)^k` for `k : Fin 2`. -/
def zsign (k : Fin 2) : ℂ := if k = 0 then 1 else -1

@[simp] theorem zsign_zero : zsign 0 = 1 := rfl

@[simp] theorem zsign_one : zsign 1 = -1 := rfl

theorem zsign_add (a b : Fin 2) : zsign (a + b) = zsign a * zsign b := by
  fin_cases a <;> fin_cases b <;> simp [zsign]

theorem zsign_mul_self (a : Fin 2) : zsign a * zsign a = 1 := by
  fin_cases a <;> simp [zsign]

theorem star_zsign (a : Fin 2) : star (zsign a) = zsign a := by
  fin_cases a <;> simp [zsign]

theorem fin2_add_self (a : Fin 2) : a + a = 0 := by
  fin_cases a <;> rfl

theorem zsign_sum {α : Type} (s : Finset α) (f : α → Fin 2) :
    zsign (∑ a ∈ s, f a) = ∏ a ∈ s, zsign (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zsign_add, ih]

section Strings

variable {ι : Type}

theorem add_self_eq_zero' (x : ι → Fin 2) : x + x = 0 := by
  funext i
  exact fin2_add_self (x i)

theorem eq_add_iff_eq_add {a b c : ι → Fin 2} : a = b + c ↔ c = a + b := by
  constructor
  · rintro rfl
    rw [add_comm b c, add_assoc, add_self_eq_zero', add_zero]
  · rintro rfl
    rw [add_comm a b, ← add_assoc, add_self_eq_zero', zero_add]

theorem add_add_cancel' (a b : ι → Fin 2) : a + b + b = a := by
  rw [add_assoc, add_self_eq_zero', add_zero]

variable [Fintype ι]

/-- The dot product `z · c` over `Fin 2`. -/
def dot (z c : ι → Fin 2) : Fin 2 := ∑ i, z i * c i

theorem dot_add_left (z z' c : ι → Fin 2) : dot (z + z') c = dot z c + dot z' c := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_add_right (z c c' : ι → Fin 2) : dot z (c + c') = dot z c + dot z c' := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_comm (z c : ι → Fin 2) : dot z c = dot c z := by
  simp [dot, mul_comm]

@[simp] theorem dot_zero_left (c : ι → Fin 2) : dot 0 c = 0 := by
  simp [dot]

@[simp] theorem dot_zero_right (c : ι → Fin 2) : dot c 0 = 0 := by
  simp [dot]

theorem zsign_dot_eq_prod (b c : ι → Fin 2) : zsign (dot b c) = ∏ i, zsign (b i * c i) :=
  zsign_sum _ _

variable [DecidableEq ι]

/-- **Character orthogonality**: `Σ_b (-1)^{b · c} = 2^n [c = 0]`. -/
theorem sum_zsign_dot (c : ι → Fin 2) :
    ∑ b : ι → Fin 2, zsign (dot b c) = if c = 0 then (Fintype.card (ι → Fin 2) : ℂ) else 0 := by
  simp only [zsign_dot_eq_prod]
  rw [← Fintype.prod_sum (fun i β => zsign (β * c i))]
  have h : ∀ i, ∑ β : Fin 2, zsign (β * c i) = if c i = 0 then 2 else 0 := fun i => by
    generalize c i = t
    fin_cases t <;> simp [Fin.sum_univ_two, zsign]
  simp only [h]
  by_cases hc : c = 0
  · subst hc
    simp
  · simp only [hc, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp only [show ¬ c i = 0 from hi, ↓reduceIte])

/-! ### Pauli strings -/

/-- The Pauli string `X^x Z^z`: `|c⟩ ↦ (-1)^{z·c} |c + x⟩`. -/
def pauli (x z : ι → Fin 2) : Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  fun c c' => if c = c' + x then zsign (dot z c') else 0

omit [DecidableEq ι] in
theorem pauli_apply (x z c c' : ι → Fin 2) :
    pauli x z c c' = if c = c' + x then zsign (dot z c') else 0 := rfl

omit [DecidableEq ι] in
theorem pauli_apply' (x z c c' : ι → Fin 2) :
    pauli x z c c' = if x = c + c' then zsign (dot z c') else 0 := by
  rw [pauli_apply]
  have : c = c' + x ↔ x = c + c' := by rw [eq_add_iff_eq_add]
  simp only [this]

theorem pauli_mul (x z x' z' : ι → Fin 2) :
    pauli x z * pauli x' z' = zsign (dot z x') • pauli (x + x') (z + z') := by
  ext c c'
  simp only [Matrix.mul_apply, pauli_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, zero_mul,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single (c' + x')]
  · have e : c' + x' + x = c' + (x + x') := by abel
    simp only [↓reduceIte, e]
    split_ifs
    · rw [dot_add_right, zsign_add, dot_add_left, zsign_add]
      ring
    · rfl
  · intro d _ hd
    simp [hd]
  · simp

omit [DecidableEq ι] in
theorem pauli_zero : pauli (0 : ι → Fin 2) 0 = 1 := by
  ext c c'
  simp [pauli_apply, Matrix.one_apply]

omit [DecidableEq ι] in
theorem pauli_conjTranspose (x z : ι → Fin 2) :
    (pauli x z)ᴴ = zsign (dot z x) • pauli x z := by
  ext c c'
  simp only [Matrix.conjTranspose_apply, pauli_apply', Matrix.smul_apply, smul_eq_mul]
  rw [add_comm c' c]
  split_ifs with h
  · subst h
    rw [star_zsign, add_comm, dot_add_right, zsign_add]
    linear_combination (-zsign (dot z c)) * zsign_mul_self (dot z c')
  · simp

omit [DecidableEq ι] in
theorem pauli_transpose (x z : ι → Fin 2) :
    (pauli x z)ᵀ = zsign (dot z x) • pauli x z := by
  have h : (pauli x z)ᵀ = (pauli x z)ᴴ := by
    ext c c'
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, pauli_apply]
    split_ifs <;> simp [star_zsign]
  rw [h, pauli_conjTranspose]

theorem pauli_conjTranspose_mul_self (x z : ι → Fin 2) : (pauli x z)ᴴ * pauli x z = 1 := by
  rw [pauli_conjTranspose, Matrix.smul_mul, pauli_mul, smul_smul, zsign_mul_self,
    add_self_eq_zero', add_self_eq_zero', pauli_zero, one_smul]

theorem pauli_mul_conjTranspose_self (x z : ι → Fin 2) : pauli x z * (pauli x z)ᴴ = 1 := by
  rw [pauli_conjTranspose, Matrix.mul_smul, pauli_mul, smul_smul, zsign_mul_self,
    add_self_eq_zero', add_self_eq_zero', pauli_zero, one_smul]

/-! ### Bell states -/

/-- `2^{-n/2}`. -/
noncomputable def bellScale (ι : Type) [Fintype ι] [DecidableEq ι] : ℂ :=
  ((Real.sqrt (Fintype.card (ι → Fin 2)))⁻¹ : ℂ)

theorem bellScale_mul_self : bellScale ι * bellScale ι = (Fintype.card (ι → Fin 2) : ℂ)⁻¹ := by
  rw [bellScale, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

theorem star_bellScale : star (bellScale ι) = bellScale ι := by
  rw [bellScale, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]

/-- The Bell state `(X^a Z^b ⊗ 1)|Φ⟩` on two copies of the register. -/
noncomputable def bellN (a b : ι → Fin 2) : (ι → Fin 2) × (ι → Fin 2) → ℂ :=
  fun p => pauli a b p.1 p.2 * bellScale ι

/-- **The Bell states are an orthonormal basis.** -/
theorem bellN_complete (p p' : (ι → Fin 2) × (ι → Fin 2)) :
    ∑ ab : (ι → Fin 2) × (ι → Fin 2), bellN ab.1 ab.2 p * star (bellN ab.1 ab.2 p') =
      if p = p' then 1 else 0 := by
  obtain ⟨c, d⟩ := p
  obtain ⟨c', d'⟩ := p'
  have hs := bellScale_mul_self (ι := ι)
  have hN : (Fintype.card (ι → Fin 2) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : ∀ a b : ι → Fin 2, bellN a b (c, d) * star (bellN a b (c', d')) =
      if a = c + d then (if a = c' + d' then zsign (dot b (d + d')) *
        (Fintype.card (ι → Fin 2) : ℂ)⁻¹ else 0) else 0 := by
    intro a b
    simp only [bellN, pauli_apply', star_mul', star_bellScale]
    split_ifs
    · rw [dot_add_right, zsign_add, star_zsign, ← hs]
      ring
    all_goals simp
  rw [Fintype.sum_prod_type]
  simp only [key]
  rw [Finset.sum_eq_single (c + d) (fun a _ ha => by simp [ha]) (by simp)]
  simp only [↓reduceIte]
  by_cases h2 : c + d = c' + d'
  · simp only [h2, ↓reduceIte]
    rw [← Finset.sum_mul, sum_zsign_dot]
    by_cases h3 : d = d'
    · subst h3
      have : c = c' := by rw [← add_add_cancel' c d, h2, add_add_cancel']
      simp [add_self_eq_zero', this]
    · have h4 : ¬ d + d' = 0 := fun h => h3 (by
        rw [← add_zero d, ← h, ← add_assoc, add_self_eq_zero', zero_add])
      simp [h4, h3]
  · have : ¬ (c = c' ∧ d = d') := by
      rintro ⟨rfl, rfl⟩
      exact h2 rfl
    simp [h2, Prod.ext_iff, this]

/-! ### Clifford unitaries -/

/-- **A Clifford unitary**: `U` is unitary, and conjugation by `U` and by `U†` maps every Pauli
string to a multiple of a Pauli string (the normalizer of the Pauli group). -/
def IsClifford (U : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    (∀ x z : ι → Fin 2, ∃ (c : ℂ) (x' z' : ι → Fin 2), U * pauli x z * Uᴴ = c • pauli x' z') ∧
    (∀ x z : ι → Fin 2, ∃ (c : ℂ) (x' z' : ι → Fin 2), Uᴴ * pauli x z * U = c • pauli x' z')

theorem isClifford_one : IsClifford (1 : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) :=
  ⟨by simp, by simp, fun x z => ⟨1, x, z, by simp⟩, fun x z => ⟨1, x, z, by simp⟩⟩

theorem IsClifford.conjTranspose {U : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hU : IsClifford U) :
    IsClifford Uᴴ := by
  obtain ⟨h1, h2, h3, h4⟩ := hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [conjTranspose_conjTranspose]
  · rwa [conjTranspose_conjTranspose]
  · simpa only [conjTranspose_conjTranspose] using h4
  · simpa only [conjTranspose_conjTranspose] using h3

theorem IsClifford.mul {U V : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hU : IsClifford U)
    (hV : IsClifford V) : IsClifford (U * V) := by
  obtain ⟨hU1, hU2, hU3, hU4⟩ := hU
  obtain ⟨hV1, hV2, hV3, hV4⟩ := hV
  refine ⟨?_, ?_, fun x z => ?_, fun x z => ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU1, Matrix.one_mul, hV1]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV2, Matrix.one_mul, hU2]
  · obtain ⟨c, x', z', h⟩ := hV3 x z
    obtain ⟨c', x'', z'', h'⟩ := hU3 x' z'
    refine ⟨c * c', x'', z'', ?_⟩
    calc U * V * pauli x z * (U * V)ᴴ = U * (V * pauli x z * Vᴴ) * Uᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = c • (U * pauli x' z' * Uᴴ) := by
          rw [h, Matrix.mul_smul, Matrix.smul_mul]
      _ = (c * c') • pauli x'' z'' := by rw [h', smul_smul]
  · obtain ⟨c, x', z', h⟩ := hU4 x z
    obtain ⟨c', x'', z'', h'⟩ := hV4 x' z'
    refine ⟨c * c', x'', z'', ?_⟩
    calc (U * V)ᴴ * pauli x z * (U * V) = Vᴴ * (Uᴴ * pauli x z * U) * V := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = c • (Vᴴ * pauli x' z' * V) := by
          rw [h, Matrix.mul_smul, Matrix.smul_mul]
      _ = (c * c') • pauli x'' z'' := by rw [h', smul_smul]

/-- **Phases are unimodular**: if a unitary conjugates a Pauli string to `c • P`, then
`|c| = 1`. -/
theorem phase_unimodular {U : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hU : U * Uᴴ = 1)
    (hU' : Uᴴ * U = 1) {x z x' z' : ι → Fin 2} {c : ℂ}
    (h : U * pauli x z * Uᴴ = c • pauli x' z') : star c * c = 1 := by
  have h1 : (U * pauli x z * Uᴴ)ᴴ * (U * pauli x z * Uᴴ) = 1 := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul, ← Matrix.mul_assoc (pauli x z)ᴴ,
      pauli_conjTranspose_mul_self, Matrix.one_mul, hU]
  rw [h, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    pauli_conjTranspose_mul_self] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simpa using h2

/-- The phase of `U P_{x,z} U† = c • P_{x',z'}`. -/
noncomputable def IsClifford.phase {U : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hU : IsClifford U)
    (x z : ι → Fin 2) : ℂ :=
  (hU.2.2.1 x z).choose

/-- The `X` part of `U P_{x,z} U†`. -/
noncomputable def IsClifford.xpart {U : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hU : IsClifford U)
    (x z : ι → Fin 2) : ι → Fin 2 :=
  (hU.2.2.1 x z).choose_spec.choose

/-- The `Z` part of `U P_{x,z} U†`. -/
noncomputable def IsClifford.zpart {U : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hU : IsClifford U)
    (x z : ι → Fin 2) : ι → Fin 2 :=
  (hU.2.2.1 x z).choose_spec.choose_spec.choose

theorem IsClifford.conj_eq {U : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hU : IsClifford U)
    (x z : ι → Fin 2) :
    U * pauli x z * Uᴴ = hU.phase x z • pauli (hU.xpart x z) (hU.zpart x z) :=
  (hU.2.2.1 x z).choose_spec.choose_spec.choose_spec

theorem IsClifford.phase_unimodular {U : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hU : IsClifford U)
    (x z : ι → Fin 2) : star (hU.phase x z) * hU.phase x z = 1 :=
  NLQC.Core.phase_unimodular hU.2.1 hU.1 (hU.conj_eq x z)

end Strings

end NLQC.Core
