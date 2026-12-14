module

public import NLQC.Core.RepTheory.TranspositionClassSum
public import NLQC.Core.PBT.PortBasedOperatorResource

@[expose] public section

/-!
# The Gram operator of port-based teleportation in the hole picture
-/

namespace NLQC.RepTheory

open Matrix NLQC.Math NLQC.Core.PortBased Equiv
open scoped Kronecker ComplexOrder MatrixOrder

variable {α : Type} [Fintype α] [DecidableEq α] {m : ℕ}

/-! ### Factor permutations: entries of products -/

section FactorPerm

variable {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}

theorem mul_factorPermMat_apply {ι : Type*} (M : Matrix ι (Fin n → β) ℂ)
    (σ : Perm (Fin n)) (p : ι) (z : Fin n → β) :
    (M * factorPermMat (α := β) σ) p z = M p (fun i => z (σ.symm i)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i => z (σ.symm i))]
  · simp [factorPermMat_apply]
  · intro q _ hq
    simp [factorPermMat_apply, hq]
  · simp

theorem factorPermMat_mul_apply {ι : Type*} (M : Matrix (Fin n → β) ι ℂ)
    (σ : Perm (Fin n)) (z : Fin n → β) (p : ι) :
    (factorPermMat (α := β) σ * M) z p = M (fun i => z (σ i)) p := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i => z (σ i))]
  · simp [factorPermMat_apply]
  · intro q _ hq
    have : ¬ z = fun i => q (σ.symm i) := by
      rintro rfl
      exact hq (by simp)
    simp [factorPermMat_apply, this]
  · simp

theorem factorPermMat_mem_unitaryGroup (σ : Perm (Fin n)) :
    (factorPermMat σ : Matrix (Fin n → β) (Fin n → β) ℂ) ∈ unitaryGroup (Fin n → β) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_factorPermMat,
    factorPermMat_mul, mul_inv_cancel, factorPermMat_one]

theorem factorPermMat_conjTranspose_mul_self (σ : Perm (Fin n)) :
    (factorPermMat σ : Matrix (Fin n → β) (Fin n → β) ℂ)ᴴ * factorPermMat σ = 1 := by
  rw [conjTranspose_factorPermMat, factorPermMat_mul, inv_mul_cancel, factorPermMat_one]

theorem factorPermMat_swap_mul_self (i j : Fin n) :
    (factorPermMat (swap i j) : Matrix (Fin n → β) (Fin n → β) ℂ) * factorPermMat (swap i j) =
      1 := by
  rw [factorPermMat_mul, swap_mul_self, factorPermMat_one]

omit [Fintype β] in
theorem conjTranspose_factorPermMat_swap (i j : Fin n) :
    (factorPermMat (swap i j) : Matrix (Fin n → β) (Fin n → β) ℂ)ᴴ = factorPermMat (swap i j) := by
  rw [conjTranspose_factorPermMat, swap_inv]

end FactorPerm

/-! ### Hole words -/

/-- Words with a hole: `none` marks the port, `some a` a letter. -/
abbrev HoleWord (α : Type) (m : ℕ) : Type := Fin (m + 1) → Option α

/-- The hole word with the hole at port `0` and the letters `w` elsewhere. -/
def holeCons (w : Fin m → α) : HoleWord α m := Fin.cons none fun j => some (w j)

omit [Fintype α] [DecidableEq α] in
theorem holeCons_injective : Function.Injective (holeCons (α := α) (m := m)) := by
  intro w w' h
  funext j
  have := congrFun h j.succ
  simpa [holeCons] using this

omit [Fintype α] [DecidableEq α] in
theorem holeCons_zero (w : Fin m → α) : holeCons w 0 = none := rfl

omit [Fintype α] [DecidableEq α] in
theorem holeCons_succ (w : Fin m → α) (j : Fin m) : holeCons w j.succ = some (w j) := rfl

omit [Fintype α] [DecidableEq α] in
theorem holeCons_ne_none {w : Fin m → α} {k : Fin (m + 1)} (hk : k ≠ 0) :
    holeCons w k ≠ none := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk
  simp [holeCons_succ]

omit [Fintype α] [DecidableEq α] in
theorem holeCons_comp_liftPerm (w : Fin m → α) (τ : Perm (Fin m)) :
    (fun i => holeCons w (liftPerm m τ i)) = holeCons fun j => w (τ j) := by
  funext k
  cases k using Fin.cases with
  | zero => rw [liftPerm_apply_zero]; rfl
  | succ j => rw [liftPerm_apply_succ]; rfl

/-- `ι₀ : w ↦ |none :: w⟩`, the rest of port `0`. -/
def holeEmbed : Matrix (HoleWord α m) (Fin m → α) ℂ :=
  Matrix.of fun z w => if z = holeCons w then 1 else 0

set_option hygiene false in
/-- `ρ σ`: the factor permutation `σ` on hole words. -/
local notation "ρ" => factorPermMat (α := Option α)

set_option hygiene false in
/-- `ι₀`: the rest of port `0`. -/
local notation "ι₀" => holeEmbed (α := α) (m := m)

set_option hygiene false in
/-- `π τ`: the factor permutation `τ` on `Fin m → α`. -/
local notation "π" => factorPermMat (α := α)

theorem holeEmbed_conj_apply (M : Matrix (HoleWord α m) (HoleWord α m) ℂ) (w w' : Fin m → α) :
    (ι₀ᴴ * M * ι₀) w w' =
      M (holeCons w) (holeCons w') := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (holeCons w')]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (holeCons w)]
    · simp [holeEmbed]
    · intro z _ hz
      simp [holeEmbed, hz]
    · simp
  · intro z _ hz
    simp [holeEmbed, hz]
  · simp

theorem holeEmbed_conjTranspose_mul_self :
    ι₀ᴴ * ι₀ = 1 := by
  have h := holeEmbed_conj_apply (α := α) (m := m) 1
  rw [Matrix.mul_one] at h
  ext w w'
  simp only [h, Matrix.one_apply, holeCons_injective.eq_iff]

/-- `π(lift τ) ι₀ = ι₀ π(τ)`. -/
theorem factorPermMat_liftPerm_mul_holeEmbed (τ : Perm (Fin m)) :
    ρ (liftPerm m τ) * ι₀ =
      ι₀ * π τ := by
  ext z w
  rw [factorPermMat_mul_apply, mul_factorPermMat_apply]
  simp only [holeEmbed, of_apply]
  have key : ((fun i => z (liftPerm m τ i)) = holeCons w) ↔
      (z = holeCons fun i => w (τ.symm i)) := by
    constructor
    · intro h
      have h2 := congrArg (fun y : HoleWord α m => fun i => y (liftPerm m τ⁻¹ i)) h
      simp only [holeCons_comp_liftPerm] at h2
      change z = holeCons fun j => w (τ⁻¹ j)
      rw [← h2]
      funext i
      simp only [← Perm.mul_apply, ← map_mul, Perm.inv_def]
      rw [show τ * τ.symm = 1 from mul_inv_cancel τ, map_one]
      rfl
    · rintro rfl
      rw [holeCons_comp_liftPerm]
      simp
  simp only [key]

/-- `ι₀† π(σ) ι₀ = 0` unless `σ` fixes the port `0`. -/
theorem holeEmbed_conj_factorPermMat_eq_zero {σ : Perm (Fin (m + 1))} (hσ : σ 0 ≠ 0) :
    ι₀ᴴ * ρ σ * ι₀ = 0 := by
  ext w w'
  rw [holeEmbed_conj_apply, factorPermMat_apply, Matrix.zero_apply]
  have : ¬ holeCons w = fun i => holeCons w' (σ.symm i) := by
    intro h
    have := congrFun h (σ 0)
    simp only [symm_apply_apply, holeCons_zero] at this
    exact holeCons_ne_none hσ this
  simp [this]

/-- The rests of different ports are orthogonal: `ι₀† π(0 i) π(0 j) ι₀ = δᵢⱼ`. -/
theorem holeEmbed_conj_swap_mul_swap (i j : Fin (m + 1)) :
    ι₀ᴴ *
        (ρ (swap 0 i) * ρ (swap 0 j)) * ι₀ =
      if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [factorPermMat_swap_mul_self, Matrix.mul_one, holeEmbed_conjTranspose_mul_self]
  · rw [factorPermMat_mul]
    refine holeEmbed_conj_factorPermMat_eq_zero ?_
    rw [Perm.mul_apply, swap_apply_left]
    by_cases hj : j = 0
    · subst hj
      rw [swap_apply_left]
      exact h
    · rw [swap_apply_of_ne_of_ne hj (Ne.symm h)]
      exact hj

/-! ### Induced operators -/

/-- `Ind B = ∑ᵢ π(0 i) ι₀ B ι₀† π(0 i)`: the operator `B` on the rest of each port. -/
noncomputable def holeInd (B : Matrix (Fin m → α) (Fin m → α) ℂ) :
    Matrix (HoleWord α m) (HoleWord α m) ℂ :=
  ∑ i : Fin (m + 1), ρ (swap 0 i) * ι₀ * B *
    ι₀ᴴ * ρ (swap 0 i)

@[simp]
theorem holeInd_zero : holeInd (0 : Matrix (Fin m → α) (Fin m → α) ℂ) = 0 := by
  simp [holeInd]

theorem holeInd_add (B B' : Matrix (Fin m → α) (Fin m → α) ℂ) :
    holeInd (B + B') = holeInd B + holeInd B' := by
  simp only [holeInd, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem holeInd_smul (c : ℂ) (B : Matrix (Fin m → α) (Fin m → α) ℂ) :
    holeInd (c • B) = c • holeInd B := by
  simp only [holeInd, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem holeInd_sum {ι : Type*} (s : Finset ι) (B : ι → Matrix (Fin m → α) (Fin m → α) ℂ) :
    holeInd (∑ k ∈ s, B k : Matrix (Fin m → α) (Fin m → α) ℂ) = ∑ k ∈ s, holeInd (B k) := by
  simp only [holeInd, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

theorem holeInd_mul_swap_mul_holeEmbed (B : Matrix (Fin m → α) (Fin m → α) ℂ)
    (i : Fin (m + 1)) :
    holeInd B * (ρ (swap 0 i) * ι₀) =
      ρ (swap 0 i) * ι₀ * B := by
  rw [holeInd, Matrix.sum_mul, Finset.sum_eq_single i]
  · have h := holeEmbed_conj_swap_mul_swap (α := α) i i
    simp only [↓reduceIte] at h
    calc ρ (swap 0 i) * ι₀ * B * ι₀ᴴ * ρ (swap 0 i) *
          (ρ (swap 0 i) * ι₀)
        = ρ (swap 0 i) * ι₀ * B *
            (ι₀ᴴ * (ρ (swap 0 i) * ρ (swap 0 i)) * ι₀) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_one]
  · intro j _ hj
    have h := holeEmbed_conj_swap_mul_swap (α := α) j i
    simp only [hj, ↓reduceIte] at h
    calc ρ (swap 0 j) * ι₀ * B * ι₀ᴴ * ρ (swap 0 j) *
          (ρ (swap 0 i) * ι₀)
        = ρ (swap 0 j) * ι₀ * B *
            (ι₀ᴴ * (ρ (swap 0 j) * ρ (swap 0 i)) * ι₀) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero]
  · simp

theorem holeInd_mul_holeEmbed (B : Matrix (Fin m → α) (Fin m → α) ℂ) :
    holeInd B * ι₀ = ι₀ * B := by
  have h := holeInd_mul_swap_mul_holeEmbed B 0
  rw [swap_self, ← Perm.one_def, factorPermMat_one] at h
  simpa using h

theorem holeInd_mul (B B' : Matrix (Fin m → α) (Fin m → α) ℂ) :
    holeInd B * holeInd B' = holeInd (B * B') := by
  conv_lhs => enter [2]; unfold holeInd
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc holeInd B * (ρ (swap 0 i) * ι₀ * B' * ι₀ᴴ *
        ρ (swap 0 i))
      = holeInd B * (ρ (swap 0 i) * ι₀) * B' * ι₀ᴴ *
          ρ (swap 0 i) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [holeInd_mul_swap_mul_holeEmbed]; simp only [Matrix.mul_assoc]

theorem conjTranspose_holeInd (B : Matrix (Fin m → α) (Fin m → α) ℂ) :
    (holeInd B)ᴴ = holeInd Bᴴ := by
  simp only [holeInd, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_factorPermMat_swap, Matrix.mul_assoc]

/-- An element of `S_{m+1}` moving `0` to `σ i`, conjugated back: `(0 σi) σ (0 i)` fixes `0`. -/
theorem exists_liftPerm_eq (σ : Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    ∃ τ : Perm (Fin m), swap 0 (σ i) * σ * swap 0 i = liftPerm m τ := by
  obtain ⟨⟨p, τ⟩, h⟩ := swap_mul_liftPerm_bijective.2 (swap 0 (σ i) * σ * swap 0 i)
  simp only at h
  have hp : p = 0 := by
    have h0 := congrArg (fun g : Perm (Fin (m + 1)) => g 0) h
    simp only [Perm.mul_apply, liftPerm_apply_zero, swap_apply_left] at h0
    rw [swap_apply_right] at h0
    exact h0
  subst hp
  exact ⟨τ, by rw [← h, swap_self, ← Perm.one_def, one_mul]⟩

/-- **Induced operators commute with the permutations of the ports** when `B` commutes with the
permutations of the rest. -/
theorem factorPermMat_mul_holeInd {B : Matrix (Fin m → α) (Fin m → α) ℂ}
    (hB : ∀ τ : Perm (Fin m), π τ * B = B * π τ)
    (σ : Perm (Fin (m + 1))) :
    ρ σ * holeInd B = holeInd B * ρ σ := by
  have hterm (i : Fin (m + 1)) :
      ρ σ * (ρ (swap 0 i) * ι₀ * B *
        ι₀ᴴ * ρ (swap 0 i)) =
      ρ (swap 0 (σ i)) * ι₀ * B * ι₀ᴴ *
        ρ (swap 0 (σ i)) * ρ σ := by
    obtain ⟨τ, hτ⟩ := exists_liftPerm_eq σ i
    have h1 : σ * swap 0 i = swap 0 (σ i) * liftPerm m τ := by
      rw [← hτ, ← mul_assoc, ← mul_assoc, swap_mul_self, one_mul]
    have h2 : swap 0 (σ i) * σ = liftPerm m τ * swap 0 i := by
      rw [← hτ, mul_assoc, swap_mul_self, mul_one]
    have hl : ι₀ᴴ *
        ρ (liftPerm m τ) = π τ * ι₀ᴴ := by
      have := congrArg conjTranspose (factorPermMat_liftPerm_mul_holeEmbed (α := α) τ⁻¹)
      simpa [conjTranspose_mul, conjTranspose_factorPermMat, map_inv] using this
    calc ρ σ * (ρ (swap 0 i) * ι₀ * B *
          ι₀ᴴ * ρ (swap 0 i))
        = ρ (swap 0 (σ i)) *
            (ρ (liftPerm m τ) * ι₀) * B *
            ι₀ᴴ * ρ (swap 0 i) := by
          simp only [← Matrix.mul_assoc]
          rw [factorPermMat_mul σ (swap 0 i), h1, ← factorPermMat_mul]
      _ = ρ (swap 0 (σ i)) * ι₀ * (π τ * B) *
            ι₀ᴴ * ρ (swap 0 i) := by
          rw [factorPermMat_liftPerm_mul_holeEmbed]; simp only [Matrix.mul_assoc]
      _ = ρ (swap 0 (σ i)) * ι₀ * B *
            (π τ * ι₀ᴴ) * ρ (swap 0 i) := by
          rw [hB]; simp only [Matrix.mul_assoc]
      _ = ρ (swap 0 (σ i)) * ι₀ * B * ι₀ᴴ *
            ρ (swap 0 (σ i)) * ρ σ := by
          have h3 : ι₀ᴴ * ρ (swap 0 (σ i)) * ρ σ =
              π τ * ι₀ᴴ * ρ (swap 0 i) := by
            rw [Matrix.mul_assoc, factorPermMat_mul, h2, ← factorPermMat_mul, ← Matrix.mul_assoc,
              hl]
          simp only [Matrix.mul_assoc] at h3 ⊢
          rw [h3]
  rw [holeInd, Matrix.mul_sum, Matrix.sum_mul]
  simp only [hterm]
  exact Fintype.sum_equiv σ _ _ fun i => rfl

/-! ### One-hole words -/

/-- The number of holes of a word. -/
def holeCount {n : ℕ} (z : Fin n → Option α) : ℕ := (Finset.univ.filter fun j => z j = none).card

/-- Fill every hole of `z` with `c`. -/
def fillHole {n : ℕ} (c : α) (z : Fin n → Option α) : Fin n → α := fun j => (z j).getD c

omit [Fintype α] [DecidableEq α] in
theorem holeCount_comp_perm {n : ℕ} (z : Fin n → Option α) (σ : Perm (Fin n)) :
    holeCount (fun i => z (σ i)) = holeCount z := by
  unfold holeCount
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp σ (fun j => if z j = none then 1 else 0)

omit [Fintype α] [DecidableEq α] in
theorem holeCount_holeCons (w : Fin m → α) : holeCount (holeCons w) = 1 := by
  unfold holeCount
  rw [Finset.card_eq_one]
  refine ⟨0, Finset.ext fun k => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hk
    by_contra hk0
    exact holeCons_ne_none hk0 hk
  · rintro rfl
    rfl

omit [Fintype α] [DecidableEq α] in
theorem fillHole_holeCons (c : α) (w : Fin m → α) : fillHole c (holeCons w) = Fin.cons c w := by
  funext k
  cases k using Fin.cases with
  | zero => rfl
  | succ j => rfl

omit [Fintype α] [DecidableEq α] in
/-- A word has exactly one hole, at `i`, iff `z i = none` and every other letter is present. -/
theorem holeCount_eq_one_iff {n : ℕ} (z : Fin n → Option α) :
    holeCount z = 1 ↔ ∃ i, z i = none ∧ ∀ l, l ≠ i → z l ≠ none := by
  unfold holeCount
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have hmem (l : Fin n) : z l = none ↔ l = i := by
      have := Finset.ext_iff.mp hi l
      simpa using this
    exact ⟨i, (hmem i).mpr rfl, fun l hl hz => hl ((hmem l).mp hz)⟩
  · rintro ⟨i, hi, hl⟩
    refine ⟨i, Finset.ext fun l => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hz => by_contra fun h => hl l h hz, fun h => h ▸ hi⟩

/-! ### The port embedding `J` -/

/-- **The port embedding** `J (c, a) z = [z has one hole and a = z filled with c]`: the column of a
one-hole word with hole `i` and letters `w` is `|vᵢ,w⟩`. -/
noncomputable def portEmbed : Matrix (Alice α (m + 1)) (HoleWord α m) ℂ :=
  Matrix.of fun p z => if holeCount z = 1 ∧ p.2 = fillHole p.1 z then 1 else 0

/-- The columns of `J` at port `0`: `J₀ (c, a) w = [a = c :: w]`. -/
noncomputable def portEmbedHead : Matrix (Alice α (m + 1)) (Fin m → α) ℂ :=
  Matrix.of fun p w => if p.2 = Fin.cons p.1 w then 1 else 0

theorem one_kronecker_mul_apply {n : ℕ} {ι : Type*} (σ : Perm (Fin n))
    (M : Matrix (Alice α n) ι ℂ) (p : Alice α n) (z : ι) :
    (((1 : Matrix α α ℂ) ⊗ₖ factorPermMat (α := α) σ) * M) p z =
      M (p.1, fun i => p.2 (σ i)) z := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single (fun i => p.2 (σ i))]
    · simp [kroneckerMap_apply, factorPermMat_apply]
    · intro b _ hb
      have : ¬ p.2 = fun i => b (σ.symm i) := by
        intro h
        exact hb (funext fun i => by simp [h])
      simp [kroneckerMap_apply, factorPermMat_apply, this]
    · simp
  · intro c _ hc
    simp [kroneckerMap_apply, Ne.symm hc]
  · simp

/-- **`J` intertwines the port permutations**: `J π(σ) = (𝟙 ⊗ π(σ)) J`. -/
theorem portEmbed_mul_factorPermMat (σ : Perm (Fin (m + 1))) :
    portEmbed (α := α) * ρ σ = ((1 : Matrix α α ℂ) ⊗ₖ π σ) * portEmbed := by
  ext p z
  rw [mul_factorPermMat_apply, one_kronecker_mul_apply]
  simp only [portEmbed, of_apply]
  have h1 : holeCount (fun i => z (σ.symm i)) = holeCount z := holeCount_comp_perm z σ.symm
  have h2 : (p.2 = fillHole p.1 fun i => z (σ.symm i)) ↔
      ((fun i => p.2 (σ i)) = fillHole p.1 z) := by
    constructor
    · intro h
      funext i
      rw [h]
      simp [fillHole]
    · intro h
      funext i
      have := congrFun h (σ.symm i)
      simpa [fillHole] using this
  rw [h1, if_congr (and_congr_right fun _ => h2) rfl rfl]

omit [Fintype α] in
theorem one_kronecker_sum_smul {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (A : ι → Matrix (Fin n → α) (Fin n → α) ℂ) :
    (1 : Matrix α α ℂ) ⊗ₖ (∑ k ∈ s, c k • A k) = ∑ k ∈ s, c k • ((1 : Matrix α α ℂ) ⊗ₖ A k) := by
  ext p q
  simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **`J` intertwines the isotypic projectors**: `J P_λ^{(Option α)} = (𝟙 ⊗ P_λ^{(α)}) J`. -/
theorem portEmbed_mul_isotypicProj (lam : (m + 1).Partition) :
    portEmbed (α := α) * isotypicProj (Option α) lam =
      ((1 : Matrix α α ℂ) ⊗ₖ isotypicProj α lam) * portEmbed := by
  rw [isotypicProj_def, isotypicProj_def, one_kronecker_sum_smul, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, portEmbed_mul_factorPermMat]

theorem portEmbed_mul_holeEmbed : portEmbed (α := α) * ι₀ = portEmbedHead := by
  ext p w
  rw [Matrix.mul_apply, Finset.sum_eq_single (holeCons w)]
  · simp [portEmbed, portEmbedHead, holeEmbed, holeCount_holeCons, fillHole_holeCons]
  · intro z _ hz
    simp [holeEmbed, hz]
  · simp

/-- `J₀† (𝟙 ⊗ Y) J₀ = Tr₁ Y`. -/
theorem portEmbedHead_conj (Y : Matrix (Fin (m + 1) → α) (Fin (m + 1) → α) ℂ) :
    (portEmbedHead (α := α))ᴴ * ((1 : Matrix α α ℂ) ⊗ₖ Y) * portEmbedHead = ptraceHead Y := by
  have hR (p : Alice α (m + 1)) (w' : Fin m → α) :
      (((1 : Matrix α α ℂ) ⊗ₖ Y) * portEmbedHead (α := α) (m := m)) p w' =
        Y p.2 (Fin.cons p.1 w') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
    · rw [Finset.sum_eq_single (Fin.cons p.1 w')]
      · simp [kroneckerMap_apply, portEmbedHead]
      · intro b _ hb
        simp [portEmbedHead, hb]
      · simp
    · intro c _ hc
      simp [kroneckerMap_apply, Ne.symm hc]
    · simp
  ext w w'
  rw [Matrix.mul_assoc, Matrix.mul_apply, ptraceHead_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (Fin.cons c w), hR]
  · simp [portEmbedHead]
  · intro b _ hb
    simp [portEmbedHead, hb]
  · simp

/-! ### One-hole words as a sum over ports -/

theorem holeEmbed_sector_apply (i : Fin (m + 1)) (z z' : HoleWord α m) :
    (ρ (swap 0 i) * ι₀ * ι₀ᴴ * ρ (swap 0 i)) z z' =
      if z = z' ∧ z i = none ∧ ∀ l, l ≠ i → z l ≠ none then 1 else 0 := by
  set s := swap (0 : Fin (m + 1)) i
  have hA (y : HoleWord α m) (w : Fin m → α) :
      (ρ s * ι₀) y w = if (fun k => y (s k)) = holeCons w then 1 else 0 := by
    rw [factorPermMat_mul_apply]; rfl
  have hB : ι₀ᴴ * ρ s = (ρ s * ι₀)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_factorPermMat_swap]
  rw [Matrix.mul_assoc, hB, Matrix.mul_apply]
  simp only [conjTranspose_apply, hA]
  -- the word `z ∘ s` has its hole at `0` iff `z` has its hole at `i`
  have hiff (y : HoleWord α m) : (∃ w, (fun k => y (s k)) = holeCons w) ↔
      (y i = none ∧ ∀ l, l ≠ i → y l ≠ none) := by
    constructor
    · rintro ⟨w, hw⟩
      have h0 := congrFun hw 0
      simp only [s, swap_apply_left, holeCons_zero] at h0
      refine ⟨h0, fun l hl hyl => ?_⟩
      have hsl : s l ≠ 0 := by
        simp only [s]
        intro h
        exact hl ((swap_apply_eq_iff.mp h).trans (swap_apply_left 0 i))
      have := congrFun hw (s l)
      simp only [s, swap_apply_self] at this
      exact holeCons_ne_none hsl (this ▸ hyl)
    · rintro ⟨hi, hl⟩
      have hne (j : Fin m) : s j.succ ≠ i := by
        simp only [s]
        intro h
        exact Fin.succ_ne_zero j ((swap_apply_eq_iff.mp h).trans (swap_apply_right 0 i))
      refine ⟨fun j => (y (s j.succ)).get (Option.isSome_iff_ne_none.mpr (hl _ (hne j))),
        funext fun k => ?_⟩
      cases k using Fin.cases with
      | zero => simp [s, hi, holeCons_zero]
      | succ j => simp [holeCons_succ]
  by_cases hz : ∃ w, (fun k => z (s k)) = holeCons w
  · obtain ⟨w₀, hw₀⟩ := hz
    have hcond := (hiff z).mp ⟨w₀, hw₀⟩
    have hzz : (fun k => z' (s k)) = holeCons w₀ ↔ z = z' := by
      rw [← hw₀]
      constructor
      · intro h
        funext k
        have := congrFun h (s k)
        simpa [s, swap_apply_self] using this.symm
      · rintro rfl
        rfl
    rw [Finset.sum_eq_single w₀]
    · simp only [hw₀, ↓reduceIte, hzz, one_mul]
      by_cases h : z = z'
      · subst h
        simp only [hcond, true_and, ↓reduceIte]
        rw [ite_eq_left (fun l hl => hcond.2 l hl), star_one]
      · simp [h]
    · intro w _ hw
      have : ¬ (fun k => z (s k)) = holeCons w := by
        rw [hw₀]
        exact fun h => hw (holeCons_injective h).symm
      simp [this]
    · simp
  · have hcond : ¬ (z i = none ∧ ∀ l, l ≠ i → z l ≠ none) := fun h => hz ((hiff z).mpr h)
    rw [Finset.sum_eq_zero fun w _ => by simp [show ¬ (fun k => z (s k)) = holeCons w from
      fun h => hz ⟨w, h⟩]]
    simp [hcond]

/-- **One-hole words are the sum of the port sectors**: `Ind 𝟙 = diag[z has one hole]`. -/
theorem holeInd_one :
    holeInd (1 : Matrix (Fin m → α) (Fin m → α) ℂ) =
      diagonal fun z : HoleWord α m => if holeCount z = 1 then 1 else 0 := by
  ext z z'
  rw [holeInd, Matrix.sum_apply]
  simp only [Matrix.mul_one, holeEmbed_sector_apply, diagonal_apply]
  by_cases hzz : z = z'
  · subst hzz
    simp only [true_and, ↓reduceIte]
    by_cases h1 : holeCount z = 1
    · obtain ⟨i, hi, hl⟩ := (holeCount_eq_one_iff z).mp h1
      have hc : z i = none ∧ ∀ l, l ≠ i → z l ≠ none := ⟨hi, hl⟩
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left_iff.mpr (fun h => absurd hc h), ite_eq_left_iff.mpr (fun h => absurd h1 h)]
      · intro j _ hj
        have : ¬ (z j = none ∧ ∀ l, l ≠ j → z l ≠ none) := fun h => hl j hj h.1
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero fun j _ => ?_]
      · simp [h1]
      · have : ¬ (z j = none ∧ ∀ l, l ≠ j → z l ≠ none) := fun h =>
          h1 ((holeCount_eq_one_iff z).mpr ⟨j, h⟩)
        simp [this]
  · simp [hzz]

/-- `J` vanishes off the one-hole words: `J · Ind 𝟙 = J`. -/
theorem portEmbed_mul_holeInd_one :
    portEmbed (α := α) (m := m) * holeInd 1 = portEmbed := by
  rw [holeInd_one]
  ext p z
  rw [mul_diagonal]
  by_cases h : holeCount z = 1
  · simp [h]
  · simp [portEmbed, h]

/-- The columns of `J` at port `i`: `J π(0 i) ι₀ = (𝟙 ⊗ π(0 i)) J₀`. -/
theorem portEmbed_mul_swap_mul_holeEmbed (i : Fin (m + 1)) :
    portEmbed (α := α) * (ρ (swap 0 i) * ι₀) =
      ((1 : Matrix α α ℂ) ⊗ₖ π (swap 0 i)) * portEmbedHead := by
  rw [← Matrix.mul_assoc, portEmbed_mul_factorPermMat, Matrix.mul_assoc, portEmbed_mul_holeEmbed]

omit [Fintype α] in
theorem conjTranspose_one_kronecker {n : ℕ} (A : Matrix (Fin n → α) (Fin n → α) ℂ) :
    ((1 : Matrix α α ℂ) ⊗ₖ A)ᴴ = (1 : Matrix α α ℂ) ⊗ₖ Aᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_one]

/-- **The Gram operator** `G = J†J` of the port vectors. -/
noncomputable def portGram : Matrix (HoleWord α m) (HoleWord α m) ℂ :=
  (portEmbed (α := α) (m := m))ᴴ * portEmbed

/-- **The Gram operator at port `0`**: `G ι₀ = d ι₀ + ∑_j π(0, j+1) ι₀`, the Jucys–Murphy element
of port `0`. -/
theorem portGram_mul_holeEmbed :
    portGram (α := α) (m := m) * ι₀ =
      (Fintype.card α : ℂ) • ι₀ + ∑ j : Fin m, ρ (swap 0 j.succ) * ι₀ := by
  have hJ : (portEmbed (α := α) (m := m))ᴴ = holeInd 1 * (portEmbed (α := α) (m := m))ᴴ := by
    conv_lhs => rw [← portEmbed_mul_holeInd_one]
    rw [conjTranspose_mul, conjTranspose_holeInd, conjTranspose_one]
  have hterm (i : Fin (m + 1)) :
      ρ (swap 0 i) * ι₀ * (1 : Matrix (Fin m → α) (Fin m → α) ℂ) * ι₀ᴴ * ρ (swap 0 i) *
          (portEmbed (α := α) (m := m))ᴴ * portEmbedHead =
        ρ (swap 0 i) * ι₀ * ptraceHead (π (swap 0 i)) := by
    have h1 : ι₀ᴴ * ρ (swap 0 i) * (portEmbed (α := α) (m := m))ᴴ =
        (portEmbedHead (α := α) (m := m))ᴴ * ((1 : Matrix α α ℂ) ⊗ₖ π (swap 0 i)) := by
      have := congrArg conjTranspose (portEmbed_mul_swap_mul_holeEmbed (α := α) (m := m) i)
      simp only [conjTranspose_mul, conjTranspose_factorPermMat_swap,
        conjTranspose_one_kronecker] at this
      simpa [Matrix.mul_assoc] using this
    rw [Matrix.mul_one, ← portEmbedHead_conj]
    have h1' := congrArg (· * portEmbedHead (α := α) (m := m)) h1
    simp only [Matrix.mul_assoc] at h1' ⊢
    rw [h1']
  unfold portGram
  rw [Matrix.mul_assoc, portEmbed_mul_holeEmbed, hJ, Matrix.mul_assoc, holeInd,
    Matrix.sum_mul]
  simp only [← Matrix.mul_assoc] at hterm ⊢
  simp only [hterm]
  rw [Fin.sum_univ_succ, swap_self, ← Perm.one_def, factorPermMat_one, factorPermMat_one,
    ptraceHead_one, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ptraceHead_factorPermMat_swap_succ, Matrix.mul_one]

/-- `G` commutes with the port permutations. -/
theorem portGram_mul_factorPermMat_comm (σ : Perm (Fin (m + 1))) :
    portGram (α := α) (m := m) * ρ σ = ρ σ * portGram := by
  have h1 : portGram (α := α) (m := m) * ρ σ =
      (portEmbed (α := α) (m := m))ᴴ * ((1 : Matrix α α ℂ) ⊗ₖ π σ) * portEmbed := by
    rw [portGram, Matrix.mul_assoc, portEmbed_mul_factorPermMat, Matrix.mul_assoc]
  have h2 : ρ σ * portGram (α := α) (m := m) =
      (portEmbed (α := α) (m := m))ᴴ * ((1 : Matrix α α ℂ) ⊗ₖ π σ) * portEmbed := by
    have h := congrArg conjTranspose (portEmbed_mul_factorPermMat (α := α) (m := m) σ⁻¹)
    simp only [conjTranspose_mul, conjTranspose_factorPermMat, inv_inv,
      conjTranspose_one_kronecker] at h
    rw [portGram, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  rw [h1, h2]

/-- A linear combination of port permutations commutes with `G`. -/
theorem portGram_mul_groupAct_comm (f : Perm (Fin (m + 1)) → ℂ) :
    portGram (α := α) (m := m) * groupAct (factorPermHom (Option α) (m + 1)) f =
      groupAct (factorPermHom (Option α) (m + 1)) f * portGram := by
  simp only [groupAct, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    factorPermHom_apply, portGram_mul_factorPermMat_comm]

theorem portGram_mul_isotypicProj_comm (lam : (m + 1).Partition) :
    portGram (α := α) (m := m) * isotypicProj (Option α) lam =
      isotypicProj (Option α) lam * portGram :=
  portGram_mul_groupAct_comm _

/-! ### The eigenvalues of the Gram operator -/

/-- The transposition class sum on hole words. -/
noncomputable def holeSwapSum : Matrix (HoleWord α m) (HoleWord α m) ℂ :=
  groupAct (factorPermHom (Option α) (m + 1)) fun σ => (swapPairCount σ : ℂ)

/-- The transposition class sum on `Fin m → α`. -/
noncomputable def restSwapSum : Matrix (Fin m → α) (Fin m → α) ℂ :=
  groupAct (factorPermHom α m) fun σ => (swapPairCount σ : ℂ)

/-- `T ι₀ = 2 ∑_j π(0, j+1) ι₀ + ι₀ T'`: transpositions moving port `0`, and those of the rest. -/
theorem holeSwapSum_mul_holeEmbed :
    holeSwapSum (α := α) (m := m) * ι₀ =
      (2 : ℂ) • (∑ j : Fin m, ρ (swap 0 j.succ) * ι₀) + ι₀ * restSwapSum := by
  rw [holeSwapSum, restSwapSum, groupAct_swapPairCount, groupAct_swapPairCount]
  have h1 (x y : Fin (m + 1)) : (if x = y then 0 else ρ (swap x y)) * ι₀ =
      if x = y then 0 else ρ (swap x y) * ι₀ := by
    split_ifs <;> simp
  have h2 (x y : Fin m) : ι₀ * (if x = y then 0 else π (swap x y)) =
      if x = y then 0 else ι₀ * π (swap x y) := by
    split_ifs <;> simp
  simp only [factorPermHom_apply, Matrix.sum_mul, Matrix.mul_sum, h1, h2]
  rw [sum_swap_succ (fun g => ρ g * ι₀)]
  simp only [factorPermMat_liftPerm_mul_holeEmbed, two_smul]

/-- The eigenvalue of `G` on the block `(λ, μ)`: `g_{λμ} = d + (c_λ - c_μ)/2`, with `c` the
scalars of the transposition class sums. -/
noncomputable def gramEigen (d : ℕ) (lam : (m + 1).Partition) (mu : m.Partition) : ℂ :=
  (d : ℂ) + ((classScalar swapPairCount lam : ℂ) - (classScalar swapPairCount mu : ℂ)) / 2

theorem isotypicProj_mul_holeSwapSum (lam : (m + 1).Partition) :
    isotypicProj (Option α) lam * holeSwapSum (α := α) (m := m) =
      (classScalar swapPairCount lam : ℂ) • isotypicProj (Option α) lam := by
  rw [← classSum_mul_isotypicProj swapPairCount_conj lam, holeSwapSum]
  simp only [groupAct, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    factorPermHom_apply, isotypicProj_mul_factorPermMat_comm]

/-- **`G` on the block `(λ, μ)` at port `0`**: `G P_λ ι₀ P_μ = g_{λμ} P_λ ι₀ P_μ`. -/
theorem portGram_mul_isotypicProj_holeEmbed (lam : (m + 1).Partition) (mu : m.Partition) :
    portGram (α := α) (m := m) * (isotypicProj (Option α) lam * ι₀ * isotypicProj α mu) =
      gramEigen (Fintype.card α) lam mu •
        (isotypicProj (Option α) lam * ι₀ * isotypicProj α mu) := by
  have hT := holeSwapSum_mul_holeEmbed (α := α) (m := m)
  have hS : ∑ j : Fin m, ρ (swap 0 j.succ) * ι₀ =
      (1 / 2 : ℂ) • (holeSwapSum (α := α) (m := m) * ι₀ - ι₀ * restSwapSum) := by
    rw [hT, add_sub_cancel_right, smul_smul]
    norm_num
  have hR : restSwapSum * isotypicProj α mu =
      (classScalar swapPairCount mu : ℂ) • isotypicProj α mu :=
    classSum_mul_isotypicProj swapPairCount_conj mu
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, portGram_mul_isotypicProj_comm, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc portGram, portGram_mul_holeEmbed, hS]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc, hR]
  simp only [← Matrix.mul_assoc, isotypicProj_mul_holeSwapSum, Matrix.smul_mul]
  rw [gramEigen]
  module

/-- The blocks `R_{λμ} = P_λ · Ind P_μ`. -/
noncomputable def gramBlock (lam : (m + 1).Partition) (mu : m.Partition) :
    Matrix (HoleWord α m) (HoleWord α m) ℂ :=
  isotypicProj (Option α) lam * holeInd (isotypicProj α mu)

theorem gramBlock_eq_sum (lam : (m + 1).Partition) (mu : m.Partition) :
    gramBlock (α := α) lam mu = ∑ i : Fin (m + 1), ρ (swap 0 i) *
      (isotypicProj (Option α) lam * ι₀ * isotypicProj α mu) * ι₀ᴴ * ρ (swap 0 i) := by
  rw [gramBlock, holeInd, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Matrix.mul_assoc, isotypicProj_mul_factorPermMat_comm]

/-- **`G` is a scalar on each block**: `G R_{λμ} = g_{λμ} R_{λμ}`. -/
theorem portGram_mul_gramBlock (lam : (m + 1).Partition) (mu : m.Partition) :
    portGram (α := α) (m := m) * gramBlock lam mu =
      gramEigen (Fintype.card α) lam mu • gramBlock lam mu := by
  rw [gramBlock_eq_sum, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hX := portGram_mul_isotypicProj_holeEmbed (α := α) lam mu
  have e1 : portGram (α := α) (m := m) * (ρ (swap 0 i) *
      (isotypicProj (Option α) lam * ι₀ * isotypicProj α mu) * ι₀ᴴ * ρ (swap 0 i)) =
      ρ (swap 0 i) * (portGram (α := α) (m := m) *
        (isotypicProj (Option α) lam * ι₀ * isotypicProj α mu)) * ι₀ᴴ * ρ (swap 0 i) := by
    simp only [← Matrix.mul_assoc]
    rw [portGram_mul_factorPermMat_comm]
  rw [e1, hX]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-! ### The blocks `R_{λμ}` -/

theorem isotypicProj_mul_holeInd_comm (lam : (m + 1).Partition) (mu : m.Partition) :
    isotypicProj (Option α) lam * holeInd (isotypicProj α mu) =
      holeInd (isotypicProj α mu) * isotypicProj (Option α) lam := by
  rw [isotypicProj_def, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, factorPermMat_mul_holeInd]
  intro τ
  exact (isotypicProj_mul_factorPermMat_comm mu τ).symm

theorem factorPermMat_mul_gramBlock (lam : (m + 1).Partition) (mu : m.Partition)
    (σ : Perm (Fin (m + 1))) :
    ρ σ * gramBlock lam mu = gramBlock lam mu * ρ σ := by
  rw [gramBlock, ← Matrix.mul_assoc, ← isotypicProj_mul_factorPermMat_comm, Matrix.mul_assoc,
    factorPermMat_mul_holeInd (fun τ => (isotypicProj_mul_factorPermMat_comm mu τ).symm),
    Matrix.mul_assoc]

theorem isHermitian_gramBlock (lam : (m + 1).Partition) (mu : m.Partition) :
    (gramBlock (α := α) lam mu).IsHermitian := by
  rw [IsHermitian, gramBlock, conjTranspose_mul, conjTranspose_holeInd,
    (isHermitian_isotypicProj (α := α) mu).eq, (isHermitian_isotypicProj (α := Option α) lam).eq,
    ← isotypicProj_mul_holeInd_comm]

theorem gramBlock_mul (lam lam' : (m + 1).Partition) (mu mu' : m.Partition) :
    gramBlock (α := α) lam mu * gramBlock lam' mu' =
      if lam = lam' ∧ mu = mu' then gramBlock lam mu else 0 := by
  rw [gramBlock, gramBlock, Matrix.mul_assoc, ← Matrix.mul_assoc (holeInd _),
    ← isotypicProj_mul_holeInd_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, isotypicProj_mul,
    Matrix.mul_assoc, holeInd_mul, isotypicProj_mul]
  by_cases h1 : lam = lam' <;> by_cases h2 : mu = mu' <;> simp [h1, h2]

theorem sum_gramBlock :
    ∑ lam : (m + 1).Partition, ∑ mu : m.Partition, gramBlock (α := α) lam mu = holeInd 1 := by
  simp only [gramBlock, ← Matrix.mul_sum, ← holeInd_sum, ← Matrix.sum_mul, sum_isotypicProj,
    Matrix.one_mul]

/-! ### Restriction to the rest of port `0` -/

open scoped Classical in
/-- **Restriction of central idempotents**: `e_λ(lift τ) = ∑_{ν ⊏ λ} f^λ/((m+1) f^ν) e_ν(τ)`. -/
theorem isotypicCoeff_liftPerm (lam : (m + 1).Partition) (τ : Perm (Fin m)) :
    isotypicCoeff lam (liftPerm m τ) = ∑ nu : m.Partition,
      (if (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition nu) then
        (spechtDim lam : ℚ) / ((m + 1) * spechtDim nu) else 0) * isotypicCoeff nu τ := by
  simp only [isotypicCoeff, spechtChar_liftPerm, Int.cast_sum, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun nu _ => ?_
  have hf : (spechtDim nu : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (spechtDim_pos nu).ne'
  rw [Nat.factorial_succ]
  change (spechtDim lam : ℚ) * _ / _ = (spechtDim lam : ℚ) / _ * ((spechtDim nu : ℚ) * _ / _)
  push_cast
  field_simp

open scoped Classical in
/-- **The isotypic projectors of hole words seen from the rest of port `0`**:
`ι₀† P_λ ι₀ = ∑_{ν ⊏ λ} f^λ/((m+1) f^ν) P_ν`. -/
theorem holeEmbed_conj_isotypicProj (lam : (m + 1).Partition) :
    ι₀ᴴ * isotypicProj (Option α) lam * ι₀ = ∑ nu : m.Partition,
      ((if (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition nu) then
        (spechtDim lam : ℚ) / ((m + 1) * spechtDim nu) else 0 : ℚ) : ℂ) • isotypicProj α nu := by
  have hterm (p : Fin (m + 1)) (τ : Perm (Fin m)) :
      ι₀ᴴ * ρ (swap 0 p * liftPerm m τ) * ι₀ = if p = 0 then π τ else 0 := by
    rw [← factorPermMat_mul]
    simp only [Matrix.mul_assoc]
    rw [factorPermMat_liftPerm_mul_holeEmbed]
    simp only [← Matrix.mul_assoc]
    split_ifs with hp
    · subst hp
      rw [swap_self, ← Perm.one_def, factorPermMat_one, Matrix.mul_one,
        holeEmbed_conjTranspose_mul_self, Matrix.one_mul]
    · rw [holeEmbed_conj_factorPermMat_eq_zero (by rw [swap_apply_left]; exact hp),
        Matrix.zero_mul]
  rw [isotypicProj_def, Matrix.mul_sum, Matrix.sum_mul, sum_perm_succ]
  simp only [Matrix.mul_smul, Matrix.smul_mul, hterm, smul_ite, smul_zero]
  have h0 (x : Perm (Fin m)) : swap (0 : Fin (m + 1)) 0 * liftPerm m x = liftPerm m x := by
    rw [swap_self, ← Perm.one_def, one_mul]
  rw [Finset.sum_eq_single 0]
  · simp only [↓reduceIte, h0, isotypicCoeff_liftPerm, Rat.cast_sum, Rat.cast_mul,
      Finset.sum_smul, isotypicProj_def, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  · intro p _ hp
    simp [hp]
  · simp

open scoped Classical in
/-- `ι₀† R_{λμ} ι₀ = [μ ⊏ λ] f^λ/((m+1) f^μ) P_μ`. -/
theorem holeEmbed_conj_gramBlock (lam : (m + 1).Partition) (mu : m.Partition) :
    ι₀ᴴ * gramBlock lam mu * ι₀ =
      ((if (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition mu) then
        (spechtDim lam : ℚ) / ((m + 1) * spechtDim mu) else 0 : ℚ) : ℂ) • isotypicProj α mu := by
  rw [gramBlock, Matrix.mul_assoc, Matrix.mul_assoc, holeInd_mul_holeEmbed, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, holeEmbed_conj_isotypicProj, Matrix.sum_mul]
  simp only [Matrix.smul_mul, isotypicProj_mul]
  rw [Finset.sum_eq_single mu]
  · simp
  · intro nu _ hnu
    simp [hnu]
  · simp

/-- `ι₀† G P_λ ι₀ = Tr₁ P_λ`. -/
theorem holeEmbed_conj_portGram_isotypicProj (lam : (m + 1).Partition) :
    ι₀ᴴ * (portGram * (isotypicProj (Option α) lam * ι₀)) = ptraceHead (isotypicProj α lam) := by
  rw [portGram, ← portEmbedHead_conj, ← portEmbed_mul_holeEmbed, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (portEmbed (α := α) (m := m)), portEmbed_mul_isotypicProj]
  simp only [Matrix.mul_assoc]

open scoped Classical in
/-- **The eigenvalues of the Gram operator**: for `μ ⊏ λ` with `m_μ(d) ≠ 0`,
`g_{λμ} = (m+1) m_λ f^μ / (f^λ m_μ)` (Studziński et al.; [CLMSSW, Lemma `lem:singlet bound`]). -/
theorem gramEigen_eq {lam : (m + 1).Partition} {mu : m.Partition}
    (h : (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition mu))
    (hmu : weylDim (Fintype.card α) mu ≠ 0) :
    gramEigen (Fintype.card α) lam mu =
      ((m + 1) * weylDim (Fintype.card α) lam * spechtDim mu : ℂ) /
        (spechtDim lam * weylDim (Fintype.card α) mu) := by
  have hX := portGram_mul_isotypicProj_holeEmbed (α := α) lam mu
  have hL : ι₀ᴴ * (portGram * (isotypicProj (Option α) lam * ι₀ * isotypicProj α mu)) =
      ι₀ᴴ * (gramEigen (Fintype.card α) lam mu •
        (isotypicProj (Option α) lam * ι₀ * isotypicProj α mu)) := by
    rw [hX]
  -- left side: the partial trace
  have hl : ι₀ᴴ * (portGram * (isotypicProj (Option α) lam * ι₀ * isotypicProj α mu)) =
      ((weylDim (Fintype.card α) lam : ℂ) / weylDim (Fintype.card α) mu) • isotypicProj α mu := by
    rw [← Matrix.mul_assoc portGram, ← Matrix.mul_assoc, holeEmbed_conj_portGram_isotypicProj,
      ptraceHead_isotypicProj, Matrix.sum_mul]
    simp only [Matrix.smul_mul, isotypicProj_mul]
    rw [Finset.sum_eq_single mu]
    · simp [h]
    · intro nu _ hnu
      simp [hnu]
    · simp
  -- right side: the restriction
  have hr : ι₀ᴴ * (gramEigen (Fintype.card α) lam mu •
        (isotypicProj (Option α) lam * ι₀ * isotypicProj α mu)) =
      (gramEigen (Fintype.card α) lam mu * ((spechtDim lam : ℂ) / ((m + 1) * spechtDim mu))) •
        isotypicProj α mu := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, holeEmbed_conj_isotypicProj,
      Matrix.sum_mul]
    simp only [Matrix.smul_mul, isotypicProj_mul]
    rw [Finset.sum_eq_single mu, smul_smul]
    · simp [h]
    · intro nu _ hnu
      simp [hnu]
    · simp
  rw [hl, hr] at hL
  have htr := congrArg Matrix.trace hL
  simp only [trace_smul, trace_isotypicProj, smul_eq_mul] at htr
  have hf : (spechtDim mu : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (spechtDim_pos mu).ne'
  have hfl : (spechtDim lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (spechtDim_pos lam).ne'
  have hm : (weylDim (Fintype.card α) mu : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hmu
  have hN : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  push_cast at htr
  field_simp at htr ⊢
  linear_combination (-1 : ℂ) * htr

end NLQC.RepTheory
