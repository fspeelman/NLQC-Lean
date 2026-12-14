module

public import NLQC.Core.PBT.PortBasedReflection
public import NLQC.Math.TranspositionSum
public import NLQC.Math.AntisymmetricEncoding
public import NLQC.Math.CfcIntertwining

@[expose] public section

/-!
# The Bell sum as a difference of swap sums
-/

namespace NLQC.Core.PortBased

open Matrix Equiv Finset Function NLQC.Math
open scoped ComplexOrder MatrixOrder

variable {m N : ℕ}

/-! ### The encoded registers -/

/-- The `m + N` encoded registers `C₁ ⋯ C_m A₁ ⋯ A_N`, each of dimension `m + 1`. -/
abbrev EncodedRegs (m N : ℕ) : Type := Fin (m + N) → Fin (m + 1)

/-- The `C` registers of an encoded basis label. -/
def swapRegsC (z : EncodedRegs m N) : Fin m → Fin (m + 1) := fun t => z (Fin.castAdd N t)

/-- The port registers of an encoded basis label. -/
def swapRegsA (z : EncodedRegs m N) : Fin N → Fin (m + 1) := fun i => z (Fin.natAdd m i)

/-- **The encoding `W = E ⊗ 1`** of Alice's input register. -/
noncomputable def swapEncode (m N : ℕ) :
    Matrix (EncodedRegs m N) (Alice (Fin (m + 1)) N) ℂ :=
  of fun z p => antisymEncode m (swapRegsC z) p.1 * if swapRegsA z = p.2 then 1 else 0

theorem swapEncode_apply (z : EncodedRegs m N) (p : Alice (Fin (m + 1)) N) :
    swapEncode m N z p =
      antisymEncode m (swapRegsC z) p.1 * if swapRegsA z = p.2 then 1 else 0 := rfl

/-- The permutation representation of the `m + N` encoded registers. -/
abbrev encPerm (m N : ℕ) : Perm (Fin (m + N)) →* Matrix (EncodedRegs m N) (EncodedRegs m N) ℂ :=
  tensorPerm

/-- Permutations of the ports, as permutations of the encoded registers. -/
def portPermHom (m N : ℕ) : Perm (Fin N) →* Perm (Fin (m + N)) :=
  (finSumFinEquiv.permCongrHom.toMonoidHom).comp
    ((Perm.sumCongrHom (Fin m) (Fin N)).comp (MonoidHom.inr _ _))

theorem portPermHom_swap (i j : Fin N) :
    portPermHom m N (swap i j) = swap (Fin.natAdd m i) (Fin.natAdd m j) := by
  ext x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
  rcases y with a | k
  · have h1 : Fin.castAdd N a ≠ Fin.natAdd m i := by rw [Ne, Fin.ext_iff]; simp; omega
    have h2 : Fin.castAdd N a ≠ Fin.natAdd m j := by rw [Ne, Fin.ext_iff]; simp; omega
    simp [portPermHom, Equiv.permCongrHom, Equiv.permCongr_apply, swap_apply_of_ne_of_ne h1 h2]
    rw [swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr]
    simp
  · simp only [portPermHom, Equiv.permCongrHom, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      MulEquiv.coe_mk, Function.comp_apply, MonoidHom.inr_apply, Perm.sumCongrHom_apply,
      Equiv.permCongr_apply, finSumFinEquiv_apply_right]
    simp only [finSumFinEquiv_symm_apply_natAdd, Perm.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, swap_apply_def, Fin.natAdd_inj]
    split_ifs <;> rfl

/-- **`K_M`**: the sum of the transpositions of all `m + N` encoded registers. -/
noncomputable def swapSumAll (m N : ℕ) : Matrix (EncodedRegs m N) (EncodedRegs m N) ℂ :=
  transpositionSum (encPerm m N)

/-- **`K_N`**: the sum of the transpositions of the `N` port registers. -/
noncomputable def swapSumPorts (m N : ℕ) : Matrix (EncodedRegs m N) (EncodedRegs m N) ℂ :=
  transpositionSum ((encPerm m N).comp (portPermHom m N))

/-! ### `W` is an isometry -/

theorem swapRegsC_append (x : Fin m → Fin (m + 1)) (y : Fin N → Fin (m + 1)) :
    swapRegsC (Fin.appendEquiv m N (x, y)) = x := by
  funext t; simp [swapRegsC, Fin.appendEquiv]

theorem swapRegsA_append (x : Fin m → Fin (m + 1)) (y : Fin N → Fin (m + 1)) :
    swapRegsA (Fin.appendEquiv m N (x, y)) = y := by
  funext t; simp [swapRegsA, Fin.appendEquiv]

theorem conjTranspose_swapEncode_mul_self :
    (swapEncode m N)ᴴ * swapEncode m N = 1 := by
  have hE := conjTranspose_antisymEncode_mul_self (m := m)
  ext p q
  rw [Matrix.mul_apply, ← (Fin.appendEquiv m N).sum_comp, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, swapEncode_apply, swapRegsC_append, swapRegsA_append]
  have inner : ∀ x : Fin m → Fin (m + 1), ∑ y : Fin N → Fin (m + 1),
      star (antisymEncode m x p.1 * (if y = p.2 then (1 : ℂ) else 0)) *
        (antisymEncode m x q.1 * if y = q.2 then 1 else 0) =
      star (antisymEncode m x p.1) * antisymEncode m x q.1 * if p.2 = q.2 then 1 else 0 := by
    intro x
    rw [Finset.sum_eq_single p.2]
    · by_cases h : p.2 = q.2 <;> simp [h]
    · intro y _ hy; simp [hy]
    · simp
  simp only [inner, ← Finset.sum_mul]
  have h1 := congrFun (congrFun hE p.1) q.1
  rw [Matrix.mul_apply] at h1
  simp only [conjTranspose_apply] at h1
  rw [h1]
  simp only [Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]

/-! ### Swaps inside the antisymmetric registers act as `-1` -/

theorem swapRegsC_comp_swap_castAdd (z : EncodedRegs m N) (s t : Fin m) :
    swapRegsC (z ∘ swap (Fin.castAdd N s) (Fin.castAdd N t)) = swapRegsC z ∘ swap s t := by
  funext u
  simp only [swapRegsC, Function.comp_apply]
  congr 1
  rw [swap_apply_def, swap_apply_def]
  by_cases h1 : u = s
  · subst h1; simp
  · by_cases h2 : u = t
    · subst h2; simp [h1]
    · simp [h1, h2, Fin.castAdd_inj]

theorem swapRegsA_comp_swap_castAdd (z : EncodedRegs m N) (s t : Fin m) :
    swapRegsA (z ∘ swap (Fin.castAdd N s) (Fin.castAdd N t)) = swapRegsA z := by
  funext i
  simp only [swapRegsA, Function.comp_apply]
  congr 1
  refine swap_apply_of_ne_of_ne ?_ ?_ <;>
    · rw [Ne, Fin.ext_iff]; simp; omega

/-- A swap of two antisymmetric registers acts as `-1` on the range of `W`. -/
theorem encPerm_swap_castAdd_mul_swapEncode {s t : Fin m} (hst : s ≠ t) :
    encPerm m N (swap (Fin.castAdd N s) (Fin.castAdd N t)) * swapEncode m N =
      -swapEncode m N := by
  ext z p
  rw [tensorPerm_mul_apply, swapEncode_apply, Matrix.neg_apply, swapEncode_apply,
    swapRegsC_comp_swap_castAdd, swapRegsA_comp_swap_castAdd, antisymEncode_comp_swap _ hst,
    neg_mul]

/-! ### Cross swaps: [AN, Claim `cl:encoded-swap`] -/

theorem swapRegsC_comp_swap_cross (z : EncodedRegs m N) (t : Fin m) (i : Fin N) :
    swapRegsC (z ∘ swap (Fin.castAdd N t) (Fin.natAdd m i)) =
      update (swapRegsC z) t (z (Fin.natAdd m i)) := by
  funext u
  simp only [swapRegsC, Function.comp_apply]
  by_cases h : u = t
  · subst h; simp
  · rw [update_of_ne h, swap_apply_of_ne_of_ne]
    · rfl
    all_goals
      intro h'
      simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h' h
      omega

theorem swapRegsA_comp_swap_cross (z : EncodedRegs m N) (t : Fin m) (i : Fin N) :
    swapRegsA (z ∘ swap (Fin.castAdd N t) (Fin.natAdd m i)) =
      update (swapRegsA z) i (z (Fin.castAdd N t)) := by
  funext j
  simp only [swapRegsA, Function.comp_apply]
  by_cases h : j = i
  · subst h; simp
  · rw [update_of_ne h, swap_apply_of_ne_of_ne]
    · rfl
    all_goals
      intro h'
      simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h' h
      omega

section Rest

variable {α : Type}

theorem update_eq_iff_rest (b b' : Fin N → α) (i : Fin N) (c : α) :
    update b i c = b' ↔ c = b' i ∧ rest i b = rest i b' := by
  constructor
  · rintro rfl
    exact ⟨by simp, funext fun j => by simp [rest, update_of_ne j.2]⟩
  · rintro ⟨hc, hr⟩
    funext j
    by_cases h : j = i
    · subst h; simp [hc]
    · rw [update_of_ne h]
      exact congrFun hr ⟨j, h⟩

theorem eq_iff_apply_rest (b b' : Fin N → α) (i : Fin N) :
    b = b' ↔ b i = b' i ∧ rest i b = rest i b' := by
  rw [← update_eq_iff_rest, update_eq_self]

/-- The unnormalized Bell projection in coordinates: `d Πᵢ`. -/
theorem card_mul_portProj_apply [Fintype α] [DecidableEq α] [Nonempty α] (i : Fin N)
    (p q : Alice α N) :
    (Fintype.card α : ℂ) * portProj i p q =
      if p.2 i = p.1 ∧ q.2 i = q.1 ∧ rest i p.2 = rest i q.2 then 1 else 0 := by
  have hd : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [portProj, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
    portVec, join_eq_iff, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  rw [Finset.sum_eq_single (rest i p.2)]
  · by_cases h1 : p.2 i = p.1 <;> by_cases h2 : q.2 i = q.1 <;>
      by_cases h3 : rest i p.2 = rest i q.2 <;> simp [h1, h2, h3, eq_comm]
  · intro w _ hw; simp [Ne.symm hw]
  · simp

end Rest

/-- **[AN, Claim `cl:encoded-swap`], one port, intertwining form**:
`(∑ₜ SWAP_{Cₜ Aᵢ}) W = W (1 - D Πᵢ)`, with `D Πᵢ = D |EPR_D⟩⟨EPR_D|_{CAᵢ}`. -/
theorem sum_encPerm_swap_cross_mul_swapEncode (i : Fin N) :
    ∑ t, encPerm m N (swap (Fin.castAdd N t) (Fin.natAdd m i)) * swapEncode m N =
      swapEncode m N * (1 - ((m + 1 : ℕ) : ℂ) • portProj i) := by
  ext z p
  rw [Matrix.sum_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp only [tensorPerm_mul_apply, swapEncode_apply, swapRegsC_comp_swap_cross,
    swapRegsA_comp_swap_cross]
  rw [show z (Fin.natAdd m i) = swapRegsA z i from rfl]
  simp only [show ∀ t, z (Fin.castAdd N t) = swapRegsC z t from fun _ => rfl]
  set x := swapRegsC z
  set y := swapRegsA z
  have hR : ((m + 1 : ℕ) : ℂ) * ∑ q : Alice (Fin (m + 1)) N,
      antisymEncode m x q.1 * (if y = q.2 then (1 : ℂ) else 0) * portProj i q p =
      antisymEncode m x (y i) * if p.2 i = p.1 ∧ rest i y = rest i p.2 then 1 else 0 := by
    have hc : ((m + 1 : ℕ) : ℂ) = (Fintype.card (Fin (m + 1)) : ℂ) := by simp
    rw [Finset.mul_sum]
    have : ∀ q : Alice (Fin (m + 1)) N, ((m + 1 : ℕ) : ℂ) *
        (antisymEncode m x q.1 * (if y = q.2 then (1 : ℂ) else 0) * portProj i q p) =
        antisymEncode m x q.1 * (if y = q.2 then (1 : ℂ) else 0) *
          (if q.2 i = q.1 ∧ p.2 i = p.1 ∧ rest i q.2 = rest i p.2 then 1 else 0) := by
      intro q
      rw [← card_mul_portProj_apply, ← hc]
      ring
    simp only [this]
    rw [Finset.sum_eq_single (y i, y)]
    · simp
    · rintro ⟨c, b⟩ _ hcb
      by_cases hb : y = b
      · subst hb
        have : ¬ (y i = c) := fun h => hcb (by rw [h])
        simp [this]
      · simp [hb]
    · simp
  rw [hR]
  by_cases hr : rest i y = rest i p.2
  · have hL : ∀ t, antisymEncode m (update x t (y i)) p.1 *
        (if update y i (x t) = p.2 then (1 : ℂ) else 0) =
        if x t = p.2 i then antisymEncode m (update x t (y i)) p.1 else 0 := by
      intro t
      simp only [update_eq_iff_rest, hr, and_true]
      split_ifs <;> simp
    simp only [hL, sum_antisymEncode_update, eq_iff_apply_rest y p.2 i, hr, and_true]
    by_cases h1 : y i = p.2 i <;> by_cases h2 : p.1 = p.2 i <;> simp [h1, h2, eq_comm]
  · have hL : ∀ t, antisymEncode m (update x t (y i)) p.1 *
        (if update y i (x t) = p.2 then (1 : ℂ) else 0) = 0 := by
      intro t
      simp only [update_eq_iff_rest, hr, and_false]
      simp
    have hy : ¬ y = p.2 := fun h => hr (by rw [h])
    simp [hL, hy, hr]

/-! ### The swap decomposition ([AN, Claim `cl:swap-identity`, Eq. (11)]) -/

theorem jucysMurphy_encPerm_castAdd (b : Fin m) :
    jucysMurphy (encPerm m N) (Fin.castAdd N b) =
      ∑ a ∈ univ.filter (· < b), encPerm m N (swap (Fin.castAdd N a) (Fin.castAdd N b)) := by
  rw [jucysMurphy, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
  have h1 : ∀ a : Fin m, (Fin.castAdd N a < Fin.castAdd N b) ↔ a < b := fun a => by
    rw [Fin.lt_def, Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd]
  have h2 : ∀ j : Fin N, ¬ (Fin.natAdd m j < Fin.castAdd N b) := fun j => by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  simp [h1, h2]

theorem jucysMurphy_encPerm_natAdd (i : Fin N) :
    jucysMurphy (encPerm m N) (Fin.natAdd m i) =
      ∑ t, encPerm m N (swap (Fin.castAdd N t) (Fin.natAdd m i)) +
      ∑ j ∈ univ.filter (· < i), encPerm m N (swap (Fin.natAdd m j) (Fin.natAdd m i)) := by
  rw [jucysMurphy, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
  have h1 : ∀ a : Fin m, (Fin.castAdd N a < Fin.natAdd m i) := fun a => by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  have h2 : ∀ j : Fin N, (Fin.natAdd m j < Fin.natAdd m i) ↔ j < i := fun j => by
    rw [Fin.lt_def, Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]; omega
  simp [h1, h2]

theorem swapSumPorts_eq :
    swapSumPorts m N = ∑ i, ∑ j ∈ univ.filter (· < i),
      encPerm m N (swap (Fin.natAdd m j) (Fin.natAdd m i)) := by
  simp only [swapSumPorts, transpositionSum, jucysMurphy, MonoidHom.comp_apply, portPermHom_swap]

/-- `K_M = K_{CC} + K_{cross} + K_N` ([AN, Eq. (12)], before compressing by `E`). -/
theorem swapSumAll_eq :
    swapSumAll m N =
      (∑ b : Fin m, ∑ a ∈ univ.filter (· < b),
        encPerm m N (swap (Fin.castAdd N a) (Fin.castAdd N b))) +
      (∑ i, ∑ t, encPerm m N (swap (Fin.castAdd N t) (Fin.natAdd m i))) + swapSumPorts m N := by
  rw [swapSumAll, transpositionSum, Fin.sum_univ_add]
  simp only [jucysMurphy_encPerm_castAdd, jucysMurphy_encPerm_natAdd, Finset.sum_add_distrib,
    swapSumPorts_eq]
  abel

theorem sum_card_filter_lt (m : ℕ) :
    ∑ b : Fin m, (univ.filter (· < b)).card = m.choose 2 := by
  have : ∀ b : Fin m, (univ.filter (· < b)).card = (b : ℕ) := fun b => by
    rw [← Fin.card_Iio b]
    congr 1
    ext a
    simp
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) m, Finset.sum_range_id, Nat.choose_two_right]

/-- The `(m choose 2)` swaps inside the antisymmetric registers act as `-1` each. -/
theorem sum_swap_castAdd_mul_swapEncode :
    (∑ b : Fin m, ∑ a ∈ univ.filter (· < b),
        encPerm m N (swap (Fin.castAdd N a) (Fin.castAdd N b))) * swapEncode m N =
      -((m.choose 2 : ℕ) : ℂ) • swapEncode m N := by
  calc (∑ b : Fin m, ∑ a ∈ univ.filter (· < b),
        encPerm m N (swap (Fin.castAdd N a) (Fin.castAdd N b))) * swapEncode m N
      = ∑ b : Fin m, ∑ a ∈ univ.filter (· < b), -swapEncode m N := by
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.sum_mul]
        exact Finset.sum_congr rfl fun a ha =>
          encPerm_swap_castAdd_mul_swapEncode (ne_of_lt (mem_filter.1 ha).2)
    _ = -((m.choose 2 : ℕ) : ℂ) • swapEncode m N := by
        simp only [Finset.sum_const, ← Finset.sum_smul, ← sum_card_filter_lt m]
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_neg, neg_smul]

/-- **[AN, Claim `cl:encoded-swap`, Eq. (10)], intertwining form**:
`(∑ᵢ ∑ₜ SWAP_{Cₜ Aᵢ}) W = W (N - D · bellSum)`. -/
theorem sum_crossSwap_mul_swapEncode :
    (∑ i, ∑ t, encPerm m N (swap (Fin.castAdd N t) (Fin.natAdd m i))) * swapEncode m N =
      swapEncode m N * ((N : ℂ) • 1 - ((m + 1 : ℕ) : ℂ) • bellSum (Fin (m + 1)) N) := by
  rw [Matrix.sum_mul]
  simp only [Matrix.sum_mul, sum_encPerm_swap_cross_mul_swapEncode]
  rw [← Matrix.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, bellSum, Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℂ]

/-- `K_M W = K_N W - (m choose 2) W + W (N - T)`. -/
theorem swapSumAll_mul_swapEncode :
    swapSumAll m N * swapEncode m N =
      swapSumPorts m N * swapEncode m N - ((m.choose 2 : ℕ) : ℂ) • swapEncode m N +
        swapEncode m N * ((N : ℂ) • 1 - ((m + 1 : ℕ) : ℂ) • bellSum (Fin (m + 1)) N) := by
  rw [swapSumAll_eq, Matrix.add_mul, Matrix.add_mul, sum_swap_castAdd_mul_swapEncode,
    sum_crossSwap_mul_swapEncode, neg_smul]
  abel

/-- **The swap-sum operator** `X = (N - (m choose 2)) + K_N - K_M` of [AN, Eq. (11)]
(`m = D - 1`). -/
noncomputable def swapSumOperator (m N : ℕ) : Matrix (EncodedRegs m N) (EncodedRegs m N) ℂ :=
  ((N : ℂ) - (m.choose 2 : ℕ)) • 1 + swapSumPorts m N - swapSumAll m N

/-- **[AN, Claim `cl:swap-identity`, Eq. (11)], intertwining form**:
`X W = W T` with `T = D ∑ᵢ |EPR_D⟩⟨EPR_D|_{CAᵢ}`. -/
theorem swapSumOperator_mul_swapEncode :
    swapSumOperator m N * swapEncode m N =
      swapEncode m N * (((m + 1 : ℕ) : ℂ) • bellSum (Fin (m + 1)) N) := by
  rw [swapSumOperator, Matrix.sub_mul, Matrix.add_mul, swapSumAll_mul_swapEncode,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_smul]
  abel

/-- **[AN, Claim `cl:swap-identity`, Eq. (11)] as printed**:
`E† [(N - (D-1 choose 2)) + K_N - K_M] E = D ∑ᵢ |EPR_D⟩⟨EPR_D|_{CAᵢ}` (`= d S_f`). -/
theorem conjTranspose_swapEncode_mul_swapSumOperator_mul :
    (swapEncode m N)ᴴ * swapSumOperator m N * swapEncode m N =
      ((m + 1 : ℕ) : ℂ) • bellSum (Fin (m + 1)) N := by
  rw [Matrix.mul_assoc, swapSumOperator_mul_swapEncode, ← Matrix.mul_assoc,
    conjTranspose_swapEncode_mul_self, Matrix.one_mul]

/-! ### Integral spectra -/

theorem commute_swapSumPorts_swapSumAll : Commute (swapSumPorts m N) (swapSumAll m N) := by
  unfold swapSumPorts transpositionSum jucysMurphy
  exact Commute.sum_left _ _ _ fun _ _ => Commute.sum_left _ _ _ fun _ _ =>
    (commute_transpositionSum (encPerm m N) _).symm

theorem commute_swapSumOperator_swapSumPorts :
    Commute (swapSumOperator m N) (swapSumPorts m N) := by
  unfold swapSumOperator
  exact ((Commute.one_left _).smul_left _ |>.add_left (Commute.refl _)).sub_left
    commute_swapSumPorts_swapSumAll.symm

/-- **The swap-sum operator has an integral spectrum**: `X = (N - (m choose 2)) + K_N - K_M` with
commuting `K_N`, `K_M` of integral spectra. -/
theorem exists_int_of_swapSumOperator_mulVec {v : EncodedRegs m N → ℂ} (hv : v ≠ 0) {c : ℂ}
    (hc : swapSumOperator m N *ᵥ v = c • v) : ∃ z : ℤ, c = z := by
  obtain ⟨w, hw0, hwc, e, hwe⟩ :=
    exists_common_eigenvector_of_commute commute_swapSumOperator_swapSumPorts hv hc
  obtain ⟨z1, rfl, -⟩ := exists_int_of_transpositionSum_mulVec _ hw0 hwe
  have hM : swapSumAll m N *ᵥ w = ((N : ℂ) - (m.choose 2 : ℕ) + z1 - c) • w := by
    have h := hwc
    rw [swapSumOperator, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec] at h
    change ((N : ℂ) - (m.choose 2 : ℕ)) • w + swapSumPorts m N *ᵥ w - swapSumAll m N *ᵥ w =
      c • w at h
    rw [hwe] at h
    rw [sub_smul, add_smul, ← h]
    abel
  obtain ⟨z2, hz2, -⟩ := exists_int_of_transpositionSum_mulVec _ hw0 hM
  refine ⟨N - m.choose 2 + z1 - z2, ?_⟩
  push_cast
  linear_combination -hz2

theorem posSemidef_card_smul_bellSum :
    (((m + 1 : ℕ) : ℂ) • bellSum (Fin (m + 1)) N).PosSemidef :=
  posSemidef_bellSum.smul (by exact_mod_cast Nat.zero_le _)

/-- **Integral spectrum of the Bell sum** ([AN, Section 3]; the eigenvalues of `K_N` and `K_M`
are integers): every eigenvalue of `D ∑ᵢ |EPR_D⟩⟨EPR_D|_{CAᵢ}` (`= d S_f`) is a natural number.
In particular its nonzero eigenvalues are at least `1`. -/
theorem exists_nat_of_bellSum_mulVec {v : Alice (Fin (m + 1)) N → ℂ} (hv : v ≠ 0) {c : ℂ}
    (hc : (((m + 1 : ℕ) : ℂ) • bellSum (Fin (m + 1)) N) *ᵥ v = c • v) : ∃ k : ℕ, c = k := by
  have hWv : swapEncode m N *ᵥ v ≠ 0 := fun h => hv (by
    have := congrArg ((swapEncode m N)ᴴ *ᵥ ·) h
    simpa [mulVec_mulVec, conjTranspose_swapEncode_mul_self] using this)
  have hX : swapSumOperator m N *ᵥ (swapEncode m N *ᵥ v) = c • (swapEncode m N *ᵥ v) := by
    rw [mulVec_mulVec, swapSumOperator_mul_swapEncode, ← mulVec_mulVec, hc, mulVec_smul]
  obtain ⟨z, rfl⟩ := exists_int_of_swapSumOperator_mulVec hWv hX
  have h1 := posSemidef_card_smul_bellSum.dotProduct_mulVec_nonneg v
  rw [hc, dotProduct_smul, smul_eq_mul] at h1
  have h2 : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.mpr hv
  have hz : 0 ≤ z := by
    by_contra hneg
    have h3 : (0 : ℂ) < ((-z : ℤ) : ℂ) := by exact_mod_cast neg_pos.mpr (lt_of_not_ge hneg)
    have h4 := mul_pos h3 h2
    rw [Int.cast_neg, neg_mul] at h4
    exact lt_irrefl _ (lt_of_le_of_lt h1 (neg_pos.mp h4))
  exact ⟨z.toNat, by rw [← Int.toNat_of_nonneg hz]; push_cast; rfl⟩

theorem isHermitian_card_smul_bellSum :
    (((m + 1 : ℕ) : ℂ) • bellSum (Fin (m + 1)) N).IsHermitian :=
  posSemidef_card_smul_bellSum.isHermitian

/-- **The spectrum of `D · bellSum` consists of natural numbers.** -/
theorem spectrum_bellSum_subset_nat :
    ∀ x ∈ spectrum ℝ (((m + 1 : ℕ) : ℂ) • bellSum (Fin (m + 1)) N), ∃ k : ℕ, x = k := by
  intro x hx
  have hT := isHermitian_card_smul_bellSum (m := m) (N := N)
  rw [hT.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  have hv := hT.mulVec_eigenvectorBasis j
  have hne : (⇑(hT.eigenvectorBasis j) : Alice (Fin (m + 1)) N → ℂ) ≠ 0 := by
    intro h
    apply (hT.eigenvectorBasis).orthonormal.ne_zero j
    ext a
    exact congrFun h a
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hv
  obtain ⟨k, hk⟩ := exists_nat_of_bellSum_mulVec hne hv
  exact ⟨k, by simpa using congrArg Complex.re hk⟩

/-! ### The reflection from the swap sums ([AN, Figure 3], exact extraction) -/

theorem swapSumAll_isHermitian : (swapSumAll m N).IsHermitian :=
  transpositionSum_isHermitian _ conjTranspose_tensorPerm

theorem swapSumPorts_isHermitian : (swapSumPorts m N).IsHermitian :=
  transpositionSum_isHermitian _ fun σ => by
    simp only [MonoidHom.comp_apply, map_inv]
    exact conjTranspose_tensorPerm _

theorem swapSumOperator_isHermitian : (swapSumOperator m N).IsHermitian := by
  unfold swapSumOperator IsHermitian
  rw [conjTranspose_sub, conjTranspose_add, swapSumAll_isHermitian.eq,
    swapSumPorts_isHermitian.eq, conjTranspose_smul, conjTranspose_one]
  congr 2
  simp

/-- **The spectrum of the swap-sum operator consists of integers.** -/
theorem spectrum_swapSumOperator_subset_int :
    ∀ x ∈ spectrum ℝ (swapSumOperator m N), ∃ z : ℤ, x = z := by
  intro x hx
  have hX := swapSumOperator_isHermitian (m := m) (N := N)
  rw [hX.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  have hv := hX.mulVec_eigenvectorBasis j
  have hne : (⇑(hX.eigenvectorBasis j) : EncodedRegs m N → ℂ) ≠ 0 := by
    intro h
    apply (hX.eigenvectorBasis).orthonormal.ne_zero j
    ext a
    exact congrFun h a
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hv
  obtain ⟨z, hz⟩ := exists_int_of_swapSumOperator_mulVec hne hv
  exact ⟨z, by simpa using congrArg Complex.re hz⟩

/-- **The support reflection from the swap sums** ([AN, Figure 3], exact): the phase `+1` on
positive and `-1` on nonpositive eigenvalues of `X = (N - (m choose 2)) + K_N - K_M`, restricted
to the encoded space, is the support reflection of `T = D · bellSum (Fin D) N`:
`phase(X) W = W R_T`. -/
theorem cfc_posPhase_swapSumOperator_mul_swapEncode :
    cfc posPhase (swapSumOperator m N) * swapEncode m N =
      swapEncode m N * suppReflection (((m + 1 : ℕ) : ℂ) • bellSum (Fin (m + 1)) N) := by
  rw [suppReflection_eq_cfc_posPhase posSemidef_card_smul_bellSum]
  exact cfc_mul_of_mul_eq_mul swapSumOperator_isHermitian isHermitian_card_smul_bellSum
    swapSumOperator_mul_swapEncode _

/-- **Robust version**: any phase rule `g` that agrees with `posPhase` on the integers (for
instance a threshold anywhere in `(0, 1)`, applied to rounded eigenvalue estimates) implements
the same reflection, because `X` has an integral spectrum. -/
theorem cfc_swapSumOperator_mul_swapEncode {g : ℝ → ℝ} (hg : ∀ z : ℤ, g z = posPhase z) :
    cfc g (swapSumOperator m N) * swapEncode m N =
      swapEncode m N * suppReflection (((m + 1 : ℕ) : ℂ) • bellSum (Fin (m + 1)) N) := by
  rw [← cfc_posPhase_swapSumOperator_mul_swapEncode]
  congr 1
  refine cfc_congr fun x hx => ?_
  obtain ⟨z, rfl⟩ := spectrum_swapSumOperator_subset_int x hx
  exact hg z

/-- The compressed form: `W† g(X) W = R_T`. -/
theorem conjTranspose_swapEncode_mul_cfc_mul {g : ℝ → ℝ} (hg : ∀ z : ℤ, g z = posPhase z) :
    (swapEncode m N)ᴴ * cfc g (swapSumOperator m N) * swapEncode m N =
      suppReflection (((m + 1 : ℕ) : ℂ) • bellSum (Fin (m + 1)) N) := by
  rw [Matrix.mul_assoc, cfc_swapSumOperator_mul_swapEncode hg, ← Matrix.mul_assoc,
    conjTranspose_swapEncode_mul_self, Matrix.one_mul]

/-! ### The EPR flag of [AN, Section 3] and `S_f` ([AN, Eqs. (7), (8)]) -/

section Flag

variable {D : ℕ}

/-- `∑_{a ∈ s} |a, a⟩` on two registers of dimension `D`. -/
def levelPairVec (s : Finset (Fin D)) : Fin D × Fin D → ℂ :=
  fun x => if x.1 = x.2 ∧ x.1 ∈ s then 1 else 0

/-- The data levels `a < d` of an enlarged register. -/
def dataLevels (D d : ℕ) : Finset (Fin D) := univ.filter fun a => (a : ℕ) < d

/-- The added (flag) levels `a ≥ d` of an enlarged register. -/
def flagLevels (D d : ℕ) : Finset (Fin D) := univ.filter fun a => d ≤ (a : ℕ)

theorem star_levelPairVec_dotProduct (s t : Finset (Fin D)) :
    star (levelPairVec s) ⬝ᵥ levelPairVec t = ((s ∩ t).card : ℂ) := by
  simp only [dotProduct, Pi.star_apply, levelPairVec, Fintype.sum_prod_type]
  have : ∀ a : Fin D, ∑ b : Fin D, star (if a = b ∧ a ∈ s then (1 : ℂ) else 0) *
      (if a = b ∧ a ∈ t then 1 else 0) = if a ∈ s ∩ t then 1 else 0 := by
    intro a
    rw [Finset.sum_eq_single a]
    · by_cases hs : a ∈ s <;> by_cases ht : a ∈ t <;> simp [hs, ht]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  simp only [this]
  rw [Finset.sum_boole]
  congr 2
  ext x
  simp

theorem card_dataLevels {d : ℕ} (hd : d ≤ D) : (dataLevels D d).card = d := by
  have : (dataLevels D d).map Fin.valEmbedding = range d := by
    ext a
    simp only [dataLevels, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply,
      mem_range]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact hb
    · intro ha; exact ⟨⟨a, by omega⟩, ha, rfl⟩
  rw [← card_map, this, card_range]

theorem card_flagLevels (d : ℕ) : (flagLevels D d).card = D - d := by
  have : (flagLevels D d).map Fin.valEmbedding = Ico d D := by
    ext a
    simp only [flagLevels, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply,
      mem_Ico]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact ⟨hb, b.2⟩
    · intro ha; exact ⟨⟨a, ha.2⟩, ha.1, rfl⟩
  rw [← card_map, this, Nat.card_Ico]

theorem dataLevels_inter_flagLevels (d : ℕ) : dataLevels D d ∩ flagLevels D d = ∅ := by
  ext a
  simp only [dataLevels, flagLevels, mem_inter, mem_filter, mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_and, not_le]
  exact fun h => h

/-- The data part `|EPR_d⟩ = d^{-1/2} ∑_{a<d} |a, a⟩`. -/
noncomputable def eprDataVec (D d : ℕ) : Fin D × Fin D → ℂ :=
  ((((√(d : ℝ))⁻¹ : ℝ)) : ℂ) • levelPairVec (dataLevels D d)

/-- **The EPR flag** `|f⟩ = √(d/N) ∑_{a=d+1}^{D} |a, a⟩` ([AN, Eq. (7)]). -/
noncomputable def eprFlagVec (D d N : ℕ) : Fin D × Fin D → ℂ :=
  ((√((d : ℝ) / N) : ℝ) : ℂ) • levelPairVec (flagLevels D d)

/-- **The flagged vector** `|β⟩ = d^{-1/2} ∑_{a=1}^{D} |a, a⟩ = √(D/d) |EPR_D⟩` ([AN, Eq. (7)]). -/
noncomputable def eprFlagBeta (D d : ℕ) : Fin D × Fin D → ℂ :=
  ((((√(d : ℝ))⁻¹ : ℝ)) : ℂ) • levelPairVec (univ : Finset (Fin D))

/-- [AN, Eq. (7)]: `|β⟩ = |EPR_d⟩ + √μ |f⟩` with `μ = N/d²`. -/
theorem eprFlagBeta_eq {d N : ℕ} (hd : 0 < d) (hN : 0 < N) :
    eprFlagBeta D d = eprDataVec D d + ((√((N : ℝ) / d ^ 2) : ℝ) : ℂ) • eprFlagVec D d N := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : √((N : ℝ) / d ^ 2) * √((d : ℝ) / N) = (√(d : ℝ))⁻¹ := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
    congr 1
    field_simp
  funext x
  simp only [eprFlagBeta, eprDataVec, eprFlagVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    levelPairVec, mul_ite, mul_one, mul_zero, ← Complex.ofReal_mul, hc]
  rcases x with ⟨a, b⟩
  by_cases h1 : a = b
  · subst h1
    by_cases h2 : (a : ℕ) < d
    · have h3 : ¬ d ≤ (a : ℕ) := by omega
      simp [dataLevels, flagLevels, h2, h3]
    · have h3 : d ≤ (a : ℕ) := by omega
      simp [dataLevels, flagLevels, h2, h3]
  · simp [h1]

theorem star_eprDataVec_dotProduct {d : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    star (eprDataVec D d) ⬝ᵥ eprDataVec D d = 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [eprDataVec, star_smul, dotProduct_smul, smul_dotProduct, star_levelPairVec_dotProduct,
    Finset.inter_self, card_dataLevels hdD]
  simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_mul]
  rw [← mul_inv, Real.mul_self_sqrt hdR.le]
  have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  exact inv_mul_cancel₀ this

/-- **The flag is a unit vector** when `d ∣ N` and `D = d + N/d` ([AN, Section 3]). -/
theorem star_eprFlagVec_dotProduct {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N)
    (hD : D = d + N / d) : star (eprFlagVec D d N) ⬝ᵥ eprFlagVec D d N = 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hcard : (flagLevels D d).card = N / d := by
    rw [card_flagLevels, hD, Nat.add_sub_cancel_left]
  have hcast : ((N / d : ℕ) : ℝ) = (N : ℝ) / d := Nat.cast_div hdN hdR.ne'
  rw [eprFlagVec, star_smul, dotProduct_smul, smul_dotProduct, star_levelPairVec_dotProduct,
    Finset.inter_self, hcard]
  simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_mul]
  rw [Real.mul_self_sqrt (by positivity)]
  have : ((N / d : ℕ) : ℂ) = (((N : ℝ) / d : ℝ) : ℂ) := by rw [← hcast]; push_cast; rfl
  rw [this, ← Complex.ofReal_mul, div_mul_div_comm, mul_comm (d : ℝ) N,
    div_self (by positivity)]
  simp

/-- The flag is orthogonal to the data. -/
theorem star_eprDataVec_dotProduct_eprFlagVec (d N : ℕ) :
    star (eprDataVec D d) ⬝ᵥ eprFlagVec D d N = 0 := by
  rw [eprDataVec, eprFlagVec, star_smul, dotProduct_smul, smul_dotProduct,
    star_levelPairVec_dotProduct, dataLevels_inter_flagLevels]
  simp

end Flag

theorem star_ite_one_zero (P : Prop) [Decidable P] :
    star (if P then (1 : ℂ) else 0) = if P then 1 else 0 := by
  split_ifs <;> simp

/-- `|β⟩⟨β|_{CAᵢ} ⊗ 1` on Alice's registers, for a two-register vector `β`. -/
def portPairOp {α : Type} [DecidableEq α] (β : α × α → ℂ) (i : Fin N) :
    Matrix (Alice α N) (Alice α N) ℂ :=
  of fun p q => β (p.1, p.2 i) * star (β (q.1, q.2 i)) * if rest i p.2 = rest i q.2 then 1 else 0

/-- **The flagged Gram operator** `S_f = ∑ᵢ |β⟩⟨β|_{CAᵢ}` for the EPR flag of [AN, Eq. (7)], on
the full enlarged registers of dimension `D = m + 1`. -/
noncomputable def eprFlagGram (m d N : ℕ) :
    Matrix (Alice (Fin (m + 1)) N) (Alice (Fin (m + 1)) N) ℂ :=
  ∑ i, portPairOp (eprFlagBeta (m + 1) d) i

/-- **[AN, Eq. (8)]**: `S_f = (D/d) ∑ᵢ |EPR_D⟩⟨EPR_D|_{CAᵢ}`, i.e. `S_f = d⁻¹ T`. -/
theorem eprFlagGram_eq {d : ℕ} (hd : 0 < d) :
    eprFlagGram m d N = ((d : ℝ)⁻¹) • (((m + 1 : ℕ) : ℂ) • bellSum (Fin (m + 1)) N) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : (((√(d : ℝ))⁻¹ : ℝ) : ℂ) * (((√(d : ℝ))⁻¹ : ℝ) : ℂ) = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hdR.le]
  ext p q
  simp only [eprFlagGram, portPairOp, eprFlagBeta, bellSum, Matrix.sum_apply, of_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := card_mul_portProj_apply (α := Fin (m + 1)) i p q
  rw [Fintype.card_fin] at h
  rw [h, Complex.real_smul]
  simp only [levelPairVec, mem_univ, and_true, star_mul', star_ite_one_zero, Complex.star_def,
    Complex.conj_ofReal]
  rw [show (((√(d : ℝ))⁻¹ : ℝ) : ℂ) * (if p.1 = p.2 i then 1 else 0) *
      ((((√(d : ℝ))⁻¹ : ℝ) : ℂ) * (if q.1 = q.2 i then 1 else 0)) *
      (if rest i p.2 = rest i q.2 then 1 else 0) =
      ((((√(d : ℝ))⁻¹ : ℝ) : ℂ) * (((√(d : ℝ))⁻¹ : ℝ) : ℂ)) *
      ((if p.1 = p.2 i then 1 else 0) * (if q.1 = q.2 i then 1 else 0) *
        (if rest i p.2 = rest i q.2 then 1 else 0)) by ring, hc]
  congr 1
  simp only [show (p.1 = p.2 i) ↔ (p.2 i = p.1) from eq_comm,
    show (q.1 = q.2 i) ↔ (q.2 i = q.1) from eq_comm]
  by_cases h1 : p.2 i = p.1 <;> by_cases h2 : q.2 i = q.1 <;>
    by_cases h3 : rest i p.2 = rest i q.2 <;> simp [h1, h2, h3]

/-- `d S_f = D ∑ᵢ |EPR_D⟩⟨EPR_D|_{CAᵢ}`. -/
theorem card_smul_eprFlagGram {d : ℕ} (hd : 0 < d) :
    (d : ℂ) • eprFlagGram m d N = ((m + 1 : ℕ) : ℂ) • bellSum (Fin (m + 1)) N := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [eprFlagGram_eq hd]
  ext p q
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc]
  push_cast
  rw [mul_inv_cancel₀ hdC, one_mul]

/-- **[AN, Eq. (11)] for the EPR flag**: `E† [(N - (D-1 choose 2)) + K_N - K_M] E = d S_f`. -/
theorem conjTranspose_swapEncode_mul_swapSumOperator_mul_eq_eprFlagGram {d : ℕ} (hd : 0 < d) :
    (swapEncode m N)ᴴ * swapSumOperator m N * swapEncode m N = (d : ℂ) • eprFlagGram m d N := by
  rw [conjTranspose_swapEncode_mul_swapSumOperator_mul, card_smul_eprFlagGram hd]

/-- **Integral spectrum of `d S_f`**: every eigenvalue of `S_f` is `k/d` for a natural number
`k`, so its nonzero eigenvalues are at least `1/d`. -/
theorem exists_nat_of_eprFlagGram_mulVec {d : ℕ} (hd : 0 < d)
    {v : Alice (Fin (m + 1)) N → ℂ} (hv : v ≠ 0) {c : ℂ}
    (hc : eprFlagGram m d N *ᵥ v = c • v) : ∃ k : ℕ, c = k / d := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h : (((m + 1 : ℕ) : ℂ) • bellSum (Fin (m + 1)) N) *ᵥ v = ((d : ℂ) * c) • v := by
    rw [← card_smul_eprFlagGram hd, smul_mulVec, hc, smul_smul]
  obtain ⟨k, hk⟩ := exists_nat_of_bellSum_mulVec hv h
  exact ⟨k, by rw [← hk]; field_simp⟩

theorem spectrum_card_smul_eprFlagGram_subset_nat {d : ℕ} (hd : 0 < d) :
    ∀ x ∈ spectrum ℝ ((d : ℂ) • eprFlagGram m d N), ∃ k : ℕ, x = k := by
  rw [card_smul_eprFlagGram hd]
  exact spectrum_bellSum_subset_nat

/-- **The support reflection `R_f` of [AN, Lemma 3] from the swap sums** ([AN, Figure 3], exact
eigenvalue extraction): `phase(X) W = W R_f`, `R_f = 2Π_{supp S_f} - 1`, for every phase rule `g`
agreeing with `posPhase` on the integers. -/
theorem cfc_swapSumOperator_mul_swapEncode_eq_eprFlagGram {d : ℕ} (hd : 0 < d) {g : ℝ → ℝ}
    (hg : ∀ z : ℤ, g z = posPhase z) :
    cfc g (swapSumOperator m N) * swapEncode m N =
      swapEncode m N * suppReflection (eprFlagGram m d N) := by
  have hdR : (0 : ℝ) < (d : ℝ)⁻¹ := by positivity
  rw [eprFlagGram_eq hd, suppReflection_real_smul isHermitian_card_smul_bellSum hdR]
  exact cfc_swapSumOperator_mul_swapEncode hg

theorem conjTranspose_swapEncode_mul_cfc_mul_eq_eprFlagGram {d : ℕ} (hd : 0 < d) {g : ℝ → ℝ}
    (hg : ∀ z : ℤ, g z = posPhase z) :
    (swapEncode m N)ᴴ * cfc g (swapSumOperator m N) * swapEncode m N =
      suppReflection (eprFlagGram m d N) := by
  rw [Matrix.mul_assoc, cfc_swapSumOperator_mul_swapEncode_eq_eprFlagGram hd hg,
    ← Matrix.mul_assoc, conjTranspose_swapEncode_mul_self, Matrix.one_mul]

end NLQC.Core.PortBased
