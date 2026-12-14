module

public import NLQC.Math.CharacterTables

@[expose] public section

/-!
# Complex Hadamard matrices whose rows form a group
-/

namespace NLQC.Math

open Matrix

section SquareOrthogonal

variable {L G : Type*} [Fintype L] [Fintype G] [DecidableEq L] [DecidableEq G]

/-- For a matrix with as many rows as columns, `A Aᴴ = c 1` with `c ≠ 0` gives `Aᴴ A = c 1`. -/
theorem conjTranspose_mul_self_of_mul_conjTranspose {A : Matrix L G ℂ}
    (hcard : Fintype.card L = Fintype.card G) {c : ℂ} (hc : c ≠ 0)
    (h : A * Aᴴ = c • 1) : Aᴴ * A = c • 1 := by
  set e : G ≃ L := Fintype.equivOfCardEq hcard.symm
  set B : Matrix G G ℂ := A.submatrix e id
  have hB : B * (c⁻¹ • Bᴴ) = 1 := by
    have h1 : B * Bᴴ = c • 1 := by
      ext g g'
      have := congrFun (congrFun h (e g)) (e g')
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
        EmbeddingLike.apply_eq_iff_eq] at this
      simpa [B, Matrix.mul_apply, Matrix.one_apply] using this
    rw [Matrix.mul_smul, h1, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hB' : (c⁻¹ • Bᴴ) * B = 1 := mul_eq_one_comm.mp hB
  have h2 : Bᴴ * B = c • 1 := by
    rw [Matrix.smul_mul] at hB'
    have := congrArg (fun X => c • X) hB'
    simpa [smul_smul, mul_inv_cancel₀ hc] using this
  have h3 : Bᴴ * B = Aᴴ * A := by
    ext f f'
    simp only [B, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id]
    exact Equiv.sum_comp e (fun l => star (A l f) * A l f')
  rw [← h3, h2]

/-- For a matrix with as many rows as columns, `Aᴴ A = c 1` with `c ≠ 0` gives `A Aᴴ = c 1`. -/
theorem mul_conjTranspose_self_of_conjTranspose_mul {A : Matrix L G ℂ}
    (hcard : Fintype.card L = Fintype.card G) {c : ℂ} (hc : c ≠ 0)
    (h : Aᴴ * A = c • 1) : A * Aᴴ = c • 1 := by
  have := conjTranspose_mul_self_of_mul_conjTranspose (A := Aᴴ) hcard.symm hc
    (by rwa [conjTranspose_conjTranspose])
  rwa [conjTranspose_conjTranspose] at this

omit [Fintype L] [DecidableEq G] in
/-- Orthogonal rows: proportional rows are equal. -/
theorem eq_of_row_proportional {A : Matrix L G ℂ} {N : ℂ}
    (hA : A * Aᴴ = N • 1) (hnorm : ∀ l f, ‖A l f‖ = 1) {l l' : L} {θ : ℂ}
    (h : ∀ f, A l f = θ * A l' f) [Nonempty G] : l = l' := by
  by_contra hll
  have h0 := congrFun (congrFun hA l) l'
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, hll,
    ↓reduceIte, smul_zero, h] at h0
  have h1 : ∑ f, θ * A l' f * star (A l' f) = θ * Fintype.card G := by
    simp only [mul_assoc, mul_star_self_of_norm_eq_one (hnorm _ _), mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [h1] at h0
  have hθ : θ = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have f := Classical.arbitrary G
  have := hnorm l f
  rw [h f, hθ, zero_mul, norm_zero] at this
  exact zero_ne_one this

end SquareOrthogonal

section TheoremOneA

variable {L R M G : Type*} [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
variable [Fintype M] [DecidableEq M]

/-- **[YGC, Theorem 1(a)] (`eqn15 ⇒ eqn14`).** If `T̂ = L K̂` and `c C = M K̂ D` for a character
table `K̂`, complex permutations `L`, `M`, a diagonal unitary `D` and `c ≠ 0`, then for every
row `l` of `T̂` there is a complex permutation `P̃_l` with `C Z_l = P̃_l C`, where
`Z_l = diag(T̄_{l·})`. -/
theorem exists_complexPerm_of_charTableForm {K : Matrix R G ℂ} (hK : IsCharTable K)
    {Lm : Matrix L R ℂ} (hL : IsComplexPerm Lm) {Mm : Matrix M R ℂ} (hM : IsComplexPerm Mm)
    {D : G → ℂ} {C : Matrix M G ℂ} {c : ℂ} (hc : c ≠ 0)
    (hC : c • C = Mm * K * diagonal D) (l : L) :
    ∃ P : Matrix M M ℂ, IsComplexPerm P ∧
      C * diagonal (fun f => star ((Lm * K) l f)) = P * C := by
  obtain ⟨π, φ, hφ, rfl⟩ := hL
  obtain ⟨τ, μ, hμ, rfl⟩ := hM
  obtain ⟨κ, hκ⟩ := hK.exists_row_star_equiv
  obtain ⟨e, he⟩ := hK.exists_row_mul_equiv (κ (π l))
  have hCe : ∀ m f, C m f = c⁻¹ * (μ m * K (τ m) f * D f) := fun m f => by
    have := congrFun (congrFun hC m) f
    rw [Matrix.smul_apply, smul_eq_mul, mul_diagonal, complexPermMatrix_mul_apply] at this
    rw [← this]; field_simp
  set π' : M ≃ M := τ.trans (e.trans τ.symm)
  have hπ' : ∀ m, τ (π' m) = e (τ m) := fun m => by simp [π']
  refine ⟨complexPermMatrix π' fun m => μ m * star (φ l) * star (μ (π' m)),
    isComplexPerm_complexPermMatrix _ fun m => by
      rw [norm_mul, norm_mul, hμ, norm_star, hφ, norm_star, hμ]; norm_num, ?_⟩
  ext m f
  rw [mul_diagonal, complexPermMatrix_mul_apply, complexPermMatrix_mul_apply, hCe, hCe, hπ',
    ← he, star_mul', hκ]
  have hμμ := star_mul_self_of_norm_eq_one (hμ (π' m))
  linear_combination (-(c⁻¹ * μ m * K (τ m) f * D f * star (φ l) * K (κ (π l)) f)) * hμμ

/-- In the form `eqn15`, `T̂ = L K̂` has orthogonal columns: `T̂ᴴ T̂ = |G| 1`. -/
theorem conjTranspose_mul_self_charTableForm [Fintype L] [DecidableEq L] {K : Matrix R G ℂ}
    (hK : IsCharTable K) {Lm : Matrix L R ℂ} (hL : IsComplexPerm Lm) :
    (Lm * K)ᴴ * (Lm * K) = (Fintype.card G : ℂ) • 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lmᴴ, hL.conjTranspose_mul_self,
    Matrix.one_mul, hK.conjTranspose_mul_self]

/-- In the form `eqn15`, `√N C = M K̂ D` makes `C` an isometry: `Cᴴ C = 1`. -/
theorem conjTranspose_mul_self_of_charTableForm {K : Matrix R G ℂ} (hK : IsCharTable K)
    {Mm : Matrix M R ℂ} (hM : IsComplexPerm Mm) {D : G → ℂ} (hD : ∀ f, ‖D f‖ = 1)
    {C : Matrix M G ℂ} (hC : ((√(Fintype.card G : ℝ) : ℝ) : ℂ) • C = Mm * K * diagonal D) :
    Cᴴ * C = 1 := by
  have hNpos : (0 : ℝ) < Fintype.card G := by
    obtain ⟨H, _, _, β, σ, -⟩ := hK
    rw [Fintype.card_congr β]; exact_mod_cast Fintype.card_pos (α := H)
  set s : ℝ := √(Fintype.card G : ℝ)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hNpos
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hss : (s : ℂ) * s = Fintype.card G := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hNpos.le]; push_cast; rfl
  have h1 : ((s : ℂ) • C)ᴴ * ((s : ℂ) • C) = (Fintype.card G : ℂ) • 1 := by
    rw [hC]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Mmᴴ, hM.conjTranspose_mul_self, Matrix.one_mul,
      ← Matrix.mul_assoc Kᴴ, hK.conjTranspose_mul_self, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    ext f f'
    simp only [diagonal_apply, Pi.star_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; exact star_mul_self_of_norm_eq_one (hD f)
    · rfl
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, hss] at h1
  have := congrArg (fun X => ((Fintype.card G : ℂ))⁻¹ • X) h1
  simp only [smul_smul] at this
  rwa [inv_mul_cancel₀ (by exact_mod_cast hNpos.ne'), one_smul, one_smul] at this

end TheoremOneA

section TheoremOneB

variable {L G : Type} [Fintype L] [DecidableEq L] [Fintype G] [DecidableEq G]

theorem star_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ :=
  (eq_inv_of_mul_eq_one_left (star_mul_self_of_norm_eq_one hz))

theorem ne_zero_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := fun h => by
  rw [h, norm_zero] at hz; exact zero_ne_one hz

omit [DecidableEq L] [DecidableEq G] in
/-- Linearly independent rows `T_l ∈ ℂ^G`, `|L| = |G|`: a linear functional vanishing on every
row vanishes. -/
theorem eq_zero_of_forall_rows {T : Matrix L G ℂ} (hcard : Fintype.card L = Fintype.card G)
    (hli : LinearIndependent ℂ fun l => T l) {φ : (G → ℂ) →ₗ[ℂ] ℂ} (h : ∀ l, φ (T l) = 0) :
    φ = 0 := by
  have hspan : Submodule.span ℂ (Set.range fun l => T l) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_fintype_fun_eq_card, hcard])
  have hle : Submodule.span ℂ (Set.range fun l => T l) ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact h l)
  rw [hspan, top_le_iff, LinearMap.ker_eq_top] at hle
  exact hle

omit [Fintype G] [DecidableEq G] in
/-- Proportional rows of a matrix with linearly independent rows are equal. -/
theorem eq_of_row_proportional_of_linearIndependent {T : Matrix L G ℂ}
    (hli : LinearIndependent ℂ fun l => T l) {l l' : L} {θ : ℂ} (h : ∀ f, T l f = θ * T l' f) :
    l = l' := by
  by_contra hll
  have h0 : ∑ k, (Pi.single l 1 - Pi.single l' θ : L → ℂ) k • T k = 0 := by
    funext f
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
    rw [h f, sub_self]
  have := Fintype.linearIndependent_iff.mp hli _ h0 l
  simp [hll] at this

omit [DecidableEq G] in
/-- **[YGC, Theorem 1(b)], core.** Let `T̂` (`|L| = |G|`) have nonzero entries and linearly
independent rows, closed under entrywise products up to unit phases. Then `T̂ = diag(α) K̂` for a
character table `K̂` and unit phases `α`. The rows of `K̂` (rows of `T̂` normalized by a fixed
column) form a finite abelian group `H`, the columns are characters of `H`, and the transpose
is a character table by double duality. -/
theorem exists_charTable_of_rows_mul_core [Nonempty G] {T : Matrix L G ℂ}
    (hcard : Fintype.card L = Fintype.card G) (hT0 : ∀ l f, T l f ≠ 0)
    (hli : LinearIndependent ℂ fun l => T l)
    (hcl : ∀ l l', ∃ (l'' : L) (θ : ℂ), ‖θ‖ = 1 ∧ ∀ f, T l f * T l' f = θ * T l'' f) :
    ∃ K : Matrix L G ℂ, IsCharTable K ∧ ∃ α : L → ℂ, (∀ l, ‖α l‖ = 1) ∧ T = diagonal α * K := by
  classical
  set f₀ := Classical.arbitrary G
  set α : L → ℂ := fun l => T l f₀
  set K : Matrix L G ℂ := of fun l f => T l f / T l f₀
  have hTK : ∀ l f, T l f = α l * K l f := fun l f => by
    simp only [K, α, of_apply]; field_simp [hT0 l f₀]
  have hK0 : ∀ l f, K l f ≠ 0 := fun l f => div_ne_zero (hT0 l f) (hT0 l f₀)
  -- the normalized rows are closed under entrywise products
  have hclK : ∀ l l', ∃ l'', ∀ f, K l f * K l' f = K l'' f := by
    intro l l'
    obtain ⟨l'', θ, -, hθ⟩ := hcl l l'
    refine ⟨l'', fun f => ?_⟩
    have h0 := hθ f₀
    have hθ0 : θ ≠ 0 := fun h => by
      rw [h, zero_mul] at h0; exact mul_ne_zero (hT0 l f₀) (hT0 l' f₀) h0
    simp only [K, of_apply]
    rw [div_mul_div_comm, hθ f, h0]
    field_simp [hT0 l'' f₀, hθ0]
  -- distinct rows
  have hKinj : ∀ l l', (∀ f, K l f = K l' f) → l = l' := by
    intro l l' h
    refine eq_of_row_proportional_of_linearIndependent hli (θ := α l / α l') fun f => ?_
    have hα : α l' ≠ 0 := hT0 l' f₀
    rw [hTK l f, hTK l' f, h f]
    field_simp
  -- the rows as a finite subgroup of `G → ℂˣ`
  set u : L → G → ℂˣ := fun l f => Units.mk0 (K l f) (hK0 l f)
  have hu_inj : Function.Injective u := fun l l' h => hKinj l l' fun f => by
    have := congrArg Units.val (congrFun h f)
    simpa [u] using this
  have hu_mul : ∀ l l', ∃ l'', u l * u l' = u l'' := fun l l' => by
    obtain ⟨l'', h⟩ := hclK l l'
    exact ⟨l'', funext fun f => Units.ext (by simp [u, h f])⟩
  choose mulIdx hmulIdx using hu_mul
  have hsurj : ∀ l, Function.Surjective (mulIdx l) := fun l => by
    refine Finite.injective_iff_surjective.mp fun a b hab => hu_inj ?_
    have ha := hmulIdx l a
    have hb := hmulIdx l b
    rw [hab] at ha
    exact mul_left_cancel (ha.trans hb.symm)
  have hLne : Nonempty L := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
  have hone : ∃ l, u l = 1 := by
    obtain ⟨l₁⟩ := hLne
    obtain ⟨l', hl'⟩ := hsurj l₁ l₁
    refine ⟨l', ?_⟩
    have := hmulIdx l₁ l'
    rw [hl'] at this
    exact mul_eq_left.mp this
  have hinv : ∀ l, ∃ l', u l' = (u l)⁻¹ := by
    intro l
    obtain ⟨l₁, hl₁⟩ := hone
    obtain ⟨l', hl'⟩ := hsurj l l₁
    refine ⟨l', ?_⟩
    have := hmulIdx l l'
    rw [hl', hl₁] at this
    exact eq_inv_of_mul_eq_one_right this
  let S : Subgroup (G → ℂˣ) :=
    { carrier := Set.range u
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨mulIdx a b, (hmulIdx a b).symm⟩
      one_mem' := by
        obtain ⟨l, hl⟩ := hone
        exact ⟨l, hl⟩
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := hinv a
        exact ⟨b, hb⟩ }
  have hmemS : ∀ l, u l ∈ S := fun l => ⟨l, rfl⟩
  have : Finite S := Finite.of_surjective (fun l => (⟨u l, hmemS l⟩ : S))
    (by rintro ⟨_, l, rfl⟩; exact ⟨l, rfl⟩)
  let _ : Fintype S := Fintype.ofFinite _
  -- entries of `K` are roots of unity, so have modulus one
  have hKnorm : ∀ l f, ‖K l f‖ = 1 := fun l f => by
    have h := congrArg (fun x : S => ((x : G → ℂˣ) f : ℂ)) (pow_card_eq_one (x := (⟨u l, hmemS l⟩ :
      S)))
    simp only [SubgroupClass.coe_pow, Pi.pow_apply, Units.val_pow_eq_pow_val, OneMemClass.coe_one,
      Pi.one_apply, Units.val_one, u, Units.val_mk0] at h
    have h1 := congrArg norm h
    rw [norm_pow, norm_one] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp h1
  -- the normalizing phases have modulus one (a finite set of positive reals closed under
  -- products is `{1}`)
  have hαmul : ∀ l l', ∃ l'', ‖α l‖ * ‖α l'‖ = ‖α l''‖ := fun l l' => by
    obtain ⟨l'', θ, hθ1, hθ⟩ := hcl l l'
    refine ⟨l'', ?_⟩
    have := congrArg norm (hθ f₀)
    rwa [norm_mul, norm_mul, hθ1, one_mul] at this
  have hαpos : ∀ l, 0 < ‖α l‖ := fun l => norm_pos_iff.mpr (hT0 l f₀)
  have hα : ∀ l, ‖α l‖ = 1 := by
    obtain ⟨lmax, hmax⟩ := Finite.exists_max fun l => ‖α l‖
    obtain ⟨lmin, hmin⟩ := Finite.exists_min fun l => ‖α l‖
    have hle : ‖α lmax‖ ≤ 1 := by
      obtain ⟨l'', h⟩ := hαmul lmax lmax
      have := hmax l''
      nlinarith [hαpos lmax]
    have hge : 1 ≤ ‖α lmin‖ := by
      obtain ⟨l'', h⟩ := hαmul lmin lmin
      have := hmin l''
      nlinarith [hαpos lmin]
    exact fun l => le_antisymm ((hmax l).trans hle) (hge.trans (hmin l))
  let _ : Fintype (Additive S) := Fintype.ofFinite _
  have hιinj : Function.Injective fun l => Additive.ofMul (⟨u l, hmemS l⟩ : S) := by
    intro a b h
    apply hu_inj
    exact congrArg Subtype.val (Additive.ofMul.injective h)
  have hιsurj : Function.Surjective fun l => Additive.ofMul (⟨u l, hmemS l⟩ : S) := by
    intro h
    obtain ⟨l, hl⟩ : ((Additive.toMul h : S) : G → ℂˣ) ∈ Set.range u := (Additive.toMul h).2
    exact ⟨l, by apply Additive.toMul.injective; exact Subtype.ext hl⟩
  let ι : L ≃ Additive S := Equiv.ofBijective _ ⟨hιinj, hιsurj⟩
  let ev : G → AddChar (Additive S) ℂ := fun f =>
    { toFun := fun h => (((Additive.toMul h : S) : G → ℂˣ) f : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b => by simp }
  have hev : ∀ l f, K l f = ev f (ι l) := fun l f => by
    show K l f = ((u l f : ℂˣ) : ℂ)
    simp [u]
  -- distinct columns: equal columns `f ≠ f'` would put every row in a hyperplane
  have hev_inj : Function.Injective ev := by
    intro f f' h
    have hcol : ∀ l, T l f = T l f' := fun l => by
      rw [hTK l f, hTK l f', hev l f, hev l f', h]
    by_contra hff
    have hz := eq_zero_of_forall_rows hcard hli
      (φ := (LinearMap.proj f : (G → ℂ) →ₗ[ℂ] ℂ) - LinearMap.proj f') fun l => by
        rw [LinearMap.sub_apply]
        change T l f - T l f' = 0
        rw [hcol l, sub_self]
    have := LinearMap.congr_fun hz (Pi.single f 1)
    simp [Ne.symm hff] at this
  have hev_bij : Function.Bijective ev := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hev_inj, ?_⟩
    rw [AddChar.card_eq, ← Fintype.card_congr ι, hcard]
  have hKt : IsCharTable Kᵀ :=
    ⟨Additive S, inferInstance, inferInstance, ι, Equiv.ofBijective ev hev_bij,
      fun f l => by simp [hev]⟩
  refine ⟨K, by simpa using hKt.transpose, α, hα, ?_⟩
  ext l f
  rw [diagonal_mul, hTK]

/-- **[YGC, Theorem 1(b)], as stated.** If the rows of a square matrix `T̂` (`|L| = |G|`) are
linearly independent and form a group up to unit phases under entrywise multiplication (an
identity row `e`, inverses and closure), then `T̂ = diag(α) K̂` (`eqn15`) for a character table
`K̂` and unit phases `α`. In particular all entries have modulus one. -/
theorem exists_charTable_of_rows_group [Nonempty G] {T : Matrix L G ℂ}
    (hcard : Fintype.card L = Fintype.card G) (hli : LinearIndependent ℂ fun l => T l) (e : L)
    (hid : ∀ l, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ f, T e f * T l f = θ * T l f)
    (hinv : ∀ l, ∃ (l' : L) (θ : ℂ), ‖θ‖ = 1 ∧ ∀ f, T l f * T l' f = θ * T e f)
    (hcl : ∀ l l', ∃ (l'' : L) (θ : ℂ), ‖θ‖ = 1 ∧ ∀ f, T l f * T l' f = θ * T l'' f) :
    ∃ K : Matrix L G ℂ, IsCharTable K ∧ ∃ α : L → ℂ, (∀ l, ‖α l‖ = 1) ∧ T = diagonal α * K := by
  classical
  -- every column has a nonzero entry
  have hcol : ∀ f, ∃ l, T l f ≠ 0 := by
    intro f
    by_contra hall
    simp only [not_exists, not_not] at hall
    have hz := eq_zero_of_forall_rows hcard hli (φ := LinearMap.proj f) fun l => by
      change T l f = 0; exact hall l
    have := LinearMap.congr_fun hz (Pi.single f 1)
    simp at this
  -- the identity row has no zero entry
  have he0 : ∀ f, T e f ≠ 0 := by
    intro f he
    obtain ⟨l, hl⟩ := hcol f
    obtain ⟨θ, hθ1, hθ⟩ := hid l
    have h := hθ f
    rw [he, zero_mul] at h
    have hθ0 : θ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hθ1; exact zero_ne_one hθ1
    exact mul_ne_zero hθ0 hl h.symm
  -- hence no row has a zero entry
  have hT0 : ∀ l f, T l f ≠ 0 := by
    intro l f hlf
    obtain ⟨l', θ, hθ1, hθ⟩ := hinv l
    have h := hθ f
    rw [hlf, zero_mul] at h
    have hθ0 : θ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hθ1; exact zero_ne_one hθ1
    exact mul_ne_zero hθ0 (he0 f) h.symm
  exact exists_charTable_of_rows_mul_core hcard hT0 hli hcl

omit [DecidableEq G] in
/-- Orthogonal nonzero-norm rows are linearly independent. -/
theorem linearIndependent_of_mul_conjTranspose {T : Matrix L G ℂ} {N : ℂ} (hN : N ≠ 0)
    (horth : T * Tᴴ = N • 1) : LinearIndependent ℂ fun l => T l := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have h := congrArg (fun v : G → ℂ => ∑ f, v f * star (T l f)) hc
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, Finset.sum_mul] at h
  rw [Finset.sum_comm] at h
  have h2 : ∀ k, ∑ f, c k * T k f * star (T l f) = c k * (N * if k = l then 1 else 0) := by
    intro k
    have := congrFun (congrFun horth k) l
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at this
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at h
  exact (mul_eq_zero.mp h).resolve_right hN

omit [DecidableEq G] in
/-- **[YGC, Theorem 1(b)] for complex Hadamard matrices.** Let `T̂` be a square matrix with
unit-modulus entries and orthogonal rows (`T̂ T̂ᴴ = N 1`, `N = |G|`), whose rows are closed under
entrywise products up to phases. Then `T̂ = diag(α) K̂` for a character table `K̂` and unit
phases `α`. -/
theorem exists_charTable_of_rows_mul [Nonempty G] {T : Matrix L G ℂ}
    (hcard : Fintype.card L = Fintype.card G) (hnorm : ∀ l f, ‖T l f‖ = 1)
    (horth : T * Tᴴ = (Fintype.card G : ℂ) • 1)
    (hcl : ∀ l l', ∃ l'' θ, ∀ f, T l f * T l' f = θ * T l'' f) :
    ∃ K : Matrix L G ℂ, IsCharTable K ∧ ∃ α : L → ℂ, (∀ l, ‖α l‖ = 1) ∧ T = diagonal α * K := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine exists_charTable_of_rows_mul_core hcard (fun l f => ne_zero_of_norm_eq_one (hnorm l f))
    (linearIndependent_of_mul_conjTranspose hN horth) fun l l' => ?_
  obtain ⟨l'', θ, hθ⟩ := hcl l l'
  refine ⟨l'', θ, ?_, hθ⟩
  have := congrArg norm (hθ (Classical.arbitrary G))
  rw [norm_mul, norm_mul, hnorm, hnorm, hnorm, one_mul, mul_one] at this
  exact this.symm

end TheoremOneB

section TheoremTwo

variable {L M G : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
variable [Fintype G] [DecidableEq G]

/-- **[YGC, Theorem 2] (`eqn14 ⇒ eqn15, eqn16`).** Let `T̂` (`L × G`, `|L| = |G| = N`) have
unit-modulus entries and orthogonal columns (`T̂ᴴ T̂ = N 1`, a complex Hadamard matrix), and let
`Z_l = diag(T̄_{l·})`. Let `C` (`M × G`, `|M| = N`) be an isometry with a row `m₀` of nonzero
entries, and let `C Z_l = P̃_l C` with complex permutations `P̃_l` for every `l`. Then
1. the `Z_l` form a group up to phases: `Z_l Z_{l'} = θ Z_{l''}` with `|θ| = 1`;
2. (`eqn15`) `T̂ = L K̂` and `√N C = M K̂ D` for a character table `K̂`, complex permutations
   `L`, `M` and a diagonal unitary `D`;
3. (`eqn16`) `C = P T D` with `T = T̂/√N`, a complex permutation `P` and a diagonal unitary `D`.
-/
theorem charTableForm_of_eqn14 [Nonempty G] {T : Matrix L G ℂ}
    (hcardL : Fintype.card L = Fintype.card G) (hcardM : Fintype.card M = Fintype.card G)
    (hnorm : ∀ l f, ‖T l f‖ = 1) (horth : Tᴴ * T = (Fintype.card G : ℂ) • 1)
    {C : Matrix M G ℂ} (hCu : Cᴴ * C = 1) {m₀ : M} (hC0 : ∀ f, C m₀ f ≠ 0)
    {P : L → Matrix M M ℂ} (hP : ∀ l, IsComplexPerm (P l))
    (h14 : ∀ l, C * diagonal (fun f => star (T l f)) = P l * C) :
    (∀ l l', ∃ (l'' : L) (θ : ℂ), ‖θ‖ = 1 ∧
      diagonal (fun f => star (T l f)) * diagonal (fun f => star (T l' f)) =
        θ • diagonal (fun f => star (T l'' f))) ∧
    (∃ K : Matrix L G ℂ, IsCharTable K ∧ ∃ Lm : Matrix L L ℂ, IsComplexPerm Lm ∧ T = Lm * K ∧
      ∃ Mm : Matrix M L ℂ, IsComplexPerm Mm ∧ ∃ D : G → ℂ, (∀ f, ‖D f‖ = 1) ∧
        ((√(Fintype.card G : ℝ) : ℝ) : ℂ) • C = Mm * K * diagonal D) ∧
    (∃ Pm : Matrix M L ℂ, IsComplexPerm Pm ∧ ∃ D : G → ℂ, (∀ f, ‖D f‖ = 1) ∧
      C = Pm * ((((√(Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) • T) * diagonal D) := by
  classical
  have hNpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have horthR : T * Tᴴ = (Fintype.card G : ℂ) • 1 :=
    mul_conjTranspose_self_of_conjTranspose_mul hcardL hN horth
  have hT0 : ∀ l f, T l f ≠ 0 := fun l f => ne_zero_of_norm_eq_one (hnorm l f)
  choose π φ hφ hPeq using hP
  have hφ0 : ∀ l m, φ l m ≠ 0 := fun l m => ne_zero_of_norm_eq_one (hφ l m)
  have h14' : ∀ l m f, C m f * star (T l f) = φ l m * C (π l m) f := fun l m f => by
    have := congrFun (congrFun (h14 l) m) f
    rwa [mul_diagonal, hPeq, complexPermMatrix_mul_apply] at this
  set a : G → ℂ := fun f => C m₀ f
  set ρ : L → M := fun l => π l m₀
  have hCρ : ∀ l f, C (ρ l) f = star (φ l m₀) * star (T l f) * a f := fun l f => by
    have h := h14' l m₀ f
    have hs := star_mul_self_of_norm_eq_one (hφ l m₀)
    simp only [ρ, a]
    linear_combination (-(star (φ l m₀))) * h + (-(C (π l m₀) f)) * hs
  -- `ρ` is a bijection
  have hρinj : Function.Injective ρ := by
    intro l l' h
    have hrow : ∀ f, T l f = (φ l' m₀ / φ l m₀) * T l' f := fun f => by
      have e1 := hCρ l f
      have e2 := hCρ l' f
      rw [h] at e1
      have e3 : star (φ l m₀) * star (T l f) = star (φ l' m₀) * star (T l' f) :=
        mul_right_cancel₀ (hC0 f) (e1.symm.trans e2)
      have e4 := congrArg star e3
      simp only [star_mul', star_star] at e4
      field_simp [hφ0 l m₀]
      linear_combination e4
    exact eq_of_row_proportional horthR hnorm hrow
  have hρbij : Function.Bijective ρ :=
    (Fintype.bijective_iff_injective_and_card ρ).mpr ⟨hρinj, hcardL.trans hcardM.symm⟩
  set ρe : L ≃ M := Equiv.ofBijective ρ hρbij
  -- closure of the rows up to phases
  have hclose : ∀ l l', ∃ (l'' : L) (θ : ℂ), ‖θ‖ = 1 ∧ ∀ f,
      star (T l f) * star (T l' f) = θ * star (T l'' f) := by
    intro l l'
    set l'' := ρe.symm (π l (ρ l'))
    have hl'' : ρ l'' = π l (ρ l') := ρe.apply_symm_apply _
    refine ⟨l'', φ l (ρ l') * star (φ l'' m₀) * φ l' m₀, ?_, fun f => ?_⟩
    · rw [norm_mul, norm_mul, hφ, norm_star, hφ, hφ]; norm_num
    · have h := h14' l (ρ l') f
      rw [← hl'', hCρ, hCρ] at h
      have hs := mul_star_self_of_norm_eq_one (hφ l' m₀)
      have h2 : star (φ l' m₀) * (star (T l' f) * star (T l f)) =
          star (φ l' m₀) * (φ l (ρ l') * star (φ l'' m₀) * φ l' m₀ * star (T l'' f)) := by
        apply mul_right_cancel₀ (hC0 f)
        linear_combination h - (φ l (ρ l') * star (φ l'' m₀) * star (T l'' f) * a f) * hs
      have h3 := mul_left_cancel₀ (star_ne_zero.mpr (hφ0 l' m₀)) h2
      linear_combination h3
  refine ⟨fun l l' => ?_, ?_⟩
  · obtain ⟨l'', θ, hθ, h⟩ := hclose l l'
    refine ⟨l'', θ, hθ, ?_⟩
    rw [diagonal_mul_diagonal, ← diagonal_smul]
    congr 1
    funext f
    exact h f
  -- Theorem 1(b) applies to `T̂`
  have hcl : ∀ l l', ∃ l'' θ, ∀ f, T l f * T l' f = θ * T l'' f := by
    intro l l'
    obtain ⟨l'', θ, -, h⟩ := hclose l l'
    refine ⟨l'', star θ, fun f => ?_⟩
    have := congrArg star (h f)
    simpa [star_mul'] using this
  obtain ⟨K, hK, α, hα, hTα⟩ := exists_charTable_of_rows_mul hcardL hnorm horthR hcl
  have hTK : ∀ l f, T l f = α l * K l f := fun l f => by
    rw [hTα, diagonal_mul]
  obtain ⟨κ, hκ⟩ := hK.exists_row_star_equiv
  set s : ℝ := √(Fintype.card G : ℝ)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hNpos
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  set μ : M → ℂ := fun m => star (φ (ρe.symm m) m₀) * star (α (ρe.symm m))
  have hμ : ∀ m, ‖μ m‖ = 1 := fun m => by
    simp only [μ, norm_mul, norm_star, hφ, hα, mul_one]
  have hCm : ∀ m f, C m f = μ m * K (κ (ρe.symm m)) f * a f := fun m f => by
    have h := hCρ (ρe.symm m) f
    have hm : ρ (ρe.symm m) = m := ρe.apply_symm_apply m
    rw [hm, hTK, star_mul', hκ] at h
    rw [h]; simp only [μ]; ring
  -- the column normalization `|a f| = 1/√N`
  have hD : ∀ f, ‖(s : ℂ) * a f‖ = 1 := by
    intro f
    have h := congrFun (congrFun hCu f) f
    simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] at h
    have hterm : ∀ m, star (C m f) * C m f = ((‖a f‖ ^ 2 : ℝ) : ℂ) := fun m => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hCm, norm_mul,
        norm_mul, hμ, hK.norm_eq_one, one_mul, one_mul]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardM] at h
    have h' : (Fintype.card G : ℝ) * ‖a f‖ ^ 2 = 1 := by exact_mod_cast h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    have hss : s ^ 2 = Fintype.card G := Real.sq_sqrt hNpos.le
    have : (s * ‖a f‖) ^ 2 = 1 := by rw [mul_pow, hss, h']
    exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).mp this
  set D : G → ℂ := fun f => (s : ℂ) * a f
  set τ : M ≃ L := ρe.symm.trans κ
  have heqn15 : (s : ℂ) • C = complexPermMatrix τ μ * K * diagonal D := by
    ext m f
    rw [Matrix.smul_apply, smul_eq_mul, mul_diagonal, complexPermMatrix_mul_apply, hCm]
    simp only [τ, D, Equiv.trans_apply]
    ring
  refine ⟨⟨K, hK, diagonal α, isComplexPerm_diagonal hα, hTα, complexPermMatrix τ μ,
    isComplexPerm_complexPermMatrix τ hμ, D, hD, heqn15⟩,
    complexPermMatrix τ μ * diagonal (fun l => star (α l)),
    (isComplexPerm_complexPermMatrix τ hμ).mul (isComplexPerm_diagonal fun l => by
      rw [norm_star, hα]), D, hD, ?_⟩
  ext m f
  rw [complexPermMatrix_mul_diagonal, mul_diagonal, complexPermMatrix_mul_apply,
    Matrix.smul_apply, smul_eq_mul, hTK, hCm]
  have hαα := star_mul_self_of_norm_eq_one (hα (τ m))
  simp only [τ, D, Equiv.trans_apply] at hαα ⊢
  have hss : (s : ℂ)⁻¹ * s = 1 := inv_mul_cancel₀ hsC
  push_cast
  linear_combination (-(μ m * K (κ (ρe.symm m)) f * a f * ((s : ℂ)⁻¹ * s))) * hαα -
    (μ m * K (κ (ρe.symm m)) f * a f) * hss

end TheoremTwo

end NLQC.Math
