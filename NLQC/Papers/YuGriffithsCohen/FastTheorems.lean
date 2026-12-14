module

public import NLQC.Core.Protocols.DoubleGroupFast
public import NLQC.Core.Protocols.ControlledAbelian
public import NLQC.Math.CharacterHadamard
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Yu–Griffiths–Cohen: the fast conditions of Sections II and III
-/

namespace NLQC.Papers.YuGriffithsCohen

open Matrix Complex NLQC NLQC.Core NLQC.Math
open scoped Kronecker

section Bob

variable {G : Type} [Group G]

/-- Bob's gate `C = ∑_{f, g} λ(g, g⁻¹f) c(g⁻¹f) |g⟩⟨f|` ([YGC] `eqn13`). -/
def bobGate (lam : G → G → ℂ) (c : G → ℂ) : Matrix G G ℂ :=
  of fun g f => lam g (g⁻¹ * f) * c (g⁻¹ * f)

end Bob

section TheoremOne

variable {G ιA ιB L R : Type} [Group G] [Fintype G] [DecidableEq G]
variable [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

omit [Fintype L] [DecidableEq L] in
/-- **[YGC, Theorem 1(a)]** If `T̂ = L K̂` and `√N C = M K̂ D` (`eqn15`) with a character table
`K̂` of an Abelian group of order `N`, complex permutations `L`, `M` and a diagonal unitary `D`,
then for every `l` there is a complex permutation `P̃_l` with `C Z_l = P̃_l C` (`eqn14`). -/
theorem theorem_one_a {K : Matrix R G ℂ} (hK : IsCharTable K) {Lm : Matrix L R ℂ}
    (hL : IsComplexPerm Lm) {Mm : Matrix G R ℂ} (hM : IsComplexPerm Mm) {D : G → ℂ}
    {C : Matrix G G ℂ} (hC : ((√(Fintype.card G : ℝ) : ℝ) : ℂ) • C = Mm * K * diagonal D)
    (l : L) :
    ∃ P : Matrix G G ℂ, IsComplexPerm P ∧
      C * diagonal (fun f => star ((Lm * K) l f)) = P * C := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  exact exists_complexPerm_of_charTableForm hK hL hM
    (by exact_mod_cast (Real.sqrt_pos.mpr hN).ne') hC l

/-- **[YGC, Theorem 1] as an exact LOSCC protocol.** Let `Γ(f) = U(f) ⊗ V(f)` be local unitaries
with `Γ(g) Γ(h) = λ(g, h) Γ(gh)` and let Bob's gate `C` (`eqn13`) satisfy `√N C = M K̂ D`
(`eqn15`) for a character table `K̂`, a complex permutation `M` and a diagonal unitary `D`;
let `T̂ = L K̂` for a complex permutation `L`. Then `𝒰 = ∑_f c(f) Γ(f)` is unitary and the fast
protocol (Alice reads out `T = T̂/√N`, Bob reads out `C`) implements it exactly with a maximally
entangled resource of Schmidt rank `N`. -/
theorem theorem_one (ΓA : G → Matrix ιA ιA ℂ) (ΓB : G → Matrix ιB ιB ℂ)
    (hΓA : ∀ f, ΓA f ∈ unitaryGroup ιA ℂ) (hΓB : ∀ f, ΓB f ∈ unitaryGroup ιB ℂ)
    (lam : G → G → ℂ) (c : G → ℂ)
    (hmul : ∀ g f, (ΓA g ⊗ₖ ΓB g) * (ΓA f ⊗ₖ ΓB f) = lam g f • (ΓA (g * f) ⊗ₖ ΓB (g * f)))
    {K : Matrix R G ℂ} (hK : IsCharTable K) {Lm : Matrix L R ℂ} (hL : IsComplexPerm Lm)
    {Mm : Matrix G R ℂ} (hM : IsComplexPerm Mm) {D : G → ℂ} (hD : ∀ f, ‖D f‖ = 1)
    (hC : ((√(Fintype.card G : ℝ) : ℝ) : ℂ) • bobGate lam c = Mm * K * diagonal D) :
    ∑ f, c f • (ΓA f ⊗ₖ ΓB f) ∈ unitaryGroup (ιA × ιB) ℂ ∧
      HasExactLOSCC (∑ f, c f • (ΓA f ⊗ₖ ΓB f)) (Fintype.card G) := by
  obtain ⟨π, φ, hφ, hLeq⟩ := hL
  have hnorm : ∀ l f, ‖(Lm * K) l f‖ = 1 := fun l f => by
    rw [hLeq, complexPermMatrix_mul_apply, norm_mul, hφ, hK.norm_eq_one, one_mul]
  have hcard : Fintype.card L = Fintype.card G := by
    rw [Fintype.card_congr π, hK.card_eq]
  refine hasExactLOSCC_of_eqn14 ΓA ΓB hΓA hΓB lam c hmul hnorm
    (conjTranspose_mul_self_charTableForm hK ⟨π, φ, hφ, hLeq⟩) hcard
    (conjTranspose_mul_self_of_charTableForm hK hM hD hC) (fun _ _ => rfl)
    (P := fun l => Classical.choose (theorem_one_a hK ⟨π, φ, hφ, hLeq⟩ hM hC l))
    (fun l => (Classical.choose_spec (theorem_one_a hK ⟨π, φ, hφ, hLeq⟩ hM hC l)).1)
    (fun l => (Classical.choose_spec (theorem_one_a hK ⟨π, φ, hφ, hLeq⟩ hM hC l)).2)

omit [Group G] in
/-- **[YGC, Theorem 1(b)]** If the rows of an `N × N` matrix `T̂` are linearly independent and
form a group up to phases under entrywise multiplication (an identity row `e`, inverses and
closure, with unit phases), then `T̂ = L K̂` (`eqn15`) for a character table `K̂` and a
(diagonal) complex permutation `L`; in particular `|T̂_{lf}| = 1`. -/
theorem theorem_one_b [Nonempty G] {T : Matrix L G ℂ}
    (hcard : Fintype.card L = Fintype.card G) (hli : LinearIndependent ℂ fun l => T l) (e : L)
    (hid : ∀ l, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ f, T e f * T l f = θ * T l f)
    (hinv : ∀ l, ∃ (l' : L) (θ : ℂ), ‖θ‖ = 1 ∧ ∀ f, T l f * T l' f = θ * T e f)
    (hcl : ∀ l l', ∃ (l'' : L) (θ : ℂ), ‖θ‖ = 1 ∧ ∀ f, T l f * T l' f = θ * T l'' f) :
    ∃ K : Matrix L G ℂ, IsCharTable K ∧ ∃ Lm : Matrix L L ℂ, IsComplexPerm Lm ∧ T = Lm * K := by
  obtain ⟨K, hK, α, hα, hT⟩ := exists_charTable_of_rows_group hcard hli e hid hinv hcl
  exact ⟨K, hK, diagonal α, isComplexPerm_diagonal hα, hT⟩

omit [Group G] [DecidableEq G] in
/-- **[YGC, Theorem 1(b)] for complex Hadamard matrices**: if `|T̂_{lf}| = 1`, `T̂ T̂ᴴ = N 1`
and the rows are closed under entrywise products up to phases, then `T̂ = L K̂`. -/
theorem theorem_one_b_hadamard [Nonempty G] {T : Matrix L G ℂ}
    (hcard : Fintype.card L = Fintype.card G) (hnorm : ∀ l f, ‖T l f‖ = 1)
    (horth : T * Tᴴ = (Fintype.card G : ℂ) • 1)
    (hcl : ∀ l l', ∃ l'' θ, ∀ f, T l f * T l' f = θ * T l'' f) :
    ∃ K : Matrix L G ℂ, IsCharTable K ∧ ∃ Lm : Matrix L L ℂ, IsComplexPerm Lm ∧ T = Lm * K := by
  obtain ⟨K, hK, α, hα, hT⟩ := exists_charTable_of_rows_mul hcard hnorm horth hcl
  exact ⟨K, hK, diagonal α, isComplexPerm_diagonal hα, hT⟩

end TheoremOne

section TheoremTwo

variable {G ιA ιB L : Type} [Group G] [Fintype G] [DecidableEq G]
variable [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
variable [Fintype L] [DecidableEq L]

/-- **[YGC, Theorem 2]** Let `T̂` be a complex Hadamard matrix (`|T̂_{lf}| = 1`,
`T̂ᴴ T̂ = N 1`, `|L| = N`) and `Z_l = diag(T̄_{l·})`. If a unitary `C` with a row `m₀` of nonzero
entries satisfies `C Z_l = P̃_l C` (`eqn14`) with complex permutations `P̃_l`, then
1. the `Z_l` form a group up to phases;
2. `T̂ = L K̂` and `√N C = M K̂ D` (`eqn15`) for a character table `K̂`, complex permutations `L`,
   `M` and a diagonal unitary `D`;
3. `C = P T D` (`eqn16`) for a complex permutation `P`, `T = T̂/√N` and a diagonal unitary `D`.
-/
theorem theorem_two {That : Matrix L G ℂ} (hcard : Fintype.card L = Fintype.card G)
    (hnorm : ∀ l f, ‖That l f‖ = 1) (horth : Thatᴴ * That = (Fintype.card G : ℂ) • 1)
    {C : Matrix G G ℂ} (hCu : Cᴴ * C = 1) {m₀ : G} (hC0 : ∀ f, C m₀ f ≠ 0)
    {P : L → Matrix G G ℂ} (hP : ∀ l, IsComplexPerm (P l))
    (h14 : ∀ l, C * diagonal (fun f => star (That l f)) = P l * C) :
    (∀ l l', ∃ (l'' : L) (θ : ℂ), ‖θ‖ = 1 ∧
      diagonal (fun f => star (That l f)) * diagonal (fun f => star (That l' f)) =
        θ • diagonal (fun f => star (That l'' f))) ∧
    (∃ K : Matrix L G ℂ, IsCharTable K ∧ ∃ Lm : Matrix L L ℂ, IsComplexPerm Lm ∧
      That = Lm * K ∧ ∃ Mm : Matrix G L ℂ, IsComplexPerm Mm ∧ ∃ D : G → ℂ,
        (∀ f, ‖D f‖ = 1) ∧ ((√(Fintype.card G : ℝ) : ℝ) : ℂ) • C = Mm * K * diagonal D) ∧
    (∃ Pm : Matrix G L ℂ, IsComplexPerm Pm ∧ ∃ D : G → ℂ, (∀ f, ‖D f‖ = 1) ∧
      C = Pm * ((((√(Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) • That) * diagonal D) :=
  charTableForm_of_eqn14 hcard rfl hnorm horth hCu hC0 hP h14

omit [DecidableEq L] in
/-- **[YGC, Theorem 2] as an exact LOSCC protocol**: if Bob's gate `C` (`eqn13`) is unitary and
satisfies `eqn14` for a complex Hadamard `T̂`, then `𝒰` is unitary and the fast protocol
implements it exactly with Schmidt rank `N`. -/
theorem theorem_two_protocol (ΓA : G → Matrix ιA ιA ℂ) (ΓB : G → Matrix ιB ιB ℂ)
    (hΓA : ∀ f, ΓA f ∈ unitaryGroup ιA ℂ) (hΓB : ∀ f, ΓB f ∈ unitaryGroup ιB ℂ)
    (lam : G → G → ℂ) (c : G → ℂ)
    (hmul : ∀ g f, (ΓA g ⊗ₖ ΓB g) * (ΓA f ⊗ₖ ΓB f) = lam g f • (ΓA (g * f) ⊗ₖ ΓB (g * f)))
    {That : Matrix L G ℂ} (hcard : Fintype.card L = Fintype.card G)
    (hnorm : ∀ l f, ‖That l f‖ = 1) (horth : Thatᴴ * That = (Fintype.card G : ℂ) • 1)
    (hCu : (bobGate lam c)ᴴ * bobGate lam c = 1)
    {P : L → Matrix G G ℂ} (hP : ∀ l, IsComplexPerm (P l))
    (h14 : ∀ l, bobGate lam c * diagonal (fun f => star (That l f)) = P l * bobGate lam c) :
    ∑ f, c f • (ΓA f ⊗ₖ ΓB f) ∈ unitaryGroup (ιA × ιB) ℂ ∧
      HasExactLOSCC (∑ f, c f • (ΓA f ⊗ₖ ΓB f)) (Fintype.card G) :=
  hasExactLOSCC_of_eqn14 ΓA ΓB hΓA hΓB lam c hmul hnorm horth hcard hCu (fun _ _ => rfl) hP h14

end TheoremTwo

section TheoremThree

variable {G R : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype R] [DecidableEq R]

/-- A nonzero `n` and `z ^ n = 1` give `z = exp(2πi k/n)` with `k < n`. -/
theorem exists_exp_of_pow_eq_one {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : z ^ n = 1) :
    ∃ k < n, z = exp (2 * Real.pi * I * (k / n)) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_pow hn] at hz; exact zero_ne_one hz
  have : NeZero n := ⟨hn⟩
  have hmem : Units.mk0 z hz0 ∈ rootsOfUnity n ℂ := by
    rw [mem_rootsOfUnity']; simpa using hz
  obtain ⟨k, hk, hexp⟩ := (Complex.mem_rootsOfUnity n _).mp hmem
  exact ⟨k, hk, by rw [hexp]; rfl⟩

/-- **[YGC, Theorem 3]** Let `λ` be a standard factor system (`λ(e, f) = λ(f, e) = 1`) of
`N`-th roots of unity (normalized) and let Bob's gate `C` (`eqn13`) have the form
`√N C = M K̂ D` (`eqn15`) for a character table `K̂`, a complex permutation `M` and a diagonal
unitary `D`. Then `c(f) = (γ/√N) exp(2πi k(f)/N²)` (`eqn20`) with `|γ| = 1` and integers
`0 ≤ k(f) < N²`. -/
theorem theorem_three (lam : G → G → ℂ) (hstd : ∀ f, lam 1 f = 1 ∧ lam f 1 = 1)
    (hnormal : ∀ g h, lam g h ^ Fintype.card G = 1) (c : G → ℂ) {K : Matrix R G ℂ}
    (hK : IsCharTable K) {Mm : Matrix G R ℂ} (hM : IsComplexPerm Mm) {D : G → ℂ}
    (hD : ∀ f, ‖D f‖ = 1)
    (hC : ((√(Fintype.card G : ℝ) : ℝ) : ℂ) • bobGate lam c = Mm * K * diagonal D) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∃ k : G → ℕ, (∀ f, k f < Fintype.card G ^ 2) ∧
      ∀ f, c f = γ / ((√(Fintype.card G : ℝ) : ℝ) : ℂ) *
        exp (2 * Real.pi * I * (k f / (Fintype.card G ^ 2 : ℕ))) := by
  set N := Fintype.card G
  have hN0 : N ≠ 0 := Fintype.card_ne_zero
  set s : ℝ := √(N : ℝ)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hN0)
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  obtain ⟨τ, μ, hμ, hMeq⟩ := hM
  set a : G → ℂ := fun f => (s : ℂ) * c f
  -- the entries of `√N C`
  have hE : ∀ g f, lam g (g⁻¹ * f) * a (g⁻¹ * f) = μ g * K (τ g) f * D f := fun g f => by
    have h := congrFun (congrFun hC g) f
    rw [Matrix.smul_apply, smul_eq_mul, mul_diagonal, hMeq, complexPermMatrix_mul_apply] at h
    rw [← h]; simp only [bobGate, of_apply, a]; ring
  have hunit : ∀ g f, ‖μ g * K (τ g) f * D f‖ = 1 := fun g f => by
    rw [norm_mul, norm_mul, hμ, hK.norm_eq_one, hD]; norm_num
  have ha1 : ∀ f, a f = μ 1 * K (τ 1) f * D f := fun f => by
    have := hE 1 f; rwa [inv_one, one_mul, (hstd f).1, one_mul] at this
  have ha_norm : ∀ f, ‖a f‖ = 1 := fun f => by rw [ha1]; exact hunit 1 f
  have ha0 : ∀ f, a f ≠ 0 := fun f => ne_zero_of_norm_eq_one (ha_norm f)
  have hroot_mul : ∀ x y : ℂ, x ^ N = 1 → y ^ N = 1 → (x * y) ^ N = 1 := fun x y hx hy => by
    rw [mul_pow, hx, hy, one_mul]
  have hroot_star : ∀ x : ℂ, x ^ N = 1 → (star x) ^ N = 1 := fun x hx => by
    rw [← star_pow, hx, star_one]
  have hroot_inv : ∀ x : ℂ, x ^ N = 1 → x⁻¹ ^ N = 1 := fun x hx => by
    rw [inv_pow, hx, inv_one]
  have hroot_ne : ∀ x : ℂ, x ^ N = 1 → x ≠ 0 := fun x hx h => by
    rw [h, zero_pow hN0] at hx; exact zero_ne_one hx
  have hKroot : ∀ r f, K r f ^ N = 1 := hK.pow_card_eq_one
  -- the cross ratios of `√N C` are `N`-th roots of unity
  have hcross : ∀ g f, ∃ ω : ℂ, ω ^ N = 1 ∧
      (lam g (g⁻¹ * f) * a (g⁻¹ * f)) * a 1 = ω * (lam g g⁻¹ * a g⁻¹) * a f := by
    intro g f
    have e1 := hE g 1
    rw [mul_one] at e1
    refine ⟨K (τ g) f * K (τ 1) 1 * star (K (τ g) 1) * star (K (τ 1) f),
      hroot_mul _ _ (hroot_mul _ _ (hroot_mul _ _ (hKroot _ _) (hKroot _ _))
        (hroot_star _ (hKroot _ _))) (hroot_star _ (hKroot _ _)), ?_⟩
    rw [hE, e1, ha1 1, ha1 f]
    have k1 := star_mul_self_of_norm_eq_one (hK.norm_eq_one (τ g) 1)
    have k2 := star_mul_self_of_norm_eq_one (hK.norm_eq_one (τ 1) f)
    linear_combination (-(μ g * D f * μ 1 * D 1 * K (τ g) f * K (τ 1) 1 * star (K (τ 1) f) *
      K (τ 1) f)) * k1 - (μ g * D f * μ 1 * D 1 * K (τ g) f * K (τ 1) 1) * k2
  -- `a` is multiplicative up to `N`-th roots of unity
  have hmulrel : ∀ g h, ∃ ω : ℂ, ω ^ N = 1 ∧ a (g * h) * a 1 = ω * a g * a h := by
    intro g h
    obtain ⟨ω₁, hω₁, e1⟩ := hcross g (g * h)
    obtain ⟨ω₂, hω₂, e2⟩ := hcross g g
    rw [inv_mul_cancel_left] at e1
    rw [inv_mul_cancel, (hstd g).2, one_mul] at e2
    refine ⟨ω₂ * ω₁⁻¹ * lam g h, hroot_mul _ _ (hroot_mul _ _ hω₂ (hroot_inv _ hω₁))
      (hnormal g h), ?_⟩
    have hω₁0 := hroot_ne _ hω₁
    have key : ω₁ * (a (g * h) * a 1) * a 1 = ω₂ * lam g h * a g * a h * a 1 := by
      linear_combination (ω₁ * a (g * h)) * e2 - (ω₂ * a g) * e1
    have key2 := mul_right_cancel₀ (ha0 1) key
    field_simp
    linear_combination key2
  -- powers
  have hpow : ∀ g (n : ℕ), ∃ ω : ℂ, ω ^ N = 1 ∧ a (g ^ (n + 1)) * a 1 ^ n = ω * a g ^ (n + 1) := by
    intro g n
    induction n with
    | zero => exact ⟨1, one_pow _, by simp⟩
    | succ n ih =>
      obtain ⟨ω, hω, e⟩ := ih
      obtain ⟨ω', hω', e'⟩ := hmulrel (g ^ (n + 1)) g
      refine ⟨ω' * ω, hroot_mul _ _ hω' hω, ?_⟩
      rw [pow_succ g (n + 1)]
      calc a (g ^ (n + 1) * g) * a 1 ^ (n + 1) = (a (g ^ (n + 1) * g) * a 1) * a 1 ^ n := by
            ring
        _ = ω' * a g * (a (g ^ (n + 1)) * a 1 ^ n) := by rw [e']; ring
        _ = ω' * ω * a g ^ (n + 1 + 1) := by rw [e]; ring
  have hroot : ∀ f, (a f / a 1) ^ (N ^ 2) = 1 := by
    intro f
    obtain ⟨ω, hω, e⟩ := hpow f (N - 1)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hN0), pow_card_eq_one] at e
    have e2 : a 1 ^ N = ω * a f ^ N := by
      rw [← e]
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hN0), pow_succ']
    have hω0 := hroot_ne _ hω
    have hb : (a f / a 1) ^ N = ω⁻¹ := by
      rw [div_pow, e2]
      field_simp [pow_ne_zero N (ha0 f)]
    rw [sq, pow_mul, hb, hroot_inv _ hω]
  choose k hk hkexp using fun f => exists_exp_of_pow_eq_one (pow_ne_zero 2 hN0) (hroot f)
  have hc1 : c 1 ≠ 0 := fun h => ha0 1 (by simp [a, h])
  refine ⟨a 1, ha_norm 1, k, hk, fun f => ?_⟩
  rw [← hkexp f]
  simp only [a]
  field_simp

/-- **[YGC, Theorem 3] with the protocol.** Under the hypotheses of `theorem_three` and
`Γ(g) Γ(h) = λ(g, h) Γ(gh)`, `𝒰 = ∑_f c(f) Γ(f)` is unitary, has an exact LOSCC protocol of
Schmidt rank `N` (Alice reads out `K̂/√N`), and its coefficients have the form `eqn20`. -/
theorem theorem_three_protocol {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (ΓA : G → Matrix ιA ιA ℂ) (ΓB : G → Matrix ιB ιB ℂ)
    (hΓA : ∀ f, ΓA f ∈ unitaryGroup ιA ℂ) (hΓB : ∀ f, ΓB f ∈ unitaryGroup ιB ℂ)
    (lam : G → G → ℂ)
    (hmul : ∀ g f, (ΓA g ⊗ₖ ΓB g) * (ΓA f ⊗ₖ ΓB f) = lam g f • (ΓA (g * f) ⊗ₖ ΓB (g * f)))
    (hstd : ∀ f, lam 1 f = 1 ∧ lam f 1 = 1) (hnormal : ∀ g h, lam g h ^ Fintype.card G = 1)
    (c : G → ℂ) {K : Matrix R G ℂ} (hK : IsCharTable K) {Mm : Matrix G R ℂ}
    (hM : IsComplexPerm Mm) {D : G → ℂ} (hD : ∀ f, ‖D f‖ = 1)
    (hC : ((√(Fintype.card G : ℝ) : ℝ) : ℂ) • bobGate lam c = Mm * K * diagonal D) :
    ∑ f, c f • (ΓA f ⊗ₖ ΓB f) ∈ unitaryGroup (ιA × ιB) ℂ ∧
      HasExactLOSCC (∑ f, c f • (ΓA f ⊗ₖ ΓB f)) (Fintype.card G) ∧
      ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∃ k : G → ℕ, (∀ f, k f < Fintype.card G ^ 2) ∧
        ∀ f, c f = γ / ((√(Fintype.card G : ℝ) : ℝ) : ℂ) *
          exp (2 * Real.pi * I * (k f / (Fintype.card G ^ 2 : ℕ))) := by
  have hL : IsComplexPerm (1 : Matrix R R ℂ) := by
    simpa using isComplexPerm_diagonal (m := R) (d := fun _ => (1 : ℂ)) fun _ => by simp
  obtain ⟨hU, hP⟩ := theorem_one ΓA ΓB hΓA hΓB lam c hmul hK hL hM hD hC
  exact ⟨hU, hP, theorem_three lam hstd hnormal c hK hM hD hC⟩

end TheoremThree

section SectionTwo

variable {G ι ιA ιB : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable [Fintype ι] [DecidableEq ι] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- **[YGC, Sec. II] (controlled-Abelian-group unitaries, `eqn1`, Sec. II.C).** For a finite
Abelian group `G`, orthogonal projectors `(P_k)` on Alice's space resolving the identity, labels
`k ↦ g_k ∈ G` (the elements of `G`, or a subset `S` of them) and a unitary representation `V` of
`G` on Bob's space, `𝒰 = ∑_k P_k ⊗ V(g_k)` has a fast (one simultaneous exchange) exact LOSCC
protocol with a maximally entangled resource of Schmidt rank `|G|`. This is the existing
`NLQC.Core.FiniteGroupProtocol` construction, with the character table of `G` supplied by
`NLQC.Core.addCharTable`. -/
theorem section_two (P : ProjectiveResolution ι ιA) (g : ι → G) (V : UnitaryRep G ιB) :
    HasExactLOSCC (∑ k, P.proj k ⊗ₖ V.ρ (g k)) (Fintype.card G) :=
  hasExactLOSCC_controlledAbelian P g V

end SectionTwo

end NLQC.Papers.YuGriffithsCohen
