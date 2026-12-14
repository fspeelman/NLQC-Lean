module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Group.Fin.Tuple
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Semiring
public import NLQC.Math.DeficiencyMatching

@[expose] public section

/-!
# Mixing operators on a finite group and approximate representations of right quasigroups
-/

namespace NLQC.Math

open Finset

section Weighted

variable {Ω Q : Type*} [Fintype Ω] [Fintype Q] [DecidableEq Q]

/-- **The ball-function estimate** ([Yu, App. D, `eqn72`–`eqn75`]). Let `X j`, `Y l` be
finite sets of a weighted finite space with `w(X j) = v`, `w(Y l) ≤ v`, and let
`F = ∑ⱼ 1_{X j} − ∑ₗ 1_{Y l}`. If `(∑ w) · ∑ w F² ≤ c²` with `c ≥ 0`, then every set `s` of
indices has `(|s| − |N(s)|) v ≤ c`, where `N(s)` is the set of `l` such that `Y l` meets
`X j` for some `j ∈ s`. -/
theorem sub_card_mul_le_of_sum_sq_le [DecidableEq Ω] (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (X Y : Q → Finset Ω) {v c : ℝ} (hX : ∀ j, ∑ x ∈ X j, w x = v)
    (hY : ∀ l, ∑ x ∈ Y l, w x ≤ v) (hc : 0 ≤ c)
    (hF : (∑ x, w x) * ∑ x, w x * ((#(univ.filter fun j => x ∈ X j) : ℝ) -
      #(univ.filter fun l => x ∈ Y l)) ^ 2 ≤ c ^ 2) (s : Finset Q) :
    ((#s : ℝ) - #(s.biUnion fun j => univ.filter fun l => (X j ∩ Y l).Nonempty)) * v ≤ c := by
  set F : Ω → ℝ := fun x =>
    (#(univ.filter fun j => x ∈ X j) : ℝ) - #(univ.filter fun l => x ∈ Y l)
  set Ns := s.biUnion fun j => univ.filter fun l => (X j ∩ Y l).Nonempty
  set R := s.biUnion X
  -- the positive part on `R`
  have hpos : (#s : ℝ) * v ≤ ∑ x ∈ R, w x * #(univ.filter fun j => x ∈ X j) := by
    have h1 : ∀ x ∈ R, w x * #(s.filter fun j => x ∈ X j) ≤
        w x * #(univ.filter fun j => x ∈ X j) := fun x _ => by
      have hc : #(s.filter fun j => x ∈ X j) ≤ #(univ.filter fun j => x ∈ X j) :=
        card_le_card (filter_subset_filter _ (subset_univ s))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (hw x)
    refine le_trans (le_of_eq ?_) (sum_le_sum h1)
    have e : ∀ x ∈ R, w x * (#(s.filter fun j => x ∈ X j) : ℝ) =
        ∑ j ∈ s, if x ∈ X j then w x else 0 := by
      intro x _
      rw [card_filter, Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [sum_congr rfl e, sum_comm]
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (subset_biUnion_of_mem X hj), hX j]
  -- the negative part on `R`
  have hneg : ∑ x ∈ R, w x * #(univ.filter fun l => x ∈ Y l) ≤ (#Ns : ℝ) * v := by
    have e : ∑ x ∈ R, w x * (#(univ.filter fun l => x ∈ Y l) : ℝ) =
        ∑ l, ∑ x ∈ R, if x ∈ Y l then w x else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [card_filter, Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      split_ifs <;> simp
    rw [e, ← sum_add_sum_compl Ns]
    have hzero : ∑ l ∈ Nsᶜ, ∑ x ∈ R, (if x ∈ Y l then w x else 0) = 0 := by
      refine sum_eq_zero fun l hl => sum_eq_zero fun x hx => ?_
      rw [ite_eq_right_iff]
      intro hxY
      exfalso
      obtain ⟨j, hj, hxX⟩ := mem_biUnion.mp hx
      apply mem_compl.mp hl
      exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ l, ⟨x, mem_inter.mpr ⟨hxX, hxY⟩⟩⟩⟩
    rw [hzero, add_zero, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun l _ => ?_
    refine le_trans ?_ (hY l)
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2)
      (fun x _ _ => hw x)
  have hI : ((#s : ℝ) - #Ns) * v ≤ ∑ x ∈ R, w x * F x := by
    have : ∑ x ∈ R, w x * F x = ∑ x ∈ R, w x * #(univ.filter fun j => x ∈ X j) -
        ∑ x ∈ R, w x * #(univ.filter fun l => x ∈ Y l) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by simp only [F]; ring
    rw [this, sub_mul]
    linarith
  -- Cauchy–Schwarz on `R`
  have hCS : (∑ x ∈ R, w x * F x) ^ 2 ≤ (∑ x ∈ R, w x) * ∑ x ∈ R, w x * F x ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul R (fun x _ => hw x)
      (fun x _ => mul_nonneg (hw x) (sq_nonneg _)) (fun x _ => by ring_nf; rfl)
  have hR1 : ∑ x ∈ R, w x ≤ ∑ x, w x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun x _ _ => hw x)
  have hR2 : ∑ x ∈ R, w x * F x ^ 2 ≤ ∑ x, w x * F x ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ R)
      (fun x _ _ => mul_nonneg (hw x) (sq_nonneg _))
  have hsq : (∑ x ∈ R, w x * F x) ^ 2 ≤ c ^ 2 :=
    hCS.trans ((mul_le_mul hR1 hR2 (sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _))
      (sum_nonneg fun x _ => hw x)).trans hF)
  exact hI.trans (abs_le_of_sq_le_sq' hsq hc).2

end Weighted

section Group

variable {G Q : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype Q] [DecidableEq Q]

/-- The mixing operator `T' f (x) = N⁻¹ ∑ₖ f (Vₖ⁻¹ x)` of the family `V` ([Yu, `eqn53`]). -/
noncomputable def mixingOp (V : Q → G) (f : G → ℝ) (x : G) : ℝ :=
  (Fintype.card Q : ℝ)⁻¹ * ∑ k, f ((V k)⁻¹ * x)

/-- The projection onto constants, `P f = |G|⁻¹ ∑ f` ([Yu, `eqn55`]). -/
noncomputable def meanOp (f : G → ℝ) (_x : G) : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ y, f y

/-- `‖(T' − P) f‖ ≤ Λ ‖f‖` for all real functions on `G` (counting `L²` norm), i.e. the
`Λ`-metric of [HRC, Eq. (8)] (with `T'` in place of the symmetrized `T`) is at most `Λ`. -/
def IsMixingBound (V : Q → G) (Λ : ℝ) : Prop :=
  ∀ f : G → ℝ, ∑ x, (mixingOp V f x - meanOp f x) ^ 2 ≤ Λ ^ 2 * ∑ x, f x ^ 2

/-- Left translation `(g · f)(x) = f (g⁻¹ x)` ([Yu, `eqn51`]). -/
def leftTranslate (g : G) (f : G → ℝ) (x : G) : ℝ := f (g⁻¹ * x)

omit [DecidableEq G] in
theorem sum_leftTranslate {M : Type*} [AddCommMonoid M] (g : G) (f : G → M) :
    ∑ x, f (g⁻¹ * x) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.mulLeft g⁻¹) f

omit [Fintype G] [DecidableEq G] [DecidableEq Q] in
theorem mixingOp_leftTranslate (V : Q → G) (g : G) (f : G → ℝ) :
    mixingOp V (leftTranslate g f) = mixingOp (fun k => V k * g) f := by
  funext x
  simp only [mixingOp, leftTranslate, mul_inv_rev, mul_assoc]

omit [DecidableEq G] in
theorem meanOp_leftTranslate (g : G) (f : G → ℝ) : meanOp (leftTranslate g f) = meanOp f := by
  funext x
  simp only [meanOp, leftTranslate, sum_leftTranslate]

omit [DecidableEq G] [DecidableEq Q] in
/-- `‖(T'(V) − T'(V · g)) f‖² ≤ 4 Λ² ‖f‖²` ([Yu, `eqn69`–`eqn70`]). -/
theorem sum_sq_mixingOp_sub_le {V : Q → G} {Λ : ℝ} (h : IsMixingBound V Λ) (g : G)
    (f : G → ℝ) :
    ∑ x, (mixingOp V f x - mixingOp (fun k => V k * g) f x) ^ 2 ≤
      4 * Λ ^ 2 * ∑ x, f x ^ 2 := by
  have h1 := h f
  have h2 := h (leftTranslate g f)
  rw [mixingOp_leftTranslate, meanOp_leftTranslate] at h2
  have hf : ∑ x, leftTranslate g f x ^ 2 = ∑ x, f x ^ 2 :=
    sum_leftTranslate g fun x => f x ^ 2
  rw [hf] at h2
  have hpt : ∀ x, (mixingOp V f x - mixingOp (fun k => V k * g) f x) ^ 2 ≤
      2 * (mixingOp V f x - meanOp f x) ^ 2 +
        2 * (mixingOp (fun k => V k * g) f x - meanOp f x) ^ 2 := fun x => by
    nlinarith [sq_nonneg (mixingOp V f x + mixingOp (fun k => V k * g) f x - 2 * meanOp f x)]
  calc _ ≤ ∑ x, (2 * (mixingOp V f x - meanOp f x) ^ 2 +
        2 * (mixingOp (fun k => V k * g) f x - meanOp f x) ^ 2) := sum_le_sum fun x _ => hpt x
    _ = 2 * ∑ x, (mixingOp V f x - meanOp f x) ^ 2 +
        2 * ∑ x, (mixingOp (fun k => V k * g) f x - meanOp f x) ^ 2 := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 4 * Λ ^ 2 * ∑ x, f x ^ 2 := by linarith

/-! ### Words: `Λ(W_n) ≤ Λⁿ` -/

/-- The product `V_{w 0} V_{w 1} ⋯ V_{w (n-1)}` of a word `w` of length `n`. -/
def wordProd (V : Q → G) {n : ℕ} (w : Fin n → Q) : G := (List.ofFn fun i => V (w i)).prod

omit [Fintype G] [DecidableEq G] [Fintype Q] [DecidableEq Q] in
theorem wordProd_cons (V : Q → G) {n : ℕ} (a : Q) (w : Fin n → Q) :
    wordProd V (Fin.cons a w : Fin (n + 1) → Q) = V a * wordProd V w := by
  simp [wordProd, List.ofFn_succ]

omit [Fintype G] [DecidableEq G] [DecidableEq Q] in
/-- `T'` of the family of words of length `n` is the `n`-th power of `T'` ([Yu, `eqn54`]). -/
theorem mixingOp_wordProd (V : Q → G) (n : ℕ) (f : G → ℝ) :
    mixingOp (wordProd V (n := n)) f = (mixingOp V)^[n] f := by
  induction n generalizing f with
  | zero =>
    funext x
    simp [mixingOp, wordProd]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext x
    have hsum : ∑ w : Fin (n + 1) → Q, f ((wordProd V w)⁻¹ * x) =
        ∑ a, ∑ w : Fin n → Q, f ((wordProd V w)⁻¹ * ((V a)⁻¹ * x)) := by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Q).sum_comp
        (fun w => f ((wordProd V w)⁻¹ * x)), Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => sum_congr rfl fun w _ => ?_
      show f ((wordProd V (Fin.cons a w : Fin (n + 1) → Q))⁻¹ * x) = _
      rw [wordProd_cons, mul_inv_rev, mul_assoc]
    simp only [mixingOp]
    rw [hsum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun w _ => ?_
    push_cast
    ring

omit [DecidableEq G] [DecidableEq Q] in
theorem meanOp_mixingOp [Nonempty Q] (V : Q → G) (f : G → ℝ) :
    meanOp (mixingOp V f) = meanOp f := by
  funext x
  simp only [meanOp, mixingOp]
  rw [← mul_sum, sum_comm]
  simp only [sum_leftTranslate]
  rw [sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [DecidableEq G] [DecidableEq Q] in
theorem mixingOp_meanOp (V : Q → G) (f : G → ℝ) [Nonempty Q] :
    mixingOp V (meanOp f) = meanOp f := by
  funext x
  simp only [mixingOp, meanOp, sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [DecidableEq G] in
theorem meanOp_meanOp (f : G → ℝ) : meanOp (meanOp f : G → ℝ) = meanOp f := by
  funext x
  simp only [meanOp, sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [Fintype G] [DecidableEq G] [DecidableEq Q] in
theorem mixingOp_sub (V : Q → G) (f g : G → ℝ) :
    mixingOp V (f - g) = mixingOp V f - mixingOp V g := by
  funext x
  simp only [mixingOp, Pi.sub_apply, sum_sub_distrib, mul_sub]

omit [Group G] [DecidableEq G] in
theorem meanOp_sub (f g : G → ℝ) : meanOp (f - g) = meanOp f - meanOp g := by
  funext x
  simp only [meanOp, Pi.sub_apply, sum_sub_distrib, mul_sub]

omit [DecidableEq G] [DecidableEq Q] in
/-- `(T' − P)ⁿ = T'ⁿ − P` ([Yu, `eqn56`]), applied to a function. -/
theorem iterate_sub_meanOp [Nonempty Q] (V : Q → G) (n : ℕ) (f : G → ℝ) :
    (fun g => mixingOp V g - meanOp g)^[n + 1] f = (mixingOp V)^[n + 1] f - meanOp f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hP : meanOp ((mixingOp V)^[n + 1] f) = meanOp f := by
      clear ih
      induction n with
      | zero => exact meanOp_mixingOp V f
      | succ n ihn => rw [Function.iterate_succ_apply', meanOp_mixingOp, ihn]
    rw [Function.iterate_succ_apply', ih]
    conv_rhs => rw [Function.iterate_succ_apply' (mixingOp V)]
    rw [mixingOp_sub, meanOp_sub, mixingOp_meanOp, hP, meanOp_meanOp]
    abel

omit [DecidableEq G] [DecidableEq Q] in
/-- **Words mix geometrically** ([Yu, `eqn58`], HRC Eq. (9), as an inequality): if `V` mixes
with `Λ`, the words of length `n ≥ 1` mix with `Λⁿ`. -/
theorem IsMixingBound.wordProd [Nonempty Q] {V : Q → G} {Λ : ℝ} (h : IsMixingBound V Λ)
    (n : ℕ) : IsMixingBound (NLQC.Math.wordProd V (n := n + 1)) (Λ ^ (n + 1)) := by
  intro f
  have key : ∀ m : ℕ, ∑ x, ((fun g => mixingOp V g - meanOp g)^[m] f x) ^ 2 ≤
      (Λ ^ m) ^ 2 * ∑ x, f x ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine (h _).trans ?_
      calc Λ ^ 2 * ∑ x, ((fun g => mixingOp V g - meanOp g)^[m] f x) ^ 2
          ≤ Λ ^ 2 * ((Λ ^ m) ^ 2 * ∑ x, f x ^ 2) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ = (Λ ^ (m + 1)) ^ 2 * ∑ x, f x ^ 2 := by ring
  have e : ∀ x, mixingOp (NLQC.Math.wordProd V (n := n + 1)) f x - meanOp f x =
      (fun g => mixingOp V g - meanOp g)^[n + 1] f x := by
    intro x
    rw [iterate_sub_meanOp, mixingOp_wordProd]
    rfl
  simp only [e]
  exact key (n + 1)

/-! ### [Yu, Lemma 2] for a finite group -/

variable (d : G → G → ℝ)

/-- The ball `{g : d g 1 < r}` around the identity. -/
noncomputable def ballOne (r : ℝ) : Finset G := univ.filter fun g => d g 1 < r

/-- **[Yu, App. D, Lemma 2] for a finite group.** Let `d` be a left-invariant metric on the
finite group `G` (only symmetry, the triangle inequality and left invariance are used) and
let `V : Q → G` mix with `Λ`. If `η > 0` and `4 Λ² |G| ≤ δ² |B(η/2)|` for the ball `B(η/2)` around
the identity, then some right quasigroup on `Q` has, for every `k`, at least `N(1 − δ)`
indices `j` with `d (V_{l(j,k)} V_k) (V_j) < η`. -/
theorem exists_rightQuasigroup_of_mixing [Nonempty Q] (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (hleft : ∀ g x y, d (g * x) (g * y) = d x y)
    (hd0 : ∀ x, d x x = 0) {V : Q → G} {Λ η δ : ℝ} (hmix : IsMixingBound V Λ) (hη : 0 < η)
    (hδ : 0 ≤ δ)
    (hcond : 4 * Λ ^ 2 * Fintype.card G ≤ δ ^ 2 * #(ballOne d (η / 2))) :
    ∃ q : RightQuasigroup Q, ∀ k, (Fintype.card Q : ℝ) * (1 - δ) ≤
      #(univ.filter fun j => d (V (q.ldiv j k) * V k) (V j) < η) := by
  classical
  set N : ℝ := (Fintype.card Q : ℝ)
  set B := ballOne d (η / 2)
  set b : ℝ := (#B : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hbpos : 0 < b := by
    have h1 : (1 : G) ∈ B := mem_filter.mpr ⟨mem_univ _, by rw [hd0]; linarith⟩
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨1, h1⟩)
  -- the Hall condition with real deficiency `N δ`
  have hHall : ∀ k (s : Finset Q), ((#s : ℝ) -
      #(s.biUnion fun j => univ.filter fun l => d (V l * V k) (V j) < η)) ≤ N * δ := by
    intro k s
    set X : Q → Finset G := fun j => univ.filter fun x => (V j)⁻¹ * x ∈ B
    set Y : Q → Finset G := fun l => univ.filter fun x => (V l * V k)⁻¹ * x ∈ B
    have hcard : ∀ g : G, #(univ.filter fun x => g⁻¹ * x ∈ B) = #B := by
      intro g
      rw [← card_map (Equiv.toEmbedding (Equiv.mulLeft g⁻¹))]
      congr 1
      ext y
      simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding,
        Equiv.coe_mulLeft]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun hy => ⟨g * y, by rwa [inv_mul_cancel_left], by
        rw [inv_mul_cancel_left]⟩⟩
    have hX : ∀ j, ∑ x ∈ X j, (1 : ℝ) = b := fun j => by
      rw [sum_const, nsmul_eq_mul, mul_one, hcard]
    have hY : ∀ l, ∑ x ∈ Y l, (1 : ℝ) ≤ b := fun l => by
      rw [sum_const, nsmul_eq_mul, mul_one, hcard]
    -- `F = N (T'χ − T'(V · V_k)χ)` for the indicator `χ` of the ball
    set χ : G → ℝ := fun x => if x ∈ B then 1 else 0
    have hFT : ∀ x, ((#(univ.filter fun j => x ∈ X j) : ℝ) -
        #(univ.filter fun l => x ∈ Y l)) =
        N * (mixingOp V χ x - mixingOp (fun l => V l * V k) χ x) := by
      intro x
      simp only [mixingOp, χ, X, Y, mem_filter, mem_univ, true_and, card_filter]
      push_cast
      simp only [N]
      field_simp
    have hχ : ∑ x, χ x ^ 2 = b := by
      have e : ∀ x, χ x ^ 2 = if x ∈ B then 1 else 0 := fun x => by
        simp only [χ]
        split_ifs <;> norm_num
      simp only [e, sum_boole, filter_mem_eq_inter, univ_inter, b]
    have hF : (∑ x : G, (1 : ℝ)) * ∑ x, 1 * ((#(univ.filter fun j => x ∈ X j) : ℝ) -
        #(univ.filter fun l => x ∈ Y l)) ^ 2 ≤ (N * δ * b) ^ 2 := by
      simp only [one_mul, hFT, mul_pow]
      rw [← mul_sum]
      have h4 := sum_sq_mixingOp_sub_le hmix (V k) χ
      rw [hχ] at h4
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
      have hb : 0 ≤ b := Nat.cast_nonneg _
      calc (Fintype.card G : ℝ) * (N ^ 2 * ∑ x, (mixingOp V χ x -
            mixingOp (fun l => V l * V k) χ x) ^ 2)
          ≤ (Fintype.card G : ℝ) * (N ^ 2 * (4 * Λ ^ 2 * b)) := by gcongr
        _ = N ^ 2 * b * (4 * Λ ^ 2 * Fintype.card G) := by ring
        _ ≤ N ^ 2 * b * (δ ^ 2 * b) := by gcongr
        _ = N ^ 2 * δ ^ 2 * b ^ 2 := by ring
    have hmain := sub_card_mul_le_of_sum_sq_le (fun _ => (1 : ℝ)) (fun _ => zero_le_one) X Y hX
      hY (by positivity) hF s
    -- overlapping balls give edges
    have hsub : (s.biUnion fun j => univ.filter fun l => (X j ∩ Y l).Nonempty) ⊆
        s.biUnion fun j => univ.filter fun l => d (V l * V k) (V j) < η := by
      intro l hl
      obtain ⟨j, hj, hl'⟩ := mem_biUnion.mp hl
      refine mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ l, ?_⟩⟩
      obtain ⟨x, hx⟩ := (mem_filter.mp hl').2
      have hxX := (mem_filter.mp (mem_inter.mp hx).1).2
      have hxY := (mem_filter.mp (mem_inter.mp hx).2).2
      have h1 : d x (V j) < η / 2 := by
        have := hxX
        simp only [B, ballOne, mem_filter, mem_univ, true_and] at this
        rwa [← hleft (V j), mul_inv_cancel_left, mul_one] at this
      have h2 : d x (V l * V k) < η / 2 := by
        have := hxY
        simp only [B, ballOne, mem_filter, mem_univ, true_and] at this
        rwa [← hleft (V l * V k), mul_inv_cancel_left, mul_one] at this
      have := htri (V l * V k) x (V j)
      rw [hsymm (V l * V k) x] at this
      linarith
    have hle : (#(s.biUnion fun j => univ.filter fun l => (X j ∩ Y l).Nonempty) : ℝ) ≤
        #(s.biUnion fun j => univ.filter fun l => d (V l * V k) (V j) < η) := by
      exact_mod_cast card_le_card hsub
    have := hmain.trans' (mul_le_mul_of_nonneg_right (sub_le_sub_left hle _) hbpos.le)
    nlinarith
  -- integer deficiency `⌊N δ⌋`
  obtain ⟨q, hq⟩ := exists_rightQuasigroup_of_deficiency
    (fun k j l => d (V l * V k) (V j) < η) ⌊N * δ⌋₊ (fun k s => by
      have h := hHall k s
      have : (#s : ℝ) ≤ #(s.biUnion fun j => univ.filter fun l => d (V l * V k) (V j) < η) +
          N * δ := by linarith
      have hfl : (#s : ℝ) - #(s.biUnion fun j => univ.filter fun l => d (V l * V k) (V j) < η)
          < ⌊N * δ⌋₊ + 1 := by
        have := Nat.lt_floor_add_one (N * δ)
        linarith
      have : (#s : ℤ) - #(s.biUnion fun j => univ.filter fun l => d (V l * V k) (V j) < η)
          < ⌊N * δ⌋₊ + 1 := by exact_mod_cast hfl
      omega)
  refine ⟨q, fun k => ?_⟩
  have h := hq k
  have hfl : (⌊N * δ⌋₊ : ℝ) ≤ N * δ := Nat.floor_le (mul_nonneg hN.le hδ)
  have : (Fintype.card Q : ℝ) ≤ #(univ.filter fun j => d (V (q.ldiv j k) * V k) (V j) < η) +
      ⌊N * δ⌋₊ := by exact_mod_cast h
  simp only [N] at hfl
  nlinarith

end Group

end NLQC.Math
