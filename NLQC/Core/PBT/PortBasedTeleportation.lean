module

public import NLQC.Math.PrettyGoodMeasurement
public import NLQC.Core.Channels.ChoiDiamond
public import NLQC.Core.Protocols.GentleMeasurement
public import NLQC.Core.Channels.ChannelAlgebra

@[expose] public section

/-!
# Port-based teleportation

Deterministic port-based teleportation (Ishizaka–Hiroshima, arXiv:0807.4568v2; Beigi–König,
arXiv:1101.1065v3, Section II and Appendix A). Alice and Bob share `N` maximally entangled pairs
of qudits (`d = |α|`) in ports `A'ᵢ : B'ᵢ`. Alice measures her input `A` and her halves `A'` with a
POVM `{Eᵢ}`, sends `i`, and Bob keeps port `B'ᵢ`.

* `channel E`: the teleportation channel `ρ ↦ ∑ᵢ Tr_{AA', B'∖B'ᵢ}[(Eᵢ ⊗ 𝟙)(ρ ⊗ Φ⁺^{⊗N})]`, given by
  its Stinespring matrix (`stine`, Kraus operators `d^{-N/2} ⟨y| √Eᵢ |x, join i x w⟩`), an
  isometry for every POVM (`isIsometry_stine`);
* `signal i = ηᵢ = Φ⁺_{AA'ᵢ} ⊗ 𝟙/d^{N-1}` (`signal_apply`);
* `scoreU_channel`: the entanglement fidelity is `F = d⁻² ∑ᵢ Tr(Eᵢ ηᵢ)` ([BK, Lemma A.1]);
* `scoreU_channel_le`: `F ≤ N/d²` for every POVM ([IH], dual feasible point);
* `scoreU_pgm_ge`: for the pretty good measurement, `F ≥ N/(N + d² - 1) ≥ 1 - (d² - 1)/N`
  ([BK, Theorem II.1], general `d`, no representation theory);
* `diamondError_pgm_le`: `½‖E - id‖⋄ ≤ d √((d² - 1)/(N + d² - 1)) ≤ d²/√N`, so the full
  diamond norm is at most `2d²/√N` ([BK, Corollary II.2] states `4d²/√N`).
-/

namespace NLQC.Core.PortBased

open Matrix NLQC NLQC.Math
open scoped ComplexOrder MatrixOrder

variable {α : Type} {N : ℕ}

/-- The contents of the ports other than `i`. -/
abbrev Rest (α : Type) (N : ℕ) (i : Fin N) : Type := {j : Fin N // j ≠ i} → α

/-- Port contents with `c` in port `i` and `w` elsewhere. -/
def join (i : Fin N) (c : α) (w : Rest α N i) : Fin N → α :=
  (Equiv.piSplitAt i fun _ => α).symm (c, w)

/-- The remaining ports of `b`. -/
def rest (i : Fin N) (b : Fin N → α) : Rest α N i := fun j => b j

theorem join_apply_self (i : Fin N) (c : α) (w : Rest α N i) : join i c w i = c := by
  simp [join, Equiv.piSplitAt_symm_apply]

theorem join_apply_of_ne (i : Fin N) (c : α) (w : Rest α N i) {j : Fin N} (hj : j ≠ i) :
    join i c w j = w ⟨j, hj⟩ := by
  simp [join, Equiv.piSplitAt_symm_apply, hj]

theorem rest_join (i : Fin N) (c : α) (w : Rest α N i) : rest i (join i c w) = w := by
  funext j
  simp [rest, join, Equiv.piSplitAt_symm_apply, j.2]

theorem join_rest (i : Fin N) (b : Fin N → α) : join i (b i) (rest i b) = b := by
  funext j
  by_cases h : j = i
  · subst h; exact join_apply_self _ _ _
  · simp [join, rest, Equiv.piSplitAt_symm_apply, h]

theorem join_eq_iff (i : Fin N) (c : α) (w : Rest α N i) (b : Fin N → α) :
    b = join i c w ↔ b i = c ∧ rest i b = w := by
  constructor
  · rintro rfl; exact ⟨join_apply_self _ _ _, rest_join _ _ _⟩
  · rintro ⟨h1, h2⟩; rw [← h1, ← h2, join_rest]

theorem join_injective (i : Fin N) (c : α) : Function.Injective (join (N := N) i c) := by
  intro w w' h
  rw [← rest_join i c w, h, rest_join]

section Card

variable [Fintype α]

/-- Sums over port contents split as sums over port `i` and the rest. -/
theorem sum_join {M : Type*} [AddCommMonoid M] (i : Fin N) (g : (Fin N → α) → M) :
    ∑ x : α, ∑ w : Rest α N i, g (join i x w) = ∑ b, g b := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.piSplitAt i fun _ => α).symm _ _ fun _ => rfl

theorem card_rest_mul (i : Fin N) :
    Fintype.card α * Fintype.card (Rest α N i) = Fintype.card α ^ N := by
  rw [← Fintype.card_prod, ← Fintype.card_congr (Equiv.piSplitAt i fun _ => α),
    Fintype.card_fun, Fintype.card_fin]

end Card

variable [Fintype α] [DecidableEq α]

/-- Alice's space: input `A` and her port halves `A'`. -/
abbrev Alice (α : Type) (N : ℕ) : Type := α × (Fin N → α)

/-- `|vᵢ,w⟩ = ∑ₓ |x⟩_A |join i x w⟩_{A'}`: `√d |Φ⁺⟩_{AA'ᵢ} ⊗ |w⟩`. -/
def portVec (i : Fin N) (w : Rest α N i) : Alice α N → ℂ :=
  fun p => if p.2 = join i p.1 w then 1 else 0

theorem portVec_inner (i : Fin N) (w w' : Rest α N i) :
    star (portVec i w) ⬝ᵥ portVec i w' = if w = w' then (Fintype.card α : ℂ) else 0 := by
  simp only [dotProduct, Pi.star_apply, portVec, Fintype.sum_prod_type]
  have : ∀ x : α, (∑ a : Fin N → α, star (if a = join i x w then (1 : ℂ) else 0) *
      (if a = join i x w' then 1 else 0)) = if w = w' then 1 else 0 := fun x => by
    rw [Finset.sum_eq_single (join i x w)]
    · simp [(join_injective i x).eq_iff]
    · intro b _ hb; simp [hb]
    · simp
  simp only [this]
  split_ifs <;> simp

/-- The signal `ηᵢ = d^{-N} ∑_w |vᵢ,w⟩⟨vᵢ,w| = Φ⁺_{AA'ᵢ} ⊗ 𝟙/d^{N-1}`. -/
noncomputable def signal (i : Fin N) : Matrix (Alice α N) (Alice α N) ℂ :=
  ((Fintype.card α : ℂ) ^ N)⁻¹ • ∑ w, vecMulVec (portVec i w) (star (portVec i w))

/-- The projection `Πᵢ = d⁻¹ ∑_w |vᵢ,w⟩⟨vᵢ,w|` onto `Φ⁺_{AA'ᵢ} ⊗ (A'∖A'ᵢ)`. -/
noncomputable def portProj (i : Fin N) : Matrix (Alice α N) (Alice α N) ℂ :=
  (Fintype.card α : ℂ)⁻¹ • ∑ w, vecMulVec (portVec i w) (star (portVec i w))

theorem signal_apply (i : Fin N) (p q : Alice α N) :
    signal i p q = if p.2 i = p.1 ∧ q.2 i = q.1 ∧ rest i p.2 = rest i q.2 then
      ((Fintype.card α : ℂ) ^ N)⁻¹ else 0 := by
  simp only [signal, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
    portVec, join_eq_iff, smul_eq_mul]
  rw [Finset.sum_eq_single (rest i p.2)]
  · by_cases h1 : p.2 i = p.1 <;> by_cases h2 : q.2 i = q.1 <;>
      by_cases h3 : rest i p.2 = rest i q.2 <;> simp [h1, h2, h3, eq_comm]
  · intro w _ hw; simp [Ne.symm hw]
  · simp

theorem portProj_isHermitian (i : Fin N) : (portProj (α := α) i).IsHermitian := by
  unfold portProj IsHermitian
  rw [conjTranspose_smul, conjTranspose_sum]
  simp [conjTranspose_vecMulVec]

theorem sum_vecMulVec_mul_self (i : Fin N) :
    (∑ w, vecMulVec (portVec (α := α) i w) (star (portVec i w))) *
      (∑ w, vecMulVec (portVec i w) (star (portVec i w))) =
      (Fintype.card α : ℂ) • ∑ w, vecMulVec (portVec (α := α) i w) (star (portVec i w)) := by
  simp only [Finset.sum_mul, Finset.mul_sum, vecMulVec_mul_vecMulVec, portVec_inner,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single w]
  · ext p q
    simp [vecMulVec_apply, mul_left_comm]
  · intro w' _ hw'
    simp [hw']
  · simp

theorem portProj_mul_self [Nonempty α] (i : Fin N) :
    portProj (α := α) i * portProj i = portProj i := by
  have hd : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold portProj
  rw [Matrix.smul_mul, Matrix.mul_smul, sum_vecMulVec_mul_self, smul_smul, smul_smul,
    mul_assoc, inv_mul_cancel₀ hd, mul_one]

theorem trace_portProj [Nonempty α] (i : Fin N) :
    trace (portProj (α := α) i) = Fintype.card (Rest α N i) := by
  have hd : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [portProj, trace_smul, trace_sum, trace_vecMulVec]
  have : ∀ w : Rest α N i, portVec i w ⬝ᵥ star (portVec i w) = (Fintype.card α : ℂ) := by
    intro w
    rw [dotProduct_comm, portVec_inner]
    simp
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  field_simp

theorem signal_eq_smul_portProj [Nonempty α] (i : Fin N) :
    signal (α := α) i = ((Fintype.card (Rest α N i) : ℂ))⁻¹ • portProj i := by
  have hd : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hr : (Fintype.card α : ℂ) * Fintype.card (Rest α N i) = (Fintype.card α : ℂ) ^ N := by
    exact_mod_cast card_rest_mul (α := α) i
  have hr0 : (Fintype.card (Rest α N i) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold signal portProj
  rw [smul_smul, ← hr, mul_inv, mul_comm]

theorem posSemidef_portProj (i : Fin N) : (portProj (α := α) i).PosSemidef := by
  unfold portProj
  refine (posSemidef_sum _ fun w _ => posSemidef_vecMulVec_self_star _).smul ?_
  have e : ((Fintype.card α : ℂ))⁻¹ = (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [e]
  exact Complex.zero_le_real.mpr (by positivity)

theorem posSemidef_signal (i : Fin N) : (signal (α := α) i).PosSemidef := by
  unfold signal
  refine (posSemidef_sum _ fun w _ => posSemidef_vecMulVec_self_star _).smul ?_
  have e : ((Fintype.card α : ℂ) ^ N)⁻¹ = ((((Fintype.card α : ℝ) ^ N)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e]
  exact Complex.zero_le_real.mpr (by positivity)

theorem trace_signal [Nonempty α] (i : Fin N) : trace (signal (α := α) i) = 1 := by
  have hr0 : (Fintype.card (Rest α N i) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [signal_eq_smul_portProj, trace_smul, trace_portProj, smul_eq_mul, inv_mul_cancel₀ hr0]

theorem trace_signal_mul_self [Nonempty α] (i : Fin N) :
    trace (signal (α := α) i * signal i) = ((Fintype.card (Rest α N i) : ℂ))⁻¹ := by
  have hr0 : (Fintype.card (Rest α N i) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [signal_eq_smul_portProj, Matrix.smul_mul, Matrix.mul_smul, portProj_mul_self, smul_smul,
    trace_smul, trace_portProj, smul_eq_mul]
  field_simp

/-- Two signals overlap only on `Φ⁺_{AA'ᵢ} ⊗ Φ⁺_{AA'ⱼ}`: `Tr ηᵢ ηⱼ = d^{N-1}/d^{2N}`. -/
theorem trace_signal_mul_of_ne {i j : Fin N} (hij : i ≠ j) :
    trace (signal (α := α) i * signal j) =
      (Fintype.card (Rest α N i) : ℂ) * (((Fintype.card α : ℂ) ^ N)⁻¹) ^ 2 := by
  set c : ℂ := ((Fintype.card α : ℂ) ^ N)⁻¹
  have hrow : ∀ p : Alice α N, ∑ q : Alice α N,
      (if p.2 i = p.1 ∧ q.2 i = q.1 ∧ rest i p.2 = rest i q.2 then c else 0) *
      (if q.2 j = q.1 ∧ p.2 j = p.1 ∧ rest j q.2 = rest j p.2 then c else 0) =
      if p.2 i = p.1 ∧ p.2 j = p.1 then c ^ 2 else 0 := by
    intro p
    rw [Finset.sum_eq_single p]
    · by_cases h1 : p.2 i = p.1 <;> by_cases h2 : p.2 j = p.1 <;> simp [h1, h2, sq]
    · intro q _ hqp
      by_cases hA : p.2 i = p.1 ∧ q.2 i = q.1 ∧ rest i p.2 = rest i q.2
      · by_cases hB : q.2 j = q.1 ∧ p.2 j = p.1 ∧ rest j q.2 = rest j p.2
        · exfalso
          apply hqp
          have h2 : q.2 = p.2 := by
            funext k
            by_cases hk : k = i
            · subst hk
              have := congrFun hB.2.2 ⟨k, hij⟩
              simpa [rest] using this
            · have := congrFun hA.2.2 ⟨k, hk⟩
              simpa [rest] using this.symm
          have h1 : q.1 = p.1 := by rw [← hA.2.1, ← hA.1, h2]
          exact Prod.ext h1 h2
        · simp [hB]
      · simp [hA]
    · simp
  simp only [trace, diag, Matrix.mul_apply, signal_apply]
  rw [Finset.sum_congr rfl fun p _ => hrow p, Fintype.sum_prod_type, Finset.sum_comm]
  have hcol : ∀ a : Fin N → α, (∑ x : α, if a i = x ∧ a j = x then c ^ 2 else 0) =
      if a j = a i then c ^ 2 else 0 := by
    intro a
    rw [Finset.sum_eq_single (a i)]
    · simp [eq_comm]
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  rw [Finset.sum_congr rfl fun a _ => hcol a, ← sum_join i]
  simp only [join_apply_self, join_apply_of_ne i _ _ hij.symm]
  rw [Finset.sum_comm]
  have : ∀ w : Rest α N i, (∑ x : α, if w ⟨j, hij.symm⟩ = x then c ^ 2 else 0) = c ^ 2 := by
    intro w; simp
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### The teleportation channel -/

/-- Kraus labels: the outcome `i` with the discarded ports `w`, and Alice's discarded basis
state. -/
abbrev KrausLabel (α : Type) (N : ℕ) : Type := (Σ i : Fin N, Rest α N i) × Alice α N

/-- The Stinespring matrix of port-based teleportation with POVM `E`: Kraus operators
`K_{i,w,y} |c⟩ = d^{-N/2} ∑ₓ ⟨y| √Eᵢ |c, join i x w⟩ |x⟩`. -/
noncomputable def stine (E : Fin N → Matrix (Alice α N) (Alice α N) ℂ) :
    Matrix (α × KrausLabel α N) α ℂ :=
  Matrix.of fun p c => (((√((Fintype.card α : ℝ) ^ N))⁻¹ : ℝ) : ℂ) *
    msqrt (E p.2.1.1) p.2.2 (c, join p.2.1.1 p.1 p.2.1.2)

/-- **Port-based teleportation** with POVM `E` on Alice's input and port halves: Bob keeps
port `i`. -/
noncomputable def channel (E : Fin N → Matrix (Alice α N) (Alice α N) ℂ) :
    Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ :=
  channelOf (stine E)

omit [DecidableEq α] in
theorem sum_krausLabel {M : Type*} [AddCommMonoid M] (g : KrausLabel α N → M) :
    ∑ k, g k = ∑ i : Fin N, ∑ w : Rest α N i, ∑ y : Alice α N, g (⟨i, w⟩, y) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]

omit [Fintype α] [DecidableEq α] in
theorem sum_star_msqrt_mul {n : Type*} [Fintype n] [DecidableEq n] {E : Matrix n n ℂ}
    (hE : E.PosSemidef) (p q : n) :
    ∑ y, star (msqrt E y p) * msqrt E y q = E p q := by
  have h := congrFun (congrFun (msqrt_mul_self hE) p) q
  rw [← h, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hh := congrFun (congrFun (msqrt_psd (σ := E)).isHermitian.eq p) y
  rw [conjTranspose_apply] at hh
  rw [hh]

/-- The Stinespring matrix is an isometry for every POVM. -/
theorem isIsometry_stine [Nonempty α] {E : Fin N → Matrix (Alice α N) (Alice α N) ℂ}
    (hE : ∀ i, (E i).PosSemidef) (hsum : ∑ i, E i = 1) : IsIsometry (stine E) := by
  set s : ℝ := (√((Fintype.card α : ℝ) ^ N))⁻¹
  have hs : (s : ℂ) * s = ((Fintype.card α : ℂ) ^ N)⁻¹ := by
    have hpos : (0 : ℝ) ≤ (Fintype.card α : ℝ) ^ N := by positivity
    rw [← Complex.ofReal_mul, show s * s = ((Fintype.card α : ℝ) ^ N)⁻¹ by
      rw [← mul_inv, Real.mul_self_sqrt hpos]]
    push_cast; rfl
  have hd : ((Fintype.card α : ℂ) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  unfold IsIsometry
  ext c' c
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, stine, of_apply]
  rw [Finset.sum_comm, sum_krausLabel]
  calc ∑ i : Fin N, ∑ w : Rest α N i, ∑ y : Alice α N, ∑ x : α,
        star ((s : ℂ) * msqrt (E i) y (c', join i x w)) * ((s : ℂ) * msqrt (E i) y (c, join i x w))
      = ∑ i : Fin N, ∑ x : α, ∑ w : Rest α N i,
          (s : ℂ) * s * E i (c', join i x w) (c, join i x w) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h : ∀ w : Rest α N i, (∑ y : Alice α N, ∑ x : α,
            star ((s : ℂ) * msqrt (E i) y (c', join i x w)) *
              ((s : ℂ) * msqrt (E i) y (c, join i x w))) =
            ∑ x : α, (s : ℂ) * s * E i (c', join i x w) (c, join i x w) := by
          intro w
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← sum_star_msqrt_mul (hE i), Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
        rw [Finset.sum_congr rfl fun w _ => h w]
        exact Finset.sum_comm
    _ = (s : ℂ) * s * ∑ i : Fin N, ∑ b : Fin N → α, E i (c', b) (c, b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sum_join i (fun b => E i (c', b) (c, b)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
    _ = (s : ℂ) * s * ∑ b : Fin N → α, (∑ i, E i) (c', b) (c, b) := by
        rw [Finset.sum_comm]
        simp only [Matrix.sum_apply]
    _ = (1 : Matrix α α ℂ) c' c := by
        rw [hsum, hs]
        simp only [Matrix.one_apply, Prod.mk.injEq, and_true, Finset.sum_ite_irrel, Finset.sum_const,
          Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        split_ifs <;> field_simp

theorem frobInner_one_sliceAt_stine (E : Fin N → Matrix (Alice α N) (Alice α N) ℂ) (i : Fin N)
    (w : Rest α N i) (y : Alice α N) :
    frobInner (1 : Matrix α α ℂ) (sliceAt (stine E) (⟨i, w⟩, y)) =
      (((√((Fintype.card α : ℝ) ^ N))⁻¹ : ℝ) : ℂ) * (msqrt (E i) *ᵥ portVec i w) y := by
  simp only [frobInner, sliceAt_apply, stine, of_apply, Matrix.one_apply, mulVec, dotProduct,
    portVec, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x, Finset.sum_eq_single (join i x w)]
  · simp
  · intro b _ hb; simp [hb]
  · simp
  · intro k _ hk; simp [hk.symm]
  · simp

omit [Fintype α] [DecidableEq α] in
theorem sum_normSq_msqrt_mulVec {n : Type*} [Fintype n] [DecidableEq n] {E : Matrix n n ℂ}
    (hE : E.PosSemidef) (v : n → ℂ) :
    ∑ y, Complex.normSq ((msqrt E *ᵥ v) y) = (star v ⬝ᵥ (E *ᵥ v)).re := by
  have hSh : (msqrt E)ᴴ = msqrt E := (msqrt_psd (σ := E)).isHermitian.eq
  have h : star (msqrt E *ᵥ v) ⬝ᵥ (msqrt E *ᵥ v) = star v ⬝ᵥ (E *ᵥ v) := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, hSh,
      msqrt_mul_self hE]
  rw [← h, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

theorem trace_mul_signal (E : Matrix (Alice α N) (Alice α N) ℂ) (i : Fin N) :
    trace (E * signal i) = ((Fintype.card α : ℂ) ^ N)⁻¹ *
      ∑ w : Rest α N i, star (portVec i w) ⬝ᵥ (E *ᵥ portVec i w) := by
  rw [signal, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_sum, trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- **[BK, Lemma A.1]** The entanglement fidelity of port-based teleportation is
`F = d⁻² ∑ᵢ Tr(Eᵢ ηᵢ)`, `N/d²` times the success probability of discriminating the signals. -/
theorem scoreU_channel [Nonempty α] {E : Fin N → Matrix (Alice α N) (Alice α N) ℂ}
    (hE : ∀ i, (E i).PosSemidef) :
    scoreU (1 : Matrix α α ℂ) (channel E) =
      ((Fintype.card α : ℝ) ^ 2)⁻¹ * ∑ i, (trace (E i * signal i)).re := by
  set s : ℝ := (√((Fintype.card α : ℝ) ^ N))⁻¹
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) ^ N := by
    have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    positivity
  have hss : s * s = ((Fintype.card α : ℝ) ^ N)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  rw [channel, scoreU_channelOf, sum_krausLabel (M := ℝ)]
  simp only [frobInner_one_sliceAt_stine, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_inv, Complex.normSq_natCast]
  simp only [← Finset.mul_sum, sum_normSq_msqrt_mulVec (hE _), trace_mul_signal]
  have hc : ((Fintype.card α : ℂ) ^ N)⁻¹ = ((((Fintype.card α : ℝ) ^ N)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  simp only [hc, Complex.re_ofReal_mul, Complex.re_sum, ← Finset.mul_sum]
  rw [← hss]
  ring

omit [DecidableEq α] in
theorem card_rest_eq [Nonempty α] (i : Fin N) :
    (Fintype.card (Rest α N i) : ℝ) = (Fintype.card α : ℝ) ^ N / Fintype.card α := by
  have hd : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : (Fintype.card α : ℝ) * Fintype.card (Rest α N i) = (Fintype.card α : ℝ) ^ N := by
    exact_mod_cast card_rest_mul (α := α) i
  field_simp
  linarith

theorem trace_signal_mul [Nonempty α] (i j : Fin N) :
    trace (signal (α := α) i * signal j) =
      if i = j then (((Fintype.card α : ℝ) / (Fintype.card α : ℝ) ^ N : ℝ) : ℂ)
      else ((((Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ N)⁻¹ : ℝ) : ℂ) := by
  have hd : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hdN : (Fintype.card α : ℝ) ^ N ≠ 0 := pow_ne_zero _ hd
  split_ifs with h
  · subst h
    rw [trace_signal_mul_self]
    have := card_rest_eq (α := α) i
    rw [show (Fintype.card (Rest α N i) : ℂ) = ((Fintype.card (Rest α N i) : ℝ) : ℂ) by
      push_cast; rfl, this]
    push_cast
    field_simp
  · rw [trace_signal_mul_of_ne h]
    have := card_rest_eq (α := α) i
    rw [show (Fintype.card (Rest α N i) : ℂ) = ((Fintype.card (Rest α N i) : ℝ) : ℂ) by
      push_cast; rfl, this]
    push_cast
    field_simp

/-- `Tr Y = N` for `Y = ∑ᵢ ηᵢ`. -/
theorem trace_sum_signal [Nonempty α] : trace (∑ i : Fin N, signal (α := α) i) = N := by
  simp [trace_sum, trace_signal]

/-- `Tr Y² = N d/d^N + N(N - 1)/(d · d^N)`. -/
theorem re_trace_sum_signal_sq [Nonempty α] :
    (trace ((∑ i : Fin N, signal (α := α) i) * ∑ i : Fin N, signal (α := α) i)).re =
      N * ((Fintype.card α : ℝ) / (Fintype.card α : ℝ) ^ N) +
        N * (N - 1) * ((Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ N)⁻¹ := by
  set a : ℝ := (Fintype.card α : ℝ) / (Fintype.card α : ℝ) ^ N
  set b : ℝ := ((Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ N)⁻¹
  rw [Finset.sum_mul, trace_sum, Complex.re_sum]
  simp only [Finset.mul_sum, trace_sum, Complex.re_sum, trace_signal_mul]
  have : ∀ i : Fin N, (∑ j : Fin N, ((if i = j then (a : ℂ) else (b : ℂ))).re) =
      a + (N - 1) * b := by
    intro i
    have e : ∀ j : Fin N, ((if i = j then (a : ℂ) else (b : ℂ))).re =
        b + (if i = j then a - b else 0) := fun j => by split_ifs <;> simp
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ↓reduceIte]
    ring
  refine (Finset.sum_congr rfl fun i _ => this i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **[IH] Upper bound.** With maximally entangled ports, every POVM has entanglement fidelity
`F ≤ N/d²` (dual feasible point `Ω = ∑ᵢ ηᵢ`). -/
theorem scoreU_channel_le [Nonempty α] {E : Fin N → Matrix (Alice α N) (Alice α N) ℂ}
    (hE : ∀ i, (E i).PosSemidef) (hsum : ∑ i, E i = 1) :
    scoreU (1 : Matrix α α ℂ) (channel E) ≤ N / (Fintype.card α : ℝ) ^ 2 := by
  rw [scoreU_channel hE]
  have hle : ∀ i, (trace (E i * signal i)).re ≤ (trace (E i * ∑ j, signal (α := α) j)).re :=
    fun i => by
      have hrest : (∑ j ∈ Finset.univ.erase i, signal (α := α) j).PosSemidef :=
        posSemidef_sum _ fun j _ => posSemidef_signal j
      have h0 := re_trace_mul_nonneg_of_posSemidef (hE i) hrest
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Matrix.mul_add, trace_add,
        Complex.add_re]
      linarith
  have htot : ∑ i, (trace (E i * ∑ j, signal (α := α) j)).re = (N : ℝ) := by
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hsum, Matrix.one_mul, trace_sum_signal]
    simp
  have hd : (0 : ℝ) ≤ ((Fintype.card α : ℝ) ^ 2)⁻¹ := by positivity
  calc ((Fintype.card α : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, (trace (E i * signal i)).re
      ≤ ((Fintype.card α : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, (trace (E i * ∑ j, signal (α := α) j)).re := by
        apply mul_le_mul_of_nonneg_left _ hd
        exact Finset.sum_le_sum fun i _ => hle i
    _ = N / (Fintype.card α : ℝ) ^ 2 := by rw [htot]; ring

/-! ### The pretty good measurement -/

/-- The pretty good measurement for the port signals ([IH], [BK, Eq. (A.4)]). -/
noncomputable def pgm : Fin N → Matrix (Alice α N) (Alice α N) ℂ := pgmEffect signal

theorem posSemidef_pgm (i : Fin N) : (pgm (α := α) i).PosSemidef :=
  posSemidef_pgmEffect (fun j => posSemidef_signal j) i

theorem sum_pgm [NeZero N] : ∑ i : Fin N, pgm (α := α) i = 1 :=
  sum_pgmEffect fun j => posSemidef_signal j

/-- **[BK, Appendix A.3]** The pretty good measurement discriminates the port signals with
`∑ᵢ Tr(Eᵢ ηᵢ) ≥ N d²/(N + d² - 1)`. -/
theorem sum_re_trace_pgm_ge [Nonempty α] (hN : 0 < N) :
    (N : ℝ) * (Fintype.card α : ℝ) ^ 2 / (N + (Fintype.card α : ℝ) ^ 2 - 1) ≤
      ∑ i : Fin N, (trace (pgm (α := α) i * signal i)).re := by
  set D : ℝ := (Fintype.card α : ℝ) with hD
  have hD0 : 0 < D := by rw [hD]; exact_mod_cast Fintype.card_pos
  have hD1 : 1 ≤ D := by rw [hD]; exact_mod_cast Fintype.card_pos
  have hDN : 0 < D ^ N := pow_pos hD0 N
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set S := ∑ i, (trace (pinvSqrt (∑ j, signal (α := α) j) * signal i *
    pinvSqrt (∑ j, signal (α := α) j) * signal i)).re with hS
  have hη : ∀ i : Fin N, signal (α := α) i = ((D / D ^ N : ℝ) : ℂ) • portProj i := fun i => by
    rw [signal_eq_smul_portProj]
    congr 1
    have := card_rest_eq (α := α) i
    rw [show (Fintype.card (Rest α N i) : ℂ) = ((Fintype.card (Rest α N i) : ℝ) : ℂ) by
      push_cast; rfl, this, ← hD]
    push_cast
    field_simp
  have htr : ∀ i : Fin N, (trace (portProj (α := α) i)).re ≤ D ^ N / D := fun i => by
    rw [trace_portProj, Complex.natCast_re, card_rest_eq]
  have key := trace_cube_le_pgm (η := signal (α := α)) portProj
    (div_nonneg hD0.le hDN.le) portProj_isHermitian portProj_mul_self htr hη
  rw [trace_sum_signal, re_trace_sum_signal_sq, ← hS, Fintype.card_fin] at key
  simp only [Complex.natCast_re] at key
  -- `N³ ≤ N² (D² + N - 1)/D² · S`
  have e : (N : ℝ) * (D ^ N / D) * (N * (D / D ^ N) + N * (N - 1) * (D * D ^ N)⁻¹) =
      N ^ 2 * ((N + D ^ 2 - 1) / D ^ 2) := by
    field_simp
    ring
  rw [e] at key
  have hpos : 0 < (N : ℝ) + D ^ 2 - 1 := by nlinarith
  have hSge : (N : ℝ) * D ^ 2 / (N + D ^ 2 - 1) ≤ S := by
    rw [div_le_iff₀ hpos]
    have hN2 : (0 : ℝ) < N ^ 2 := by positivity
    have : (N : ℝ) ^ 2 * (N * D ^ 2) ≤ N ^ 2 * (S * (N + D ^ 2 - 1)) := by
      have h3 : (N : ℝ) ^ 3 * D ^ 2 ≤ N ^ 2 * ((N + D ^ 2 - 1) / D ^ 2) * S * D ^ 2 :=
        mul_le_mul_of_nonneg_right key (by positivity)
      have : N ^ 2 * ((N + D ^ 2 - 1) / D ^ 2) * S * D ^ 2 = N ^ 2 * (S * (N + D ^ 2 - 1)) := by
        field_simp
      nlinarith
    exact le_of_mul_le_mul_left this hN2
  exact hSge.trans (Finset.sum_le_sum fun i _ => re_trace_pgm_le (fun j => posSemidef_signal j) i)

/-- **[BK, Theorem II.1]** Port-based teleportation with the pretty good measurement has
entanglement fidelity `F ≥ N/(N + d² - 1)`. -/
theorem scoreU_pgm_ge [Nonempty α] (hN : 0 < N) :
    (N : ℝ) / (N + (Fintype.card α : ℝ) ^ 2 - 1) ≤
      scoreU (1 : Matrix α α ℂ) (channel (pgm (α := α) (N := N))) := by
  rw [scoreU_channel posSemidef_pgm]
  have h := sum_re_trace_pgm_ge (α := α) hN
  have hD0 : (0 : ℝ) < (Fintype.card α : ℝ) ^ 2 := by
    have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    positivity
  calc (N : ℝ) / (N + (Fintype.card α : ℝ) ^ 2 - 1) =
        ((Fintype.card α : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (Fintype.card α : ℝ) ^ 2 /
          (N + (Fintype.card α : ℝ) ^ 2 - 1)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hD0.le)

/-- The printed form of [BK, Theorem II.1]: `F ≥ 1 - (d² - 1)/N`. -/
theorem one_sub_le_scoreU_pgm [Nonempty α] (hN : 0 < N) :
    1 - ((Fintype.card α : ℝ) ^ 2 - 1) / N ≤
      scoreU (1 : Matrix α α ℂ) (channel (pgm (α := α) (N := N))) := by
  refine le_trans ?_ (scoreU_pgm_ge hN)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hD1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
    nlinarith
  set x : ℝ := (Fintype.card α : ℝ) ^ 2 - 1
  have hx : 0 ≤ x := by linarith
  have hpos : 0 < (N : ℝ) + x := by linarith
  have e : (N : ℝ) / (N + (Fintype.card α : ℝ) ^ 2 - 1) - (1 - x / N) = x ^ 2 / (N * (N + x)) := by
    rw [show (N : ℝ) + (Fintype.card α : ℝ) ^ 2 - 1 = N + x by ring]
    field_simp
    ring
  have : 0 ≤ x ^ 2 / (N * (N + x)) := by positivity
  linarith

/-! ### Diamond error -/

omit [Fintype α] [DecidableEq α] in
/-- A rank-one operator `K = c |u⟩⟨u|` satisfies `K ρ K = Tr(K ρ) K`. -/
theorem smul_vecMulVec_mul_mul {n : Type*} [Fintype n] (c : ℂ) (u : n → ℂ)
    (ρ : Matrix n n ℂ) :
    c • vecMulVec u (star u) * ρ * (c • vecMulVec u (star u)) =
      trace (c • vecMulVec u (star u) * ρ) • (c • vecMulVec u (star u)) := by
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul, vecMulVec_mul_vecMulVec,
    trace_smul, trace_vecMulVec, smul_smul, smul_smul]
  ext p q
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [dotProduct_comm]
  ring

/-- **Diamond error from entanglement fidelity** ([BK, proof of Corollary II.2]): for every
POVM, `½‖E - id‖⋄ ≤ d √(1 - F)` (Choi trace distance via the gentle measurement lemma, then
`diamondError_le_card_mul_choi`). -/
theorem diamondError_channel_le [Nonempty α] {E : Fin N → Matrix (Alice α N) (Alice α N) ℂ}
    (hE : ∀ i, (E i).PosSemidef) (hsum : ∑ i, E i = 1)
    (hF : 0 < scoreU (1 : Matrix α α ℂ) (channel E)) :
    diamondError (channel E) (adConj (1 : Matrix α α ℂ)) ≤
      Fintype.card α * √(1 - scoreU (1 : Matrix α α ℂ) (channel E)) := by
  set p := scoreU (1 : Matrix α α ℂ) (channel E) with hpdef
  set ρ := choiMatrix (channel E) with hρdef
  set K := choiMatrix (adConj (1 : Matrix α α ℂ)) with hKdef
  have hiso : IsIsometry (1 : Matrix α α ℂ) := by simp [IsIsometry]
  have hρ : ρ.PosSemidef := posSemidef_choiMatrix_channelOf _
  have hρ1 : trace ρ = 1 := trace_choiMatrix_channelOf_eq_one (isIsometry_stine hE hsum)
  have hKK : K * K = K := choiMatrix_adConj_mul_self hiso
  have hKpsd : K.PosSemidef := posSemidef_choiMatrix_adConj _
  have hKeff : DecoderScore.IsEffect K := DecoderScore.isEffect_of_projection hKpsd.isHermitian hKK
  have hp : DecoderScore.effectScore (K * K) ρ = p := by
    rw [hKK, DecoderScore.effectScore, hpdef, scoreU_eq_re_trace_choi_mul]
  have hg := Gentle.traceNorm_sub_gentle_le hρ hρ1 hKeff (hp ▸ hF)
  rw [hp] at hg
  have hrank : K * ρ * K = trace (K * ρ) • K := by
    rw [hKdef, choiMatrix_adConj_eq_outer]
    exact smul_vecMulVec_mul_mul _ _ _
  have hreal : trace (K * ρ) = (p : ℂ) := by
    have hKρK : (K * ρ * K).PosSemidef := by
      have := hρ.mul_mul_conjTranspose_same K
      rwa [hKpsd.isHermitian.eq] at this
    have e : trace (K * ρ) = trace (K * ρ * K) := by
      rw [trace_mul_comm (K * ρ) K, ← Matrix.mul_assoc, hKK]
    rw [e, Gentle.trace_eq_ofReal_re hKρK, ← e, hpdef, scoreU_eq_re_trace_choi_mul]
  have hK : ((p : ℂ))⁻¹ • (K * ρ * K) = K := by
    rw [hrank, hreal, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hF.ne'), one_smul]
  rw [hK] at hg
  have hd := diamondError_le_card_mul_choi (channel E) (adConj (1 : Matrix α α ℂ))
  rw [← hρdef, ← hKdef] at hd
  have hc : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
  calc diamondError (channel E) (adConj 1) ≤ Fintype.card α * (traceNorm (ρ - K) / 2) := hd
    _ ≤ Fintype.card α * √(1 - p) := by gcongr; linarith

/-- **[BK, Corollary II.2], normalized.** With the pretty good measurement,
`½‖E - id‖⋄ ≤ d √((d² - 1)/(N + d² - 1))`. -/
theorem diamondError_pgm_le [Nonempty α] (hN : 0 < N) :
    diamondError (channel (pgm (α := α) (N := N))) (adConj (1 : Matrix α α ℂ)) ≤
      Fintype.card α * √(((Fintype.card α : ℝ) ^ 2 - 1) / (N + (Fintype.card α : ℝ) ^ 2 - 1)) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hF := scoreU_pgm_ge (α := α) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hD1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
    nlinarith
  have hpos : 0 < (N : ℝ) + (Fintype.card α : ℝ) ^ 2 - 1 := by linarith
  have hF0 : 0 < scoreU (1 : Matrix α α ℂ) (channel (pgm (α := α) (N := N))) :=
    lt_of_lt_of_le (div_pos hNr hpos) hF
  refine (diamondError_channel_le posSemidef_pgm sum_pgm hF0).trans ?_
  have hc : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
  gcongr
  have e : 1 - (N : ℝ) / (N + (Fintype.card α : ℝ) ^ 2 - 1) =
      ((Fintype.card α : ℝ) ^ 2 - 1) / (N + (Fintype.card α : ℝ) ^ 2 - 1) := by
    field_simp; ring
  linarith

/-- The simplified form: `½‖E - id‖⋄ ≤ d²/√N` (full diamond norm `≤ 2d²/√N`). -/
theorem diamondError_pgm_le_sq_div_sqrt [Nonempty α] (hN : 0 < N) :
    diamondError (channel (pgm (α := α) (N := N))) (adConj (1 : Matrix α α ℂ)) ≤
      (Fintype.card α : ℝ) ^ 2 / √N := by
  refine (diamondError_pgm_le hN).trans ?_
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set D : ℝ := (Fintype.card α : ℝ)
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr Fintype.card_pos
  have hD2 : 0 ≤ D ^ 2 - 1 := by nlinarith
  have hpos : 0 < (N : ℝ) + D ^ 2 - 1 := by nlinarith
  have hle : (D ^ 2 - 1) / (N + D ^ 2 - 1) ≤ D ^ 2 / N := by
    rw [div_le_div_iff₀ hpos hNr]; nlinarith [mul_nonneg (sq_nonneg D) hD2]
  calc D * √((D ^ 2 - 1) / (N + D ^ 2 - 1)) ≤ D * √(D ^ 2 / N) := by gcongr
    _ = D ^ 2 / √N := by
      rw [Real.sqrt_div (sq_nonneg D), Real.sqrt_sq (by linarith)]; ring

theorem isChannel_channel [Nonempty α] {E : Fin N → Matrix (Alice α N) (Alice α N) ℂ}
    (hE : ∀ i, (E i).PosSemidef) (hsum : ∑ i, E i = 1) : IsChannel (channel E) :=
  isChannel_channelOf (isIsometry_stine hE hsum)

end NLQC.Core.PortBased
