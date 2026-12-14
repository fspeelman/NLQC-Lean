module

public import NLQC.Core.Localization.VaidmanStabilizer

@[expose] public section

/-!
# Symmetries of the shape classification

Source: Pauwels et al., arXiv:2408.00831v2, `app:vaidman` (`lemma:unique`: Bob's local
Clifford rotations permute the triples `P_b`; relabelling of the outcomes).

`GoodPair jX jZ`: every unitary `M` whose `N_X`, `N_Z` have the shapes `jX`, `jZ` is
equivalent to one of the eight representatives. It transfers along the symmetries
* `M ↦ M Q_g` for the monomial Cliffords `Q_g` (the 24 permutation matrices, `S ⊗ I`,
  `I ⊗ S`, `CZ`), which act on shapes by `actShape g` (`goodPair_of_gen`), and
* `M ↦ (I ⊗ H) M`, which exchanges `N_X` and `N_Z` (`goodPair_swap`),

hence along words of generators (`goodPair_of_word`). Shapes that cannot be Hermitian are
excluded by `singleKill`. `ValidShape` (four distinct states of one stabilizer basis) is
preserved by the action and implies membership in `allShapes`.
-/

set_option Elab.async false

namespace NLQC.Core

open Matrix NLQC.Math NLQC.Math.ZOmega VaidmanData
open scoped Kronecker

local notation "Q2" => Fin 2 × Fin 2

/-! ### Generators -/

/-- The index `i` as an element of `Fin 2 × Fin 2`. -/
def idxQ (i : ℕ) : Q2 := allQ2.getD i (0, 0)

theorem idxQ_q2idx (c : Q2) : idxQ (q2idx c) = c := by
  obtain ⟨a, b⟩ := c; fin_cases a <;> fin_cases b <;> rfl

/-- The monomial Clifford `Q_g` (`g < 27`). -/
def genQ (g : ℕ) : Matrix Q2 Q2 ZOmega :=
  if g < 24 then permZ (permList.getD g [])
  else of fun r c => if r = c then (genDiag.getD (g - 24) []).getD (q2idx c) 0 else 0

/-- The row of the nonzero entry of column `c` of `Q_g`. -/
def genF (g : ℕ) (c : Q2) : Q2 :=
  if g < 24 then idxQ ((permList.getD g []).getD (q2idx c) 0) else c

/-- `σ(g, j)`. -/
def sigT (g j : ℕ) : ℕ := (genSig.getD g []).getD j 0

/-- `λ(g, j)`. -/
def lamT (g j : ℕ) : ZOmega := (genLam.getD g []).getD j 0

/-- The action on shapes. -/
def actShape (g : ℕ) (j : List ℕ) : List ℕ := allQ2.map fun c => sigT g (shapeCol j (genF g c))

theorem shapeCol_actShape (g : ℕ) (j : List ℕ) (c : Q2) :
    shapeCol (actShape g j) c = sigT g (shapeCol j (genF g c)) := by
  obtain ⟨a, b⟩ := c; fin_cases a <;> fin_cases b <;> rfl

/-- The exact identities of generator `g`: `Q_g† ŝ_j = λ ŝ_{σ j}`, the column structure, and the
block structure of `σ`. -/
def genAt (g : ℕ) : Bool :=
  ((List.range 60).all fun j =>
    (allQ2.all fun r => (allQ2.map fun m => ZOmega.conj (genQ g m r) * stabVec j m).sum ==
      lamT g j * stabVec (sigT g j) r) &&
    lamT g j * ZOmega.conj (lamT g j) == 1 && decide (sigT g j < 60) &&
    classOf (sigT g j) == classOf j && sigT g j / 4 == sigT g (4 * (j / 4)) / 4 &&
    (List.range 4).all fun i => 4 * (j / 4) + i == j || sigT g (4 * (j / 4) + i) != sigT g j) &&
  (allQ2.all fun c => (allQ2.all fun k => k == genF g c || genQ g k c == 0) &&
    genQ g (genF g c) c * ZOmega.conj (genQ g (genF g c) c) == 1 &&
    allQ2.all fun c' => c == c' || genF g c != genF g c')

set_option maxRecDepth 100000 in
theorem genAt_0 : genAt 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_1 : genAt 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_2 : genAt 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_3 : genAt 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_4 : genAt 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_5 : genAt 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_6 : genAt 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_7 : genAt 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_8 : genAt 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_9 : genAt 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_10 : genAt 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_11 : genAt 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_12 : genAt 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_13 : genAt 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_14 : genAt 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_15 : genAt 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_16 : genAt 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_17 : genAt 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_18 : genAt 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_19 : genAt 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_20 : genAt 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_21 : genAt 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_22 : genAt 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_23 : genAt 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_24 : genAt 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_25 : genAt 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem genAt_26 : genAt 26 = true := by decide +kernel

theorem genAt_all : ∀ g < 27, genAt g = true := by
  intro g hg
  interval_cases g
  exacts [genAt_0, genAt_1, genAt_2, genAt_3, genAt_4, genAt_5, genAt_6, genAt_7, genAt_8,
    genAt_9, genAt_10, genAt_11, genAt_12, genAt_13, genAt_14, genAt_15, genAt_16, genAt_17,
    genAt_18, genAt_19, genAt_20, genAt_21, genAt_22, genAt_23, genAt_24, genAt_25, genAt_26]

theorem stabBasis_eq :
    ∀ L < 15, stabBasis.getD L [] = [4 * L, 4 * L + 1, 4 * L + 2, 4 * L + 3] := by
  decide

theorem mem_stabBasis {L t : ℕ} (hL : L < 15) : t ∈ stabBasis.getD L [] ↔ t / 4 = L := by
  rw [stabBasis_eq L hL]
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  omega

/-! ### Valid shapes -/

/-- Four distinct states of one stabilizer basis. -/
def ValidShape (j : List ℕ) : Prop :=
  j.length = 4 ∧ (∃ L < 15, ∀ c, shapeCol j c / 4 = L) ∧
    ∀ c c', c ≠ c' → shapeCol j c ≠ shapeCol j c'

theorem eq_of_length_four {j : List ℕ} (h : j.length = 4) :
    j = [shapeCol j (0, 0), shapeCol j (0, 1), shapeCol j (1, 0), shapeCol j (1, 1)] := by
  match j, h with
  | [a, b, c, d], _ => rfl

theorem ValidShape.mem_allShapes {j : List ℕ} (h : ValidShape j) : j ∈ allShapes := by
  obtain ⟨hlen, ⟨L, hL, hcol⟩, hdist⟩ := h
  rw [eq_of_length_four hlen]
  exact basis_shapes hL ((mem_stabBasis hL).mpr (hcol _)) ((mem_stabBasis hL).mpr (hcol _))
    ((mem_stabBasis hL).mpr (hcol _)) ((mem_stabBasis hL).mpr (hcol _))
    (hdist _ _ (by decide)) (hdist _ _ (by decide)) (hdist _ _ (by decide))
    (hdist _ _ (by decide)) (hdist _ _ (by decide)) (hdist _ _ (by decide))

theorem genAt_spec {g : ℕ} (hg : genAt g = true) :
    (∀ j < 60, (∀ r, (allQ2.map fun m => ZOmega.conj (genQ g m r) * stabVec j m).sum =
      lamT g j * stabVec (sigT g j) r) ∧ lamT g j * ZOmega.conj (lamT g j) = 1 ∧ sigT g j < 60 ∧
      classOf (sigT g j) = classOf j ∧ sigT g j / 4 = sigT g (4 * (j / 4)) / 4 ∧
      ∀ i < 4, 4 * (j / 4) + i ≠ j → sigT g (4 * (j / 4) + i) ≠ sigT g j) ∧
    ∀ c, (∀ k, k ≠ genF g c → genQ g k c = 0) ∧
      genQ g (genF g c) c * ZOmega.conj (genQ g (genF g c) c) = 1 ∧
      ∀ c', c ≠ c' → genF g c ≠ genF g c' := by
  simp only [genAt, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at hg
  refine ⟨fun j hj => ?_, fun c => ?_⟩
  · obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hg.1 j hj
    refine ⟨fun r => h1 r (mem_allQ2 r), h2, h3, h4, h5, fun i hi hne => ?_⟩
    rcases h6 i hi with h | h
    · exact absurd h hne
    · exact h
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hg.2 c (mem_allQ2 c)
    refine ⟨fun k hk => ?_, h2, fun c' hc => ?_⟩
    · rcases h1 k (mem_allQ2 k) with h | h
      · exact absurd h hk
      · exact h
    · rcases h3 c' (mem_allQ2 c') with h | h
      · exact absurd h hc
      · exact h

theorem ValidShape.act {g : ℕ} (hg : genAt g = true) {j : List ℕ} (h : ValidShape j) :
    ValidShape (actShape g j) := by
  obtain ⟨hlen, ⟨L, hL, hcol⟩, hdist⟩ := h
  obtain ⟨hs, hc⟩ := genAt_spec hg
  have hlt : ∀ c, shapeCol j c < 60 := fun c => by have := hcol c; omega
  refine ⟨by simp [actShape, allQ2], ⟨sigT g (4 * L) / 4, ?_, fun c => ?_⟩, fun c c' hne => ?_⟩
  · have := (hs (4 * L) (by omega)).2.2.1; omega
  · rw [shapeCol_actShape, (hs _ (hlt _)).2.2.2.2.1, hcol]
  · rw [shapeCol_actShape, shapeCol_actShape]
    have hf := (hc c).2.2 c' hne
    have hd := hdist _ _ hf
    have hj := hlt (genF g c)
    have hblock : shapeCol j (genF g c') / 4 = shapeCol j (genF g c) / 4 := by
      rw [hcol, hcol]
    intro heq
    have := (hs _ hj).2.2.2.2.2 (shapeCol j (genF g c') % 4) (Nat.mod_lt _ (by norm_num))
    rw [← hblock, Nat.div_add_mod] at this
    exact this (Ne.symm hd) heq.symm

/-! ### The good-pair property and its transfer -/

/-- Every unitary with shapes `(jX, jZ)` is equivalent to a representative. -/
def GoodPair (jX jZ : List ℕ) : Prop :=
  ∀ M : Matrix Q2 Q2 ℂ, M ∈ unitaryGroup Q2 ℂ → ∀ q s : Q2 → ℂ, (∀ c, ‖q c‖ = 1) →
    (∀ c, ‖s c‖ = 1) → bobN M pX = shapeMat jX q → bobN M pZ = shapeMat jZ s →
      ∃ i < 8, BasisEquiv (repC i) M

theorem cpx_genQ_monomial {g : ℕ} (hg : genAt g = true) : IsMonomialUnitary (cpx (genQ g)) := by
  obtain ⟨-, hc⟩ := genAt_spec hg
  have hcol : ∀ c k, k ≠ genF g c → cpx (genQ g) k c = 0 := fun c k hk => by
    simp [cpx, (hc c).1 k hk]
  have hunit : ∀ c, star (cpx (genQ g) (genF g c) c) * cpx (genQ g) (genF g c) c = 1 := fun c => by
    have := congrArg toC (hc c).2.1
    rw [toC_mul, toC_conj, toC_one, mul_comm] at this
    simpa [cpx] using this
  have hcu : (cpx (genQ g))ᴴ * cpx (genQ g) = 1 := by
    ext c c'
    rw [Matrix.mul_apply, Finset.sum_eq_single (genF g c')]
    · by_cases h : c = c'
      · subst h; simp only [conjTranspose_apply, Matrix.one_apply_eq]; exact hunit c
      · rw [Matrix.one_apply_ne h, conjTranspose_apply,
          hcol c (genF g c') ((hc c').2.2 c (Ne.symm h)), star_zero, zero_mul]
    · intro k _ hk; rw [hcol c' k hk, mul_zero]
    · simp
  have hmem : cpx (genQ g) ∈ unitaryGroup Q2 ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]; exact hcu
  refine ⟨hmem, ?_⟩
  have hstar : IsRowMonomial (star (cpx (genQ g))) := fun c =>
    ⟨genF g c, fun k hk => by rw [star_apply, hcol c k hk, star_zero]⟩
  simpa using hstar.star_of_unitary (Unitary.star_mem hmem)

theorem gen_row {g : ℕ} (hg : genAt g = true) {j : ℕ} (hj : j < 60) (r : Q2) :
    ∑ m, star (cpx (genQ g) m r) * stabC j m = toC (lamT g j) * stabC (sigT g j) r := by
  obtain ⟨hs, -⟩ := genAt_spec hg
  obtain ⟨hrow, -, -, hcl, -⟩ := hs j hj
  have h := congrArg toC (hrow r)
  rw [← toCHom_apply, map_list_sum, List.map_map] at h
  have h2 : ∑ m, star (toC (genQ g m r)) * toC (stabVec j m) =
      toC (lamT g j) * toC (stabVec (sigT g j) r) := by
    rw [← sum_allQ2, ← toC_mul, ← h]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    simp [toC_mul, toC_conj]
  simp only [stabC, cpx, map_apply, toCHom_apply, hcl]
  rw [show (∑ m, star (toC (genQ g m r)) * (toC (stabEntry j m) / toC (sqrtClass (classOf j)))) =
    (∑ m, star (toC (genQ g m r)) * toC (stabVec j m)) / toC (sqrtClass (classOf j)) by
      rw [Finset.sum_div]; congr 1; ext m; simp [stabVec, mul_div_assoc], h2]
  simp [stabVec, mul_div_assoc]

theorem shapeMat_conj_gen {g : ℕ} (hg : genAt g = true) {j : List ℕ} (hj : ValidShape j)
    {q : Q2 → ℂ} (hq : ∀ c, ‖q c‖ = 1) : ∃ q' : Q2 → ℂ, (∀ c, ‖q' c‖ = 1) ∧
      star (cpx (genQ g)) * shapeMat j q * cpx (genQ g) = shapeMat (actShape g j) q' := by
  obtain ⟨hs, hc⟩ := genAt_spec hg
  obtain ⟨-, ⟨L, hL, hcol⟩, -⟩ := hj
  have hlt : ∀ c, shapeCol j c < 60 := fun c => by have := hcol c; omega
  set d : Q2 → ℂ := fun c => toC (genQ g (genF g c) c)
  refine ⟨fun c => d c * q (genF g c) * toC (lamT g (shapeCol j (genF g c))), fun c => ?_, ?_⟩
  · have h1 := congrArg toC (hc c).2.1
    have h2 := congrArg toC (hs _ (hlt (genF g c))).2.1
    rw [toC_mul, toC_conj, toC_one, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq] at h1 h2
    have e1 : ‖d c‖ = 1 := by nlinarith [norm_nonneg (d c), (by exact_mod_cast h1 : ‖d c‖ ^ 2 = 1)]
    have e2 : ‖toC (lamT g (shapeCol j (genF g c)))‖ = 1 := by
      have : ‖toC (lamT g (shapeCol j (genF g c)))‖ ^ 2 = 1 := by exact_mod_cast h2
      nlinarith [norm_nonneg (toC (lamT g (shapeCol j (genF g c))))]
    rw [norm_mul, norm_mul, e1, hq, e2]; norm_num
  · ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single (genF g c)]
    · rw [Matrix.mul_apply]
      simp only [shapeMat, of_apply, shapeCol_actShape, star_apply]
      rw [show (∑ m, star (cpx (genQ g) m r) * (q (genF g c) * stabC (shapeCol j (genF g c)) m)) =
          q (genF g c) * ∑ m, star (cpx (genQ g) m r) * stabC (shapeCol j (genF g c)) m by
        rw [Finset.mul_sum]; congr 1; ext m; ring, gen_row hg (hlt _)]
      simp only [d, cpx, map_apply, toCHom_apply]
      ring
    · intro k _ hk
      simp [cpx, (hc c).1 k hk]
    · simp

theorem goodPair_of_gen {g : ℕ} (hg : genAt g = true) {jX jZ : List ℕ} (hX : ValidShape jX)
    (hZ : ValidShape jZ) (h : GoodPair (actShape g jX) (actShape g jZ)) : GoodPair jX jZ := by
  intro M hM q s hq hs hMX hMZ
  have hQ := cpx_genQ_monomial hg
  obtain ⟨q', hq', hX'⟩ := shapeMat_conj_gen hg hX hq
  obtain ⟨s', hs', hZ'⟩ := shapeMat_conj_gen hg hZ hs
  obtain ⟨i, hi, he⟩ := h (M * cpx (genQ g)) (Submonoid.mul_mem _ hM hQ.1) q' s' hq' hs'
    (by rw [bobN_mul_diagonal, hMX, hX']) (by rw [bobN_mul_diagonal, hMZ, hZ'])
  refine ⟨i, hi, he.trans ?_⟩
  have := basisEquiv_monomial hQ.adjoint (M * cpx (genQ g))
  rwa [Matrix.mul_assoc, show cpx (genQ g) * star (cpx (genQ g)) = 1 from
    (mem_unitaryGroup_iff).mp hQ.1, Matrix.mul_one] at this

/-- `√2 H`. -/
def hadamardHat : Matrix (Fin 2) (Fin 2) ZOmega := !![1, 1; 1, -1]

/-- The Hadamard gate. -/
noncomputable def hadamardC : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt (2 : ℕ))⁻¹ : ℂ) • cpx hadamardHat

theorem hadamard_identities :
    hadamardHatᴴ * hadamardHat = ((2 : ℕ) : ZOmega) • 1 ∧
    hadamardHatᴴ * pauliWR (1, 0) * hadamardHat = ((2 : ℕ) : ZOmega) • pauliWR (0, 1) ∧
    hadamardHatᴴ * pauliWR (0, 1) * hadamardHat = ((2 : ℕ) : ZOmega) • pauliWR (1, 0) := by
  decide

theorem hadamardC_mem : hadamardC ∈ unitaryGroup (Fin 2) ℂ :=
  smul_cpx_mem_unitary two_pos hadamard_identities.1

theorem hadamardC_conj {σ τ : Fin 2 × Fin 2}
    (h : hadamardHatᴴ * pauliWR σ * hadamardHat = ((2 : ℕ) : ZOmega) • pauliWR τ) :
    star hadamardC * pauliW σ * hadamardC = pauliW τ := by
  have hr : star ((Real.sqrt (2 : ℕ))⁻¹ : ℂ) = ((Real.sqrt (2 : ℕ))⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv]; exact Complex.conj_ofReal _
  rw [hadamardC, star_smul, hr, star_eq_conjTranspose, ← cpx_ct, ← cpx_pauliWR σ,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← cpx_mul, ← cpx_mul, h, cpx_smul_nat,
    cpx_pauliWR, smul_smul, smul_smul]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast
  rw [inv_mul_cancel₀ two_ne_zero, one_smul]

theorem bobN_one_kronecker (M : Matrix Q2 Q2 ℂ) (U σ : Matrix (Fin 2) (Fin 2) ℂ) :
    bobN (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U) * M) σ = bobN M (star U * σ * U) := by
  simp only [bobN, star_mul, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ σ), ← mul_kronecker_mul,
    ← Matrix.mul_assoc ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Uᴴ), ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.one_mul]

theorem goodPair_swap {jX jZ : List ℕ} (h : GoodPair jZ jX) : GoodPair jX jZ := by
  intro M hM q s hq hs hMX hMZ
  set M' := ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ hadamardC) * M
  have hM' : M' ∈ unitaryGroup Q2 ℂ :=
    Submonoid.mul_mem _ (kronecker_mem_unitaryGroup (one_mem _) hadamardC_mem) hM
  obtain ⟨i, hi, he⟩ := h M' hM' s q hs hq
    (by rw [bobN_one_kronecker, show star hadamardC * pX * hadamardC = pZ from
      hadamardC_conj hadamard_identities.2.1, hMZ])
    (by rw [bobN_one_kronecker, show star hadamardC * pZ * hadamardC = pX from
      hadamardC_conj hadamard_identities.2.2, hMX])
  exact ⟨i, hi, he.trans (basisEquiv_local (one_mem _) hadamardC_mem M).symm⟩

/-- One generator (`g < 27` a monomial Clifford, `27` the swap of `N_X` and `N_Z`). -/
def applyGen (g : ℕ) (p : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if g = 27 then (p.2, p.1) else (actShape g p.1, actShape g p.2)

/-- A word of generators, applied left to right. -/
def applyWord : List ℕ → List ℕ × List ℕ → List ℕ × List ℕ
  | [], p => p
  | g :: w, p => applyWord w (applyGen g p)

theorem goodPair_of_word : ∀ (w : List ℕ), (∀ g ∈ w, g ≤ 27) → ∀ (p : List ℕ × List ℕ),
    ValidShape p.1 → ValidShape p.2 → GoodPair (applyWord w p).1 (applyWord w p).2 →
      GoodPair p.1 p.2
  | [], _, _, _, _, h => h
  | g :: w, hw, p, h1, h2, h => by
    have hg : g ≤ 27 := hw g (by simp)
    have hrest := goodPair_of_word w (fun g' hg' => hw g' (by simp [hg'])) (applyGen g p)
    have h' : GoodPair (applyWord w (applyGen g p)).1 (applyWord w (applyGen g p)).2 := h
    by_cases h27 : g = 27
    · subst h27
      simp only [applyGen, ↓reduceIte] at hrest h'
      exact goodPair_swap (hrest h2 h1 h')
    · have hgl : g < 27 := by omega
      have hga := genAt_all g hgl
      simp only [applyGen, h27, ↓reduceIte] at hrest h'
      exact goodPair_of_gen hga h1 h2 (hrest (h1.act hga) (h2.act hga) h')

end NLQC.Core
