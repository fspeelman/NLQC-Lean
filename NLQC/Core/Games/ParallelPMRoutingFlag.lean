module

public import NLQC.Core.Games.ParallelPMRouting

@[expose] public section

/-!
# Two parallel prepare-and-measure rounds: an attack beating `β²`
-/

namespace NLQC.Core.CloningGame.PMFlag

open Matrix NLQC NLQC.Math NLQC.Core.DecoderScore NLQC.Core.BoundedWorkspace
open scoped ComplexOrder Kronecker

/-! ### Two-qubit blocks -/

theorem kron_sub_right {l m n p : Type} (A : Matrix l m ℂ) (B C : Matrix n p ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [mul_sub]

theorem kron_sub_left {l m n p : Type} (A B : Matrix l m ℂ) (C : Matrix n p ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [sub_mul]

/-- The prepare-and-measure test `M2` on a pair `(o, r)` (output, reference). -/
noncomputable def pmPair : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  of fun p q => (1 / 2 : ℂ) * ((if p.1 = q.1 ∧ p.2 = q.2 ∧ p.1 = p.2 then 1 else 0) +
    (if p.1 + q.1 + p.2 + q.2 = 0 then 1 / 2 else 0))

theorem routePMTest_false_eq_pmPair (a o r a' o' r' : Fin 2) :
    routePMTest false ((a, o), r) ((a', o'), r') =
      if o = o' then pmPair (a, r) (a', r') else 0 := by
  rw [routePMTest_false_apply]
  rfl

theorem routePMTest_true_eq_pmPair (a o r a' o' r' : Fin 2) :
    routePMTest true ((o, a), r) ((o', a'), r') =
      if o = o' then pmPair (a, r) (a', r') else 0 := by
  rw [routePMTest_true_apply]
  rfl

/-- The singlet projector on a pair of qubits. -/
noncomputable def singletProj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  of fun p q => if p.1 ≠ p.2 ∧ q.1 ≠ q.2 then (if p.1 = q.1 then 1 / 2 else -1 / 2) else 0

/-- The real phase flip `iY = [[0, 1], [-1, 0]]`, which exchanges the two outcomes of both BB84
bases. -/
noncomputable def flipY : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

theorem singletProj_conjTranspose : singletProjᴴ = singletProj := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [singletProj, conjTranspose_apply]

theorem singletProj_mul_self : singletProj * singletProj = singletProj := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [singletProj, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

theorem flipY_mul_conjTranspose : flipY * flipYᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipY, Matrix.mul_apply, Fin.sum_univ_two]

theorem flipY_conjTranspose_mul : flipYᴴ * flipY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipY, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The flip exchanges acceptance and rejection**: `(iY ⊗ 1)† M2 (iY ⊗ 1) = 1 - M2`. -/
theorem flip_conj_pmPair :
    (flipY ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * pmPair * (flipY ⊗ₖ 1) = 1 - pmPair := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [flipY, pmPair, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      kroneckerMap_apply, conjTranspose_apply] <;> norm_num

/-! ### One round `((x, e), (y, r))` -/

/-- The registers of one round of the attack: `((x, e), (y, r))`, where `x` is the output whose
flag is the ancilla `e`, `y` is the other output and `r` the referee's qubit. -/
abbrev Site : Type := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)

/-- The test of the output `y`: `1_{xe} ⊗ M2_{yr}`. -/
noncomputable def testY : Matrix Site Site ℂ :=
  (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ pmPair

/-- The test of the output `x`: `M2_{xr} ⊗ 1_{ey}`. -/
noncomputable def testX : Matrix Site Site ℂ :=
  of fun h h' => if h.1.2 = h'.1.2 ∧ h.2.1 = h'.2.1 then pmPair (h.1.1, h.2.2) (h'.1.1, h'.2.2)
    else 0

/-- The flag: the singlet projector on `(x, e)`. -/
noncomputable def flagQ : Matrix Site Site ℂ :=
  singletProj ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)

/-- The correction: `iY` on the output `y`. -/
noncomputable def siteFlip : Matrix Site Site ℂ :=
  (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ (flipY ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem flagQ_conjTranspose : flagQᴴ = flagQ := by
  rw [flagQ, conjTranspose_kronecker, singletProj_conjTranspose, conjTranspose_one]

theorem flagQ_mul_self : flagQ * flagQ = flagQ := by
  rw [flagQ, ← mul_kronecker_mul, singletProj_mul_self, Matrix.mul_one]

theorem testY_mul_flagQ : testY * flagQ = flagQ * testY := by
  simp only [testY, flagQ, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem siteFlip_mul_flagQ : siteFlip * flagQ = flagQ * siteFlip := by
  simp only [siteFlip, flagQ, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem siteFlip_conjTranspose_mul : siteFlipᴴ * siteFlip = 1 := by
  simp only [siteFlip, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, flipY_conjTranspose_mul, one_kronecker_one]

theorem siteFlip_conj_testY : siteFlipᴴ * testY * siteFlip = 1 - testY := by
  rw [siteFlip, testY, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, flip_conj_pmPair, kron_sub_right,
    one_kronecker_one]


/-! ### Controlled corrections -/

section Controlled

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- **A correction controlled by the first factor**: for a projector `Q` commuting with `A`,
`((1 - Q) ⊗ 1 + Q ⊗ V)† (A ⊗ B) ((1 - Q) ⊗ 1 + Q ⊗ V) = (1 - Q)A ⊗ B + QA ⊗ V†BV`. -/
theorem ctrl_conj_left {Q : Matrix n n ℂ} (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) (V : Matrix k k ℂ)
    {A : Matrix n n ℂ} (hA : A * Q = Q * A) (B : Matrix k k ℂ) :
    ((1 - Q) ⊗ₖ (1 : Matrix k k ℂ) + Q ⊗ₖ V)ᴴ * (A ⊗ₖ B) * ((1 - Q) ⊗ₖ 1 + Q ⊗ₖ V) =
      ((1 - Q) * A) ⊗ₖ B + (Q * A) ⊗ₖ (Vᴴ * B * V) := by
  have e1 : (1 - Q) * A * (1 - Q) = (1 - Q) * A := by
    calc (1 - Q) * A * (1 - Q) = A - Q * A - A * Q + Q * (A * Q) := by noncomm_ring
      _ = (1 - Q) * A := by rw [hA, ← Matrix.mul_assoc, hQQ]; noncomm_ring
  have e2 : (1 - Q) * A * Q = 0 := by
    calc (1 - Q) * A * Q = A * Q - Q * (A * Q) := by noncomm_ring
      _ = 0 := by rw [hA, ← Matrix.mul_assoc, hQQ, sub_self]
  have e3 : Q * A * (1 - Q) = 0 := by
    calc Q * A * (1 - Q) = Q * A - Q * (A * Q) := by noncomm_ring
      _ = 0 := by rw [hA, ← Matrix.mul_assoc, hQQ, sub_self]
  have e4 : Q * A * Q = Q * A := by rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hQQ]
  rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_sub,
    conjTranspose_one, conjTranspose_one, hQ]
  simp only [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    e1, e2, e3, e4, zero_kronecker, add_zero, zero_add]

/-- **A correction controlled by the second factor** (mirror of `ctrl_conj_left`). -/
theorem ctrl_conj_right {Q : Matrix k k ℂ} (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) (V : Matrix n n ℂ)
    (A : Matrix n n ℂ) {B : Matrix k k ℂ} (hB : B * Q = Q * B) :
    ((1 : Matrix n n ℂ) ⊗ₖ (1 - Q) + V ⊗ₖ Q)ᴴ * (A ⊗ₖ B) * (1 ⊗ₖ (1 - Q) + V ⊗ₖ Q) =
      A ⊗ₖ ((1 - Q) * B) + (Vᴴ * A * V) ⊗ₖ (Q * B) := by
  have e1 : (1 - Q) * B * (1 - Q) = (1 - Q) * B := by
    calc (1 - Q) * B * (1 - Q) = B - Q * B - B * Q + Q * (B * Q) := by noncomm_ring
      _ = (1 - Q) * B := by rw [hB, ← Matrix.mul_assoc, hQQ]; noncomm_ring
  have e2 : (1 - Q) * B * Q = 0 := by
    calc (1 - Q) * B * Q = B * Q - Q * (B * Q) := by noncomm_ring
      _ = 0 := by rw [hB, ← Matrix.mul_assoc, hQQ, sub_self]
  have e3 : Q * B * (1 - Q) = 0 := by
    calc Q * B * (1 - Q) = Q * B - Q * (B * Q) := by noncomm_ring
      _ = 0 := by rw [hB, ← Matrix.mul_assoc, hQQ, sub_self]
  have e4 : Q * B * Q = Q * B := by rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hQQ]
  rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_sub,
    conjTranspose_one, conjTranspose_one, hQ]
  simp only [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    e1, e2, e3, e4, kronecker_zero, add_zero, zero_add]

end Controlled

/-! ### The decoded test of the target string `(Bob, Alice)` -/

/-- Alice's decoder for the target string `(true, false)` in round coordinates: the flag of round
`0` (the singlet of `(a₀, e_A)`) controls `iY` on her round-`1` output `a₁`. -/
noncomputable def decAHat : Matrix (Site × Site) (Site × Site) ℂ :=
  (1 - flagQ) ⊗ₖ (1 : Matrix Site Site ℂ) + flagQ ⊗ₖ siteFlip

/-- Bob's decoder for the target string `(true, false)`: the flag of round `1` (the singlet of
`(b₁, e_B)`) controls `iY` on his round-`0` output `b₀`. -/
noncomputable def decBHat : Matrix (Site × Site) (Site × Site) ℂ :=
  (1 : Matrix Site Site ℂ) ⊗ₖ (1 - flagQ) + siteFlip ⊗ₖ flagQ

theorem siteFlip_conjTranspose_mul_flagQ : siteFlipᴴ * flagQ = flagQ * siteFlipᴴ := by
  have h := congrArg conjTranspose siteFlip_mul_flagQ
  rw [conjTranspose_mul, conjTranspose_mul, flagQ_conjTranspose] at h
  exact h.symm

theorem siteFlip_conj_mul_testY {X : Matrix Site Site ℂ} (hX : siteFlipᴴ * X = X * siteFlipᴴ) :
    siteFlipᴴ * (X * testY) * siteFlip = X * (1 - testY) := by
  calc siteFlipᴴ * (X * testY) * siteFlip = X * (siteFlipᴴ * testY * siteFlip) := by
        rw [← Matrix.mul_assoc, hX]
        simp only [Matrix.mul_assoc]
    _ = X * (1 - testY) := by rw [siteFlip_conj_testY]

/-- **The decoded test of the target string `(true, false)`** (Bob in round `0`, Alice in round
`1`, both tested on their `y` outputs): with `P = 1 - Q`,
`W†(T_y ⊗ T_y)W = PT_y ⊗ PT_y + P(1 - T_y) ⊗ QT_y + QT_y ⊗ P(1 - T_y) + Q(1 - T_y) ⊗ Q(1 - T_y)`.
When both flags fire, both raw outputs are flipped, so a double failure becomes a double pass. -/
theorem decoded_testY_testY :
    (decAHat * decBHat)ᴴ * (testY ⊗ₖ testY) * (decAHat * decBHat) =
      ((1 - flagQ) * testY) ⊗ₖ ((1 - flagQ) * testY) +
        ((1 - flagQ) * (1 - testY)) ⊗ₖ (flagQ * testY) +
        (flagQ * testY) ⊗ₖ ((1 - flagQ) * (1 - testY)) +
        (flagQ * (1 - testY)) ⊗ₖ (flagQ * (1 - testY)) := by
  have hA : (decAHat * decBHat)ᴴ * (testY ⊗ₖ testY) * (decAHat * decBHat) =
      decBHatᴴ * (decAHatᴴ * (testY ⊗ₖ testY) * decAHat) * decBHat := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hT1 : testY * flagQ = flagQ * testY := testY_mul_flagQ
  have hT2 : (1 - testY) * flagQ = flagQ * (1 - testY) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, testY_mul_flagQ]
  have hP : siteFlipᴴ * (1 - flagQ) = (1 - flagQ) * siteFlipᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      siteFlip_conjTranspose_mul_flagQ]
  rw [hA, decAHat, ctrl_conj_left flagQ_conjTranspose flagQ_mul_self siteFlip hT1 testY,
    siteFlip_conj_testY, Matrix.mul_add, Matrix.add_mul, decBHat,
    ctrl_conj_right flagQ_conjTranspose flagQ_mul_self siteFlip _ hT1,
    ctrl_conj_right flagQ_conjTranspose flagQ_mul_self siteFlip _ hT2,
    siteFlip_conj_mul_testY hP, siteFlip_conj_mul_testY siteFlip_conjTranspose_mul_flagQ]
  abel

/-! ### The attack vector of one round -/

/-- **The attack vector of one round** (unnormalized, `‖u‖² = 396`), on `|x e y r⟩`:
`12(|0000⟩ + |1111⟩) + 2(|0101⟩ + |1010⟩) + 5(|0110⟩ + |1001⟩ + |0011⟩ + |1100⟩)`. -/
noncomputable def flagVec : Site → ℂ := fun h =>
  if (h.1.1 = h.1.2 ∧ h.1.1 = h.2.1 ∧ h.1.1 = h.2.2) then 12
  else if (h.1.1 ≠ h.1.2 ∧ h.1.1 = h.2.1 ∧ h.1.2 = h.2.2) then 2
  else if (h.1.1 ≠ h.1.2 ∧ h.2.1 ≠ h.2.2) then 5
  else if (h.1.1 = h.1.2 ∧ h.2.1 = h.2.2 ∧ h.1.1 ≠ h.2.1) then 5
  else 0

/-- The flagged component `Q u = Ψ⁻_{xe} ⊗ (3/√2)(|10⟩ - |01⟩)_{yr}` (unnormalized). -/
noncomputable def flagSing : Site → ℂ := fun h =>
  if h.1.1 ≠ h.1.2 ∧ h.2.1 ≠ h.2.2 then (if h.1.1 = h.2.1 then -3 / 2 else 3 / 2) else 0

theorem flagVec_norm : star flagVec ⬝ᵥ flagVec = 396 := by
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, flagVec, map_ofNat]
  norm_num

theorem flagVec_testY : star flagVec ⬝ᵥ (testY *ᵥ flagVec) = 338 := by
  simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, flagVec, testY,
    kroneckerMap_apply, pmPair, Matrix.one_apply, map_ofNat]
  norm_num

theorem flagVec_testX : star flagVec ⬝ᵥ (testX *ᵥ flagVec) = 338 := by
  simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, flagVec, testX,
    pmPair, map_ofNat]
  norm_num

theorem flagQ_mulVec_flagVec : flagQ *ᵥ flagVec = flagSing := by
  ext ⟨⟨x, e⟩, ⟨y, r⟩⟩
  fin_cases x <;> fin_cases e <;> fin_cases y <;> fin_cases r <;>
    simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, flagVec, flagSing, flagQ,
      singletProj, kroneckerMap_apply, Matrix.one_apply] <;> norm_num

theorem testY_mulVec_flagSing : testY *ᵥ flagSing = 0 := by
  ext ⟨⟨x, e⟩, ⟨y, r⟩⟩
  fin_cases x <;> fin_cases e <;> fin_cases y <;> fin_cases r <;>
    simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, flagSing, testY, pmPair,
      kroneckerMap_apply, Matrix.one_apply] <;> norm_num

theorem flagVec_flagSing : star flagVec ⬝ᵥ flagSing = 9 := by
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, flagVec, flagSing, map_ofNat]
  norm_num

/-! ### Product vectors over the two rounds -/

/-- The product vector `u ⊗ v` on the two rounds. -/
def prodS (u v : Site → ℂ) : Site × Site → ℂ := fun p => u p.1 * v p.2

theorem kron_mulVec_prodS (A B : Matrix Site Site ℂ) (u v : Site → ℂ) :
    (A ⊗ₖ B) *ᵥ prodS u v = prodS (A *ᵥ u) (B *ᵥ v) := by
  ext ⟨h₁, h₂⟩
  simp only [mulVec, dotProduct, prodS, kroneckerMap_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem star_prodS_dotProduct (u v u' v' : Site → ℂ) :
    star (prodS u v) ⬝ᵥ prodS u' v' = (star u ⬝ᵥ u') * (star v ⬝ᵥ v') := by
  simp only [dotProduct, prodS, Pi.star_apply, star_mul']
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The expectation `⟨u|X|u⟩` of a one-round operator in the attack vector (unnormalized). -/
noncomputable def ev (X : Matrix Site Site ℂ) : ℂ := star flagVec ⬝ᵥ (X *ᵥ flagVec)

theorem expect_kron (A B : Matrix Site Site ℂ) :
    star (prodS flagVec flagVec) ⬝ᵥ ((A ⊗ₖ B) *ᵥ prodS flagVec flagVec) = ev A * ev B := by
  rw [kron_mulVec_prodS, star_prodS_dotProduct]
  rfl

theorem ev_add (A B : Matrix Site Site ℂ) : ev (A + B) = ev A + ev B := by
  rw [ev, ev, ev, add_mulVec, dotProduct_add]

theorem ev_sub (A B : Matrix Site Site ℂ) : ev (A - B) = ev A - ev B := by
  rw [ev, ev, ev, sub_mulVec, dotProduct_sub]

theorem ev_one : ev 1 = 396 := by rw [ev, one_mulVec, flagVec_norm]

theorem ev_testY : ev testY = 338 := flagVec_testY

theorem ev_testX : ev testX = 338 := flagVec_testX

theorem ev_flagQ : ev flagQ = 9 := by rw [ev, flagQ_mulVec_flagVec, flagVec_flagSing]

/-- **The flag never fires together with a pass of `y`**: `⟨u|Q T_y|u⟩ = 0`. -/
theorem ev_flagQ_testY : ev (flagQ * testY) = 0 := by
  rw [ev, ← testY_mul_flagQ, ← mulVec_mulVec, flagQ_mulVec_flagVec, testY_mulVec_flagSing,
    dotProduct_zero]

/-- The four one-round expectations of the decoded test. -/
theorem ev_decoded :
    ev ((1 - flagQ) * testY) = 338 ∧ ev ((1 - flagQ) * (1 - testY)) = 49 ∧
      ev (flagQ * testY) = 0 ∧ ev (flagQ * (1 - testY)) = 9 := by
  have h1 : (1 - flagQ) * testY = testY - flagQ * testY := by rw [Matrix.sub_mul, Matrix.one_mul]
  have h2 : (1 - flagQ) * (1 - testY) = 1 - testY - (flagQ - flagQ * testY) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
  have h3 : flagQ * (1 - testY) = flagQ - flagQ * testY := by rw [Matrix.mul_sub, Matrix.mul_one]
  refine ⟨?_, ?_, ev_flagQ_testY, ?_⟩
  · rw [h1, ev_sub, ev_testY, ev_flagQ_testY, sub_zero]
  · rw [h2, ev_sub, ev_sub, ev_sub, ev_one, ev_testY, ev_flagQ, ev_flagQ_testY]
    norm_num
  · rw [h3, ev_sub, ev_flagQ, ev_flagQ_testY, sub_zero]

/-- **The decoded test in the attack state**: `338² + 9² = 114325` (unnormalized, out of `396²`). -/
theorem expect_decoded :
    star (prodS flagVec flagVec) ⬝ᵥ (((decAHat * decBHat)ᴴ * (testY ⊗ₖ testY) *
      (decAHat * decBHat)) *ᵥ prodS flagVec flagVec) = 114325 := by
  obtain ⟨h1, h2, h3, h4⟩ := ev_decoded
  rw [decoded_testY_testY]
  simp only [add_mulVec, dotProduct_add, expect_kron, h1, h2, h3, h4]
  norm_num

/-! ### The laboratories of two rounds, regrouped by rounds -/

/-- **Regrouping the two-round laboratories by rounds**: `(((a, e_A), (b, e_B)), r) ↦
(((a₀, e_A), (b₀, r₀)), ((b₁, e_B), (a₁, r₁)))`. Round `0` has `x = a₀` (Alice's output, flagged
by her ancilla `e_A`) and `y = b₀`; round `1` has `x = b₁` (flagged by Bob's ancilla `e_B`) and
`y = a₁`. -/
def labSiteEquiv : Lab (Fin 2) 2 (Fin 2) (Fin 2) ≃ Site × Site where
  toFun g := (((g.1.1.1 0, g.1.1.2), (g.1.2.1 0, g.2 0)),
    ((g.1.2.1 1, g.1.2.2), (g.1.1.1 1, g.2 1)))
  invFun s := (((![s.1.1.1, s.2.2.1], s.1.1.2), (![s.1.2.1, s.2.1.1], s.2.1.2)),
    ![s.1.2.2, s.2.2.2])
  left_inv g := by
    obtain ⟨⟨⟨a, ea⟩, ⟨b, eb⟩⟩, r⟩ := g
    have h : ∀ c : Fin 2 → Fin 2, ![c 0, c 1] = c := fun c => by
      funext i
      fin_cases i <;> rfl
    show (((![a 0, a 1], ea), (![b 0, b 1], eb)), ![r 0, r 1]) = (((a, ea), (b, eb)), r)
    rw [h a, h b, h r]
  right_inv _ := rfl

theorem labSiteEquiv_apply (g : Lab (Fin 2) 2 (Fin 2) (Fin 2)) :
    labSiteEquiv g = (((g.1.1.1 0, g.1.1.2), (g.1.2.1 0, g.2 0)),
      ((g.1.2.1 1, g.1.2.2), (g.1.1.1 1, g.2 1))) := rfl

/-- The test of one round on the site: Alice's `x` output (`false`) or the `y` output (`true`). -/
noncomputable def siteTest : Bool → Matrix Site Site ℂ
  | false => testX
  | true => testY

/-- **The prepare-and-measure test of two rounds in round coordinates**: round `0` tests `x = a₀`
(Alice, `z₀ = false`) or `y = b₀` (Bob); round `1` tests `y = a₁` (Alice, `z₁ = false`) or
`x = b₁` (Bob). -/
theorem liftE_pmCore_eq (z : Fin 2 → Bool) :
    liftE (EA := Fin 2) (EB := Fin 2) (pmCore z) =
      (siteTest (z 0) ⊗ₖ siteTest (!z 1)).submatrix labSiteEquiv labSiteEquiv := by
  ext ⟨⟨⟨a, ea⟩, ⟨b, eb⟩⟩, r⟩ ⟨⟨⟨a', ea'⟩, ⟨b', eb'⟩⟩, r'⟩
  rw [liftE_apply, submatrix_apply, kroneckerMap_apply, pmCore, coreOp_apply, Fin.prod_univ_two]
  simp only [labSiteEquiv_apply]
  cases h0 : z 0 <;> cases h1 : z 1 <;>
    simp only [siteTest, testX, testY, kroneckerMap_apply, Matrix.one_apply, of_apply,
      routePMTest_false_eq_pmPair, routePMTest_true_eq_pmPair, Bool.not_false, Bool.not_true,
      Prod.mk.injEq] <;>
    split_ifs <;> simp_all

/-! ### The decoders on the laboratories -/

/-- Alice's laboratory as `((a₀, e_A), a₁)`. -/
def aliceSplit : (Fin 2 → Fin 2) × Fin 2 ≃ (Fin 2 × Fin 2) × Fin 2 where
  toFun p := ((p.1 0, p.2), p.1 1)
  invFun q := (![q.1.1, q.2], q.1.2)
  left_inv p := by
    obtain ⟨a, e⟩ := p
    have h : ![a 0, a 1] = a := by
      funext i
      fin_cases i <;> rfl
    show (![a 0, a 1], e) = (a, e)
    rw [h]
  right_inv _ := rfl

theorem aliceSplit_apply (p : (Fin 2 → Fin 2) × Fin 2) :
    aliceSplit p = ((p.1 0, p.2), p.1 1) := rfl

/-- Bob's laboratory as `((b₁, e_B), b₀)`. -/
def bobSplit : (Fin 2 → Fin 2) × Fin 2 ≃ (Fin 2 × Fin 2) × Fin 2 where
  toFun p := ((p.1 1, p.2), p.1 0)
  invFun q := (![q.2, q.1.1], q.1.2)
  left_inv p := by
    obtain ⟨b, e⟩ := p
    have h : ![b 0, b 1] = b := by
      funext i
      fin_cases i <;> rfl
    show (![b 0, b 1], e) = (b, e)
    rw [h]
  right_inv _ := rfl

theorem bobSplit_apply (p : (Fin 2 → Fin 2) × Fin 2) :
    bobSplit p = ((p.1 1, p.2), p.1 0) := rfl

/-- **The controlled flip** on `((x, e), y)`: `(1 - P_s) ⊗ 1 + P_s ⊗ iY`, i.e. apply `iY` to `y`
if `(x, e)` is in the singlet. -/
noncomputable def ctrlFlip : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
  (1 - singletProj) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + singletProj ⊗ₖ flipY

theorem ctrlFlip_mul_conjTranspose : ctrlFlip * ctrlFlipᴴ = 1 := by
  have e1 : (1 - singletProj) * (1 - singletProj) = 1 - singletProj := by
    calc (1 - singletProj) * (1 - singletProj) =
          1 - singletProj - singletProj + singletProj * singletProj := by noncomm_ring
      _ = 1 - singletProj := by rw [singletProj_mul_self]; abel
  have e2 : (1 - singletProj) * singletProj = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, singletProj_mul_self, sub_self]
  have e3 : singletProj * (1 - singletProj) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, singletProj_mul_self, sub_self]
  rw [ctrlFlip, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_sub, conjTranspose_one, conjTranspose_one, singletProj_conjTranspose]
  simp only [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    e1, e2, e3, singletProj_mul_self, flipY_mul_conjTranspose, zero_kronecker, add_zero, zero_add]
  rw [← add_kronecker, sub_add_cancel, one_kronecker_one]

/-- **Alice's decoder** for the target string `(true, false)`: `iY` on `a₁` if `(a₀, e_A)` is in
the singlet. -/
noncomputable def decA : Matrix ((Fin 2 → Fin 2) × Fin 2) ((Fin 2 → Fin 2) × Fin 2) ℂ :=
  ctrlFlip.submatrix aliceSplit aliceSplit

/-- **Bob's decoder** for the target string `(true, false)`: `iY` on `b₀` if `(b₁, e_B)` is in
the singlet. -/
noncomputable def decB : Matrix ((Fin 2 → Fin 2) × Fin 2) ((Fin 2 → Fin 2) × Fin 2) ℂ :=
  ctrlFlip.submatrix bobSplit bobSplit

theorem decA_mem : decA ∈ unitaryGroup ((Fin 2 → Fin 2) × Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, decA, conjTranspose_submatrix,
    submatrix_mul_equiv, ctrlFlip_mul_conjTranspose, submatrix_one_equiv]

theorem decB_mem : decB ∈ unitaryGroup ((Fin 2 → Fin 2) × Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, decB, conjTranspose_submatrix,
    submatrix_mul_equiv, ctrlFlip_mul_conjTranspose, submatrix_one_equiv]

theorem aliceOp_decA :
    aliceOp (EB := Fin 2) decA = decAHat.submatrix labSiteEquiv labSiteEquiv := by
  ext ⟨⟨⟨a, ea⟩, ⟨b, eb⟩⟩, r⟩ ⟨⟨⟨a', ea'⟩, ⟨b', eb'⟩⟩, r'⟩
  simp only [aliceOp, decA, ctrlFlip, decAHat, flagQ, siteFlip, kroneckerMap_apply,
    submatrix_apply, labSiteEquiv_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    aliceSplit_apply, Prod.mk.injEq, funext_iff, Fin.forall_fin_two]
  split_ifs <;> simp_all

theorem bobOp_decB :
    bobOp (EA := Fin 2) decB = decBHat.submatrix labSiteEquiv labSiteEquiv := by
  ext ⟨⟨⟨a, ea⟩, ⟨b, eb⟩⟩, r⟩ ⟨⟨⟨a', ea'⟩, ⟨b', eb'⟩⟩, r'⟩
  simp only [bobOp, decB, ctrlFlip, decBHat, flagQ, siteFlip, kroneckerMap_apply,
    submatrix_apply, labSiteEquiv_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    bobSplit_apply, Prod.mk.injEq, funext_iff, Fin.forall_fin_two]
  split_ifs <;> simp_all <;> ring

/-! ### The attack -/

/-- The unnormalized attack state `u ⊗ u` on the laboratories (`‖·‖² = 396²`). -/
noncomputable def flagState : Lab (Fin 2) 2 (Fin 2) (Fin 2) → ℂ :=
  fun g => prodS flagVec flagVec (labSiteEquiv g)

theorem flagState_expect (X : Matrix (Site × Site) (Site × Site) ℂ) :
    star flagState ⬝ᵥ ((X.submatrix labSiteEquiv labSiteEquiv) *ᵥ flagState) =
      star (prodS flagVec flagVec) ⬝ᵥ (X *ᵥ prodS flagVec flagVec) := by
  have h : flagState ∘ labSiteEquiv.symm = prodS flagVec flagVec := by
    funext p
    simp only [flagState, Function.comp_apply, Equiv.apply_symm_apply]
  rw [submatrix_mulVec_equiv, h]
  simp only [dotProduct, Function.comp_apply, Pi.star_apply]
  exact Equiv.sum_comp labSiteEquiv
    (fun p => star (prodS flagVec flagVec p) * (X *ᵥ prodS flagVec flagVec) p)

theorem flagState_norm : star flagState ⬝ᵥ flagState = 156816 := by
  have h := flagState_expect 1
  rw [submatrix_one_equiv, one_mulVec, one_mulVec, star_prodS_dotProduct, flagVec_norm] at h
  rw [h]
  norm_num

/-- The score of a test after a conjugation, on a scaled pure state. -/
theorem effectScore_conj_smul_pureState {ι : Type} [Fintype ι] (K W : Matrix ι ι ℂ) (c : ℝ)
    (ψ : ι → ℂ) :
    effectScore K (W * ((c : ℂ) • pureState ψ) * Wᴴ) =
      c * (star ψ ⬝ᵥ ((Wᴴ * K * W) *ᵥ ψ)).re := by
  have h : trace (K * (W * pureState ψ * Wᴴ)) = trace (Wᴴ * K * W * pureState ψ) := by
    calc trace (K * (W * pureState ψ * Wᴴ)) = trace ((K * W * pureState ψ) * Wᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = trace (Wᴴ * (K * W * pureState ψ)) := Matrix.trace_mul_comm _ _
      _ = trace (Wᴴ * K * W * pureState ψ) := by simp only [Matrix.mul_assoc]
  rw [effectScore, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, h,
    trace_mul_pureState', Complex.re_ofReal_mul]

/-- `true` for the decoded target string `(true, false)`. -/
def IsFlagTarget (z : Fin 2 → Bool) : Prop := z 0 = true ∧ z 1 = false

instance (z : Fin 2 → Bool) : Decidable (IsFlagTarget z) := instDecidableAnd

/-- **The flag attack on two parallel prepare-and-measure rounds.** Each round holds the
four-qubit state `u = flagVec` on (Alice's output and flag ancilla, Bob's output, the referee's
qubit) — in round `1` with the roles of Alice and Bob exchanged — and the decoders are the
identity except for the target string `(true, false)`, where Alice flips `a₁` if `(a₀, e_A)` is a
singlet and Bob flips `b₀` if `(b₁, e_B)` is a singlet. -/
noncomputable def flagStrategy : ParallelStrategy (Fin 2) 2 where
  EA := Fin 2
  EB := Fin 2
  state := (((1 / 156816 : ℝ)) : ℂ) • pureState flagState
  posSemidef := (posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr (by norm_num))
  trace_eq := by
    rw [trace_smul, ← Matrix.one_mul (pureState flagState), trace_mul_pureState', one_mulVec,
      flagState_norm, smul_eq_mul]
    push_cast
    norm_num
  encA z := if IsFlagTarget z then decA else 1
  encB z := if IsFlagTarget z then decB else 1
  encA_unitary z := by
    split_ifs
    · exact decA_mem
    · exact one_mem _
  encB_unitary z := by
    split_ifs
    · exact decB_mem
    · exact one_mem _

/-- The first stage of the flag attack: the identity, except for the decoded target string. -/
noncomputable def flagStage (z : Fin 2 → Bool) :
    Matrix (Lab (Fin 2) 2 (Fin 2) (Fin 2)) (Lab (Fin 2) 2 (Fin 2) (Fin 2)) ℂ :=
  aliceOp (EB := Fin 2) (if IsFlagTarget z then decA else 1) *
    bobOp (EA := Fin 2) (if IsFlagTarget z then decB else 1)

theorem flagStage_of_not {z : Fin 2 → Bool} (hz : ¬ IsFlagTarget z) : flagStage z = 1 := by
  simp only [flagStage, hz, ↓reduceIte, aliceOp, bobOp, one_kronecker_one, Matrix.mul_one]

theorem flagStage_of {z : Fin 2 → Bool} (hz : IsFlagTarget z) :
    flagStage z = (decAHat * decBHat).submatrix labSiteEquiv labSiteEquiv := by
  simp only [flagStage, hz, ↓reduceIte, aliceOp_decA, bobOp_decB, submatrix_mul_equiv]

/-- **The success probability of every target string**: `338²/396² = (169/198)²` for the three
undecoded target strings and `(338² + 9²)/396²` for `(true, false)`. -/
theorem flagStrategy_pmSuccess (z : Fin 2 → Bool) :
    flagStrategy.pmSuccess z = (if IsFlagTarget z then 114325 else 114244) / 156816 := by
  change effectScore (liftE (EA := Fin 2) (EB := Fin 2) (pmCore z))
    (flagStage z * ((((1 / 156816 : ℝ)) : ℂ) • pureState flagState) * (flagStage z)ᴴ) = _
  rw [effectScore_conj_smul_pureState]
  by_cases hz : IsFlagTarget z
  · rw [flagStage_of hz, liftE_pmCore_eq, hz.1, hz.2, conjTranspose_submatrix,
      submatrix_mul_equiv, submatrix_mul_equiv, flagState_expect]
    simp only [siteTest, Bool.not_false, hz, ↓reduceIte]
    rw [expect_decoded]
    norm_num
  · rw [flagStage_of_not hz, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, liftE_pmCore_eq,
      flagState_expect, expect_kron]
    have h : ∀ b, ev (siteTest b) = 338 := fun b => by
      cases b
      · exact ev_testX
      · exact ev_testY
    rw [h, h]
    simp only [hz, ↓reduceIte]
    norm_num

/-- **The value of the flag attack**: `(3·338² + 338² + 9²)/(4·396²) = 457057/627264 ≈ 0.728652`. -/
theorem flagStrategy_pmValue : flagStrategy.pmValue = 457057 / 627264 := by
  rw [ParallelStrategy.pmValue, ← (finTwoArrowEquiv Bool).symm.sum_comp]
  simp only [flagStrategy_pmSuccess, Fintype.sum_prod_type, Fintype.sum_bool, IsFlagTarget,
    finTwoArrowEquiv_symm_apply]
  norm_num

/-- `β² < 457057/627264`: the flag attack beats the product of phase-covariant cloners. -/
theorem beta_sq_lt_flagValue : BB84Game.beta ^ 2 < 457057 / 627264 := by
  have h2 : Real.sqrt 2 < 14144 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2' : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hinv : (Real.sqrt 2)⁻¹ < 7072 / 10000 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    calc (7072 / 10000 : ℝ)⁻¹ < 14142 / 10000 := by norm_num
      _ < Real.sqrt 2 := h2'
  have hb : BB84Game.beta < 8536 / 10000 := by
    rw [BB84Game.beta]
    linarith
  have hb0 : 0 ≤ BB84Game.beta := BB84Game.half_lt_beta.le.trans' (by norm_num)
  calc BB84Game.beta ^ 2 < (8536 / 10000) ^ 2 := by gcongr
    _ < 457057 / 627264 := by norm_num

/-- **The parallel prepare-and-measure value of two rounds exceeds `β²`**: the flag attack passes
both rounds with probability `457057/627264 > β²`, so `ω₂ = β²` (the conjectured value `β^m` at
`m = 2`) is false. -/
theorem beta_sq_lt_flagStrategy_pmValue : BB84Game.beta ^ 2 < flagStrategy.pmValue := by
  rw [flagStrategy_pmValue]
  exact beta_sq_lt_flagValue

/-- **The referee's qubit is maximally mixed in each round**:
`Σ_{x, e, y} u(x, e, y, r) u(x, e, y, r') = 198 δ_{r r'}` (with `‖u‖² = 396`). -/
theorem flagVec_refMarginal (r r' : Fin 2) :
    ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2, star (flagVec (x, (y, r))) * flagVec (x, (y, r')) =
      if r = r' then 198 else 0 := by
  fin_cases r <;> fin_cases r' <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, flagVec, map_ofNat] <;> norm_num

/-- **The `β^m` conjecture fails at `m = 2`**: not every strategy for two parallel
prepare-and-measure rounds passes with probability at most `β²`. -/
theorem not_forall_pmValue_le_beta_sq :
    ¬ ∀ S : ParallelStrategy (Fin 2) 2, S.pmValue ≤ BB84Game.beta ^ 2 := fun h =>
  (h flagStrategy).not_gt beta_sq_lt_flagStrategy_pmValue

/-- **The two-round bracket**: `β² < 457057/627264 ≤ ω₂ ≤ ((1 + β)/2)²`. -/
theorem parallelPMValue_two_bracket :
    (∀ S : ParallelStrategy (Fin 2) 2, S.pmValue ≤ ((1 + BB84Game.beta) / 2) ^ 2) ∧
      (∃ S : ParallelStrategy (Fin 2) 2, S.pmValue = 457057 / 627264) ∧
      BB84Game.beta ^ 2 < 457057 / 627264 :=
  ⟨fun S => S.pmValue_le, ⟨flagStrategy, flagStrategy_pmValue⟩, beta_sq_lt_flagValue⟩

end NLQC.Core.CloningGame.PMFlag
