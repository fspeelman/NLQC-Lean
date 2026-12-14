module

public import NLQC.Core.Protocols.DoubleGroupProtocol
public import NLQC.Core.Channels.ChoiValues
public import NLQC.Core.Unitaries.Cartan
public import NLQC.Core.Protocols.PhysicalQubits

@[expose] public section

/-!
# Yu–Griffiths–Cohen, Example 5(c): a fast two-ebit protocol
-/

namespace NLQC.Papers.YuGriffithsCohen

open Matrix Complex NLQC NLQC.Core
open scoped Kronecker

/-- The group `G = C₂ × C₂`; `(a, b)` labels `X^a Z^b`. -/
abbrev G := Fin 2 × Fin 2

/-- `ζ = e^{iπ/4}`. -/
noncomputable def zeta : ℂ := Complex.exp (↑(Real.pi / 4) * I)

theorem zeta_eq : zeta = (Real.cos (Real.pi / 4) : ℂ) + (Real.sin (Real.pi / 4) : ℂ) * I := by
  rw [zeta, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem zeta_sq : zeta ^ 2 = I := by
  rw [zeta, ← Complex.exp_nat_mul]
  have : ((2 : ℕ) : ℂ) * (↑(Real.pi / 4) * I) = ↑(Real.pi / 2) * I := by push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

theorem zeta_ne_zero : zeta ≠ 0 := Complex.exp_ne_zero _

theorem zeta_pow_five : zeta ^ 5 = -zeta := by
  have h := zeta_sq
  calc zeta ^ 5 = (zeta ^ 2) ^ 2 * zeta := by ring
    _ = -zeta := by rw [h, I_sq]; ring

/-- The operators `X^a Z^b`. -/
def pauliOp (f : G) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1, pauliZ], ![pauliX, pauliX * pauliZ]] f.1 f.2

/-- The coefficients `c = (c(I), c(X), c(Z), c(XZ)) = (1, 1, ζ, ζ⁵)/2`. -/
noncomputable def coeff (f : G) : ℂ := ![![1, zeta], ![1, zeta ^ 5]] f.1 f.2 / 2

/-- **[YGC, Example 5(c)]** `𝒰 = (I ⊗ I + X ⊗ X + ζ Z ⊗ Z + ζ⁵ XZ ⊗ XZ)/2`. -/
noncomputable def exampleFiveC : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ f, coeff f • (pauliOp f ⊗ₖ pauliOp f)

/-! ## The operators form a projective representation with signs `±1` -/

/-- The sign in `X^a Z^b X^c Z^d = (-1)^{bc} X^{a+c} Z^{b+d}`. -/
def opSign (g f : G) : ℂ := if g.2 = 1 ∧ f.1 = 1 then -1 else 1

theorem pauliOp_mul (g f : G) : pauliOp g * pauliOp f = opSign g f • pauliOp (g + f) := by
  obtain ⟨a, b⟩ := g
  obtain ⟨c, d⟩ := f
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliOp, opSign, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem opSign_mul_self (g f : G) : opSign g f * opSign g f = 1 := by
  unfold opSign; split_ifs <;> norm_num

theorem pauliOp_kronecker_mul (g f : G) :
    (pauliOp g ⊗ₖ pauliOp g) * (pauliOp f ⊗ₖ pauliOp f) =
      (fun _ _ => (1 : ℂ)) g f • (pauliOp (g + f) ⊗ₖ pauliOp (g + f)) := by
  rw [← mul_kronecker_mul, pauliOp_mul, smul_kronecker, kronecker_smul, smul_smul,
    opSign_mul_self]

theorem pauliOp_mem_unitaryGroup (f : G) : pauliOp f ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  obtain ⟨a, b⟩ := f
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliOp, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-! ## The two measurement bases -/

/-- The characters of `H = C₄` on `G`: `r_l(a, b) = (-1)^{la} (-i)^{lb}`. -/
noncomputable def chr (l : Fin 4) (h : G) : ℂ := (-1) ^ (l.val * h.1.val) * (-I) ^ (l.val * h.2.val)

/-- `σ : G → Fin 4`, with `c(m + h) = 2 c(m) c(h) r_{σ(m)}(h)`. -/
def sigma (m : G) : Fin 4 := ![![0, 1], ![2, 3]] m.1 m.2

/-- The inverse of `sigma`. -/
def sigmaInv (k : Fin 4) : G := ![(0, 0), (0, 1), (1, 0), (1, 1)] k

theorem sigma_sigmaInv (k : Fin 4) : sigma (sigmaInv k) = k := by
  fin_cases k <;> rfl

theorem chr_mul (k k' : Fin 4) (h : G) : chr k h * chr k' h = chr (k + k') h := by
  obtain ⟨a, b⟩ := h
  fin_cases k <;> fin_cases k' <;> fin_cases a <;> fin_cases b <;> simp [chr] <;> ring_nf <;>
    simp [I_sq, I_pow_four]

theorem coeff_add (m h : G) : coeff (m + h) = 2 * coeff m * coeff h * chr (sigma m) h := by
  have h2 := zeta_sq
  have h5 := zeta_pow_five
  obtain ⟨a, b⟩ := m
  obtain ⟨c, d⟩ := h
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [coeff, chr, sigma, h5] <;> ring_nf <;> simp [h2] <;> ring_nf

theorem coeff_ne_zero (g : G) : coeff g ≠ 0 := by
  have := zeta_ne_zero
  obtain ⟨a, b⟩ := g
  fin_cases a <;> fin_cases b <;> simp [coeff, zeta_pow_five, this]

theorem sub_eq_add' (h g : G) : h - g = h + g := by
  obtain ⟨a, b⟩ := h
  obtain ⟨c, d⟩ := g
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

/-- Alice's readout `T_{lh} = r_l(h)/2`. -/
noncomputable def alice : Matrix (Fin 4) G ℂ := of fun l h => chr l h / 2

/-- Bob's readout `C_{mh} = c(m + h)` ([YGC] `eqn13`). -/
noncomputable def bob : Matrix G G ℂ := of fun m h => coeff (m + h)

theorem alice_conjTranspose_mul_self : aliceᴴ * alice = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [alice, chr, Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;>
    simp [I_sq] <;> norm_num

theorem normSq_zeta : (starRingEnd ℂ) zeta * zeta = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, zeta, Complex.norm_exp_ofReal_mul_I]
  simp

theorem bob_conjTranspose_mul_self : bobᴴ * bob = 1 := by
  have hz := normSq_zeta
  have h5 := zeta_pow_five
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [bob, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [coeff, h5] <;>
    first | ring1 | linear_combination hz / 2 | linear_combination -hz / 2

/-- The outcome-dependent byproduct label `g(l, m) = σ⁻¹(l + σ(m))`. -/
def byLabel (l : Fin 4) (m : G) : G := sigmaInv (l + sigma m)

/-- **The fast condition** for Example 5(c). -/
theorem fastCondition (l : Fin 4) (m : G) (h : G) :
    alice l h * bob m h =
      (coeff m / (2 * coeff (byLabel l m))) *
        ((fun _ _ => (1 : ℂ)) (byLabel l m) (h - byLabel l m) * coeff (h - byLabel l m)) := by
  have hg := coeff_ne_zero (byLabel l m)
  have hs : sigma (byLabel l m) = l + sigma m := sigma_sigmaInv _
  have e1 : alice l h * bob m h = coeff m * coeff h * chr (l + sigma m) h := by
    simp only [alice, bob, of_apply]
    rw [coeff_add, ← chr_mul]
    ring
  have e2 : coeff (h - byLabel l m) =
      2 * coeff (byLabel l m) * coeff h * chr (l + sigma m) h := by
    rw [sub_eq_add', add_comm, coeff_add, hs]
  rw [e1, e2]
  field_simp

/-! ## Cartan coordinates `(π/4, π/4, π/8)` -/

section Cartan

local notation "H" => hadamardGate

theorem hadamard_one_hadamard : H * 1 * H = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamardGate, Matrix.mul_apply, Fin.sum_univ_two, invSqrtTwo_sq]
  norm_num

theorem hadamard_pauliX_hadamard : H * pauliX * H = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamardGate, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, invSqrtTwo_sq] <;>
    norm_num

theorem hadamard_pauliY_hadamard : H * pauliY * H = (-1 : ℂ) • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamardGate, pauliY, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | linear_combination (2 * I) * invSqrtTwo_sq
    | linear_combination (-2 * I) * invSqrtTwo_sq

theorem hadamard_pauliZ_hadamard : H * pauliZ * H = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamardGate, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, invSqrtTwo_sq] <;>
    norm_num

theorem pauliX_mul_pauliZ : pauliX * pauliZ = (-I) • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Pauli form `𝒰 = (I ⊗ I + X ⊗ X + ζ Z ⊗ Z + ζ Y ⊗ Y)/2`. -/
theorem exampleFiveC_eq_pauli :
    exampleFiveC = (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1) +
      (1 / 2 : ℂ) • (pauliX ⊗ₖ pauliX) + (zeta / 2) • (pauliZ ⊗ₖ pauliZ) +
        (zeta / 2) • (pauliY ⊗ₖ pauliY) := by
  rw [exampleFiveC, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [coeff, pauliOp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, pauliX_mul_pauliZ, smul_kronecker, kronecker_smul, smul_smul,
    zeta_pow_five]
  have : (-zeta / 2) * (-I * -I) = zeta / 2 := by
    linear_combination (-zeta / 2) * I_sq
  rw [this]
  abel

/-- The phase `e^{-iπ/8}`. -/
noncomputable def phase : ℂ := Complex.exp (↑(-(Real.pi / 8)) * I)

theorem conj_kronecker_hadamard (w c : ℂ) (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    ((w • H) ⊗ₖ H) * (c • (σ ⊗ₖ σ)) * (H ⊗ₖ H) = (w * c) • ((H * σ * H) ⊗ₖ (H * σ * H)) := by
  rw [smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, smul_smul, mul_comm c w]

theorem phase_mul_cartanCoeff (k : Fin 4) :
    phase * cartanCoeff (Real.pi / 4) (Real.pi / 4) (Real.pi / 8) k =
      ![1 / 2, zeta / 2, zeta / 2, 1 / 2] k := by
  have hs4 : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hcp : (Real.cos (Real.pi / 4) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have h1 : (Real.cos (Real.pi / 8) : ℂ) ^ 2 + (Real.sin (Real.pi / 8) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi / 8)
  have h2 : 2 * (Real.sin (Real.pi / 8) : ℂ) * Real.cos (Real.pi / 8) =
      Real.cos (Real.pi / 4) := by
    have := Real.sin_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, hs4] at this
    exact_mod_cast this.symm
  have h3 : (Real.cos (Real.pi / 8) : ℂ) ^ 2 - (Real.sin (Real.pi / 8) : ℂ) ^ 2 =
      Real.cos (Real.pi / 4) := by
    have := Real.cos_two_mul' (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at this
    exact_mod_cast this.symm
  rw [phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, zeta_eq, hs4]
  simp only [cartanCoeff, hs4]
  generalize Real.cos (Real.pi / 4) = cp at *
  generalize Real.cos (Real.pi / 8) = c8 at *
  generalize Real.sin (Real.pi / 8) = s8 at *
  fin_cases k <;> simp
  · linear_combination (cp : ℂ) ^ 2 * h1 + hcp - (cp : ℂ) ^ 2 * (s8 : ℂ) ^ 2 * I_sq
  · linear_combination (cp : ℂ) ^ 2 * h2 + I * (cp : ℂ) ^ 2 * h3 + (cp + cp * I) * hcp -
      (cp : ℂ) ^ 2 * c8 * s8 * I_sq
  · linear_combination (cp : ℂ) ^ 2 * h2 + I * (cp : ℂ) ^ 2 * h3 + (cp + cp * I) * hcp -
      (cp : ℂ) ^ 2 * c8 * s8 * I_sq
  · linear_combination (cp : ℂ) ^ 2 * h1 + hcp - (cp : ℂ) ^ 2 * (s8 : ℂ) ^ 2 * I_sq

/-- **Cartan coordinates of Example 5(c)**:
`𝒰 = (e^{-iπ/8} H ⊗ H) U(π/4, π/4, π/8) (H ⊗ H)`. -/
theorem exampleFiveC_eq_cartan :
    exampleFiveC = ((phase • H) ⊗ₖ H) * cartanCore (Real.pi / 4) (Real.pi / 4) (Real.pi / 8) *
      (H ⊗ₖ H) := by
  rw [cartanCore_eq_sum, Matrix.mul_sum, Matrix.sum_mul, Fin.sum_univ_four]
  simp only [conj_kronecker_hadamard, phase_mul_cartanCoeff]
  simp only [pauliFam, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, hadamard_one_hadamard, hadamard_pauliX_hadamard,
    Matrix.head_cons, Matrix.tail_cons, hadamard_pauliY_hadamard, hadamard_pauliZ_hadamard,
    smul_kronecker, kronecker_smul, smul_smul, exampleFiveC_eq_pauli]
  norm_num
  abel

end Cartan

/-- **[YGC, Example 5(c)], upper bound**: given unitarity, an exact LOSCC protocol with two
Bell pairs (Schmidt rank `4`). -/
theorem hasExactLOSCC_exampleFiveC_of_mem (hU : exampleFiveC ∈ unitaryGroup (Fin 2 × Fin 2) ℂ) :
    HasExactLOSCC exampleFiveC 4 :=
  hasExactLOSCC_doubleGroup pauliOp pauliOp pauliOp_mem_unitaryGroup pauliOp_mem_unitaryGroup
    alice bob alice_conjTranspose_mul_self bob_conjTranspose_mul_self _ coeff
    pauliOp_kronecker_mul byLabel _ fastCondition hU

theorem phase_mem_unitaryGroup : phase • hadamardGate ∈ unitaryGroup (Fin 2) ℂ := by
  have h : star phase * phase = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, phase,
      Complex.norm_exp_ofReal_mul_I]
    simp
  rw [mem_unitaryGroup_iff', star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mem_unitaryGroup_iff'.mp hadamardGate_mem_unitaryGroup, h, one_smul]

theorem exampleFiveC_mem_unitaryGroup : exampleFiveC ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [exampleFiveC_eq_cartan]
  exact mul_mem (mul_mem (kronecker_mem_unitaryGroup phase_mem_unitaryGroup
    hadamardGate_mem_unitaryGroup) (cartanCore_mem_unitaryGroup _ _ _))
    (kronecker_mem_unitaryGroup hadamardGate_mem_unitaryGroup hadamardGate_mem_unitaryGroup)

/-- **[YGC, Example 5(c)]**: an exact LOSCC protocol with two Bell pairs (Schmidt rank `4`),
one simultaneous classical exchange. -/
theorem hasExactLOSCC_exampleFiveC : HasExactLOSCC exampleFiveC 4 :=
  hasExactLOSCC_exampleFiveC_of_mem exampleFiveC_mem_unitaryGroup

/-- Example 5(c) has Choi entropy `2` (`U(π/4, π/4, c)` has Choi entropy `2` for every `c`). -/
theorem choiEntropy_exampleFiveC : choiEntropy exampleFiveC = 2 := by
  rw [exampleFiveC_eq_cartan, choiEntropy_local _ phase_mem_unitaryGroup
    hadamardGate_mem_unitaryGroup hadamardGate_mem_unitaryGroup hadamardGate_mem_unitaryGroup,
    choiEntropy_cartanCore_quarter_quarter]

/-- **The cost of the protocol**: Schmidt rank `4` and entropy `2` (exact), and two physical
resource qubits in each laboratory, four in total. -/
theorem exampleFiveC_cost :
    HasApproxLOSCCS exampleFiveC 4 0 2 ∧ HasApproxLOSCCPhys exampleFiveC 2 2 0 2 := by
  have h := hasExactLOSCC_exampleFiveC.toEntropy
  have h4 : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [h4] at h
  refine ⟨h, ?_⟩
  have h' : HasApproxLOSCCS exampleFiveC (2 ^ 2) 0 2 := h
  exact h'.toPhys_two_pow

end NLQC.Papers.YuGriffithsCohen
