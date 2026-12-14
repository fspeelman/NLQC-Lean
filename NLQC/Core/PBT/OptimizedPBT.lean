module

public import NLQC.Core.PBT.PortGram
public import NLQC.Math.YoungRowsPartition

@[expose] public section

/-!
# The covariant optimized port-based teleportation protocol
-/

namespace NLQC.RepTheory

open Matrix NLQC.Math NLQC.Core.PortBased Equiv NLQC ClassicalCommunication
open scoped Kronecker ComplexOrder MatrixOrder

variable {α : Type} [Fintype α] [DecidableEq α] {m : ℕ}

set_option hygiene false in
/-- `ρ σ`: the factor permutation `σ` on hole words. -/
local notation "ρ" => factorPermMat (α := Option α)

set_option hygiene false in
/-- `ι₀`: the rest of port `0`. -/
local notation "ι₀" => holeEmbed (α := α) (m := m)

set_option hygiene false in
/-- `π τ`: the factor permutation `τ` on `Fin n → α`. -/
local notation "π" => factorPermMat (α := α)

/-! ### Port sectors -/

/-- The projection `Πᵢ = π(0 i) ι₀ ι₀† π(0 i)` onto the hole words with the hole at port `i`. -/
noncomputable def holeSector (i : Fin (m + 1)) : Matrix (HoleWord α m) (HoleWord α m) ℂ :=
  ρ (swap 0 i) * ι₀ * ι₀ᴴ * ρ (swap 0 i)

theorem sum_holeSector : ∑ i, holeSector (α := α) (m := m) i = holeInd 1 := by
  simp only [holeSector, holeInd, Matrix.mul_one]

theorem holeSector_eq (i : Fin (m + 1)) :
    holeSector (α := α) (m := m) i = (ρ (swap 0 i) * ι₀) * (ρ (swap 0 i) * ι₀)ᴴ := by
  rw [holeSector, conjTranspose_mul, conjTranspose_factorPermMat_swap]
  simp only [Matrix.mul_assoc]

theorem isometry_swap_holeEmbed (i : Fin (m + 1)) :
    (ρ (swap 0 i) * ι₀)ᴴ * (ρ (swap 0 i) * ι₀) = 1 := by
  rw [conjTranspose_mul, conjTranspose_factorPermMat_swap, Matrix.mul_assoc, ← Matrix.mul_assoc
    (ρ (swap 0 i)), factorPermMat_swap_mul_self, Matrix.one_mul, holeEmbed_conjTranspose_mul_self]

/-! ### The frame `L = J Z` and its effects -/

/-- `Z = ∑_{λ,μ} z_{λμ} R_{λμ}`. -/
noncomputable def gramWeightOp (z : (m + 1).Partition → m.Partition → ℝ) :
    Matrix (HoleWord α m) (HoleWord α m) ℂ :=
  ∑ lam, ∑ mu, ((z lam mu : ℝ) : ℂ) • gramBlock lam mu

/-- The frame `L = J Z`. -/
noncomputable def pbtFrame (z : (m + 1).Partition → m.Partition → ℝ) :
    Matrix (Alice α (m + 1)) (HoleWord α m) ℂ :=
  portEmbed * gramWeightOp z

/-- **The effects**: `Eᵢ = L Πᵢ L† + δ_{i0} (𝟙 - L L†)`. -/
noncomputable def optPOVM (z : (m + 1).Partition → m.Partition → ℝ) (i : Fin (m + 1)) :
    Matrix (Alice α (m + 1)) (Alice α (m + 1)) ℂ :=
  pbtFrame z * holeSector i * (pbtFrame z)ᴴ +
    if i = 0 then 1 - pbtFrame z * (pbtFrame z)ᴴ else 0

theorem isHermitian_gramWeightOp (z : (m + 1).Partition → m.Partition → ℝ) :
    (gramWeightOp (α := α) z).IsHermitian := by
  rw [IsHermitian, gramWeightOp, conjTranspose_sum]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun mu _ => ?_
  rw [conjTranspose_smul, (isHermitian_gramBlock lam mu).eq, Complex.star_def,
    Complex.conj_ofReal]

theorem gramBlock_mul_gramWeightOp (z : (m + 1).Partition → m.Partition → ℝ)
    (lam : (m + 1).Partition) (mu : m.Partition) :
    gramBlock (α := α) lam mu * gramWeightOp z = ((z lam mu : ℝ) : ℂ) • gramBlock lam mu := by
  rw [gramWeightOp, Matrix.mul_sum]
  simp only [Matrix.mul_sum, Matrix.mul_smul, gramBlock_mul, smul_ite, smul_zero]
  rw [Finset.sum_eq_single lam, Finset.sum_eq_single mu]
  · simp
  · intro mu' _ h
    simp [Ne.symm h]
  · simp
  · intro lam' _ h
    simp [Ne.symm h]
  · simp

theorem gramBlock_mul_portGram (lam : (m + 1).Partition) (mu : m.Partition) :
    gramBlock (α := α) lam mu * portGram =
      gramEigen (Fintype.card α) lam mu • gramBlock lam mu := by
  have h := congrArg conjTranspose (portGram_mul_gramBlock (α := α) lam mu)
  have hG : (portGram (α := α) (m := m))ᴴ = portGram := by
    rw [portGram, conjTranspose_mul, conjTranspose_conjTranspose]
  have hg : star (gramEigen (Fintype.card α) lam mu) = gramEigen (Fintype.card α) lam mu := by
    simp [gramEigen]
  simp only [conjTranspose_mul, hG, conjTranspose_smul, hg, (isHermitian_gramBlock lam mu).eq] at h
  exact h

/-- `L† L = Z G Z = ∑ z_{λμ}² g_{λμ} R_{λμ}`. -/
theorem frame_conjTranspose_mul_self (z : (m + 1).Partition → m.Partition → ℝ) :
    (pbtFrame (α := α) z)ᴴ * pbtFrame z = ∑ lam, ∑ mu,
      (((z lam mu : ℝ) : ℂ) ^ 2 * gramEigen (Fintype.card α) lam mu) • gramBlock lam mu := by
  rw [pbtFrame, conjTranspose_mul, (isHermitian_gramWeightOp z).eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (portEmbed (α := α))ᴴ, ← portGram]
  nth_rewrite 1 [gramWeightOp]
  simp only [Matrix.sum_mul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun mu _ => ?_
  rw [← Matrix.mul_assoc, gramBlock_mul_portGram, Matrix.smul_mul, gramBlock_mul_gramWeightOp,
    smul_smul, smul_smul]
  congr 1
  ring

/-- If every block weight `t_{λμ} = z_{λμ}² g_{λμ}` is `0` or `1`, then `L†L` is idempotent. -/
theorem frame_conjTranspose_mul_self_idem {z : (m + 1).Partition → m.Partition → ℝ}
    (hz : ∀ lam mu, (((z lam mu : ℝ) : ℂ) ^ 2 * gramEigen (Fintype.card α) lam mu) *
      (((z lam mu : ℝ) : ℂ) ^ 2 * gramEigen (Fintype.card α) lam mu) =
        ((z lam mu : ℝ) : ℂ) ^ 2 * gramEigen (Fintype.card α) lam mu) :
    (pbtFrame (α := α) z)ᴴ * pbtFrame z * ((pbtFrame (α := α) z)ᴴ * pbtFrame z) =
      (pbtFrame (α := α) z)ᴴ * pbtFrame z := by
  rw [frame_conjTranspose_mul_self]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, gramBlock_mul,
    smul_ite, smul_zero]
  refine Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun mu _ => ?_
  rw [Finset.sum_eq_single lam, Finset.sum_eq_single mu]
  · simp only [and_self, ↓reduceIte]
    rw [smul_smul, hz]
  · intro mu' _ h
    simp [h]
  · simp
  · intro lam' _ h
    rw [Finset.sum_eq_zero]
    intro mu' _
    simp [h]
  · simp

/-- **The frame is a partial isometry**: `L L†` is a projection. -/
theorem frame_mul_conjTranspose_idem {z : (m + 1).Partition → m.Partition → ℝ}
    (hP : (pbtFrame (α := α) z)ᴴ * pbtFrame z * ((pbtFrame (α := α) z)ᴴ * pbtFrame z) =
      (pbtFrame (α := α) z)ᴴ * pbtFrame z) :
    pbtFrame (α := α) z * (pbtFrame z)ᴴ * (pbtFrame z * (pbtFrame z)ᴴ) =
      pbtFrame (α := α) z * (pbtFrame z)ᴴ := by
  set L := pbtFrame (α := α) z
  set P := Lᴴ * L
  have hLP : L * P = L := by
    have h0 : (L - L * P)ᴴ * (L - L * P) = 0 := by
      have hPh : Pᴴ = P := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      have e1 : Lᴴ * (L * P) = P * P := (Matrix.mul_assoc _ _ _).symm
      have e2 : P * Lᴴ * L = P * P := Matrix.mul_assoc _ _ _
      have e3 : P * Lᴴ * (L * P) = P * P * P := by
        rw [← Matrix.mul_assoc, e2]
      rw [conjTranspose_sub, conjTranspose_mul, hPh]
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      rw [e1, e2, e3, hP, hP]
      abel
    exact (sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp h0)).symm
  calc L * Lᴴ * (L * Lᴴ) = L * P * Lᴴ := by simp only [Matrix.mul_assoc, P]
    _ = L * Lᴴ := by rw [hLP]

theorem posSemidef_one_sub_of_idem {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℂ}
    (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) : (1 - Q).PosSemidef := by
  have h : (1 - Q) = (1 - Q)ᴴ * (1 - Q) := by
    rw [conjTranspose_sub, conjTranspose_one, hQ.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQQ]
    abel
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

theorem gramWeightOp_mul_holeInd_one (z : (m + 1).Partition → m.Partition → ℝ) :
    gramWeightOp (α := α) z * holeInd 1 = gramWeightOp z := by
  rw [gramWeightOp, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun mu _ => ?_
  rw [Matrix.smul_mul, gramBlock, Matrix.mul_assoc, holeInd_mul, Matrix.mul_one]

section POVM

variable {z : (m + 1).Partition → m.Partition → ℝ}
  (hz : ∀ lam mu, (((z lam mu : ℝ) : ℂ) ^ 2 * gramEigen (Fintype.card α) lam mu) *
      (((z lam mu : ℝ) : ℂ) ^ 2 * gramEigen (Fintype.card α) lam mu) =
        ((z lam mu : ℝ) : ℂ) ^ 2 * gramEigen (Fintype.card α) lam mu)
include hz

/-- **The effects are positive.** -/
theorem posSemidef_optPOVM (i : Fin (m + 1)) : (optPOVM (α := α) z i).PosSemidef := by
  have h1 : (pbtFrame (α := α) z * holeSector i * (pbtFrame z)ᴴ).PosSemidef := by
    rw [holeSector_eq, show pbtFrame (α := α) z * ((ρ (swap 0 i) * ι₀) * (ρ (swap 0 i) * ι₀)ᴴ) *
        (pbtFrame z)ᴴ = (pbtFrame z * (ρ (swap 0 i) * ι₀)) * (pbtFrame z * (ρ (swap 0 i) * ι₀))ᴴ
      by simp only [conjTranspose_mul, Matrix.mul_assoc]]
    exact posSemidef_self_mul_conjTranspose _
  have h2 : ((1 : Matrix (Alice α (m + 1)) (Alice α (m + 1)) ℂ) -
      pbtFrame (α := α) z * (pbtFrame z)ᴴ).PosSemidef := by
    refine posSemidef_one_sub_of_idem ?_ (frame_mul_conjTranspose_idem
      (frame_conjTranspose_mul_self_idem hz))
    exact (posSemidef_self_mul_conjTranspose _).isHermitian
  unfold optPOVM
  split_ifs
  · exact h1.add h2
  · simpa using h1

omit hz in
/-- **The effects sum to the identity** (kernel completion included). -/
theorem sum_optPOVM : ∑ i, optPOVM (α := α) z i = 1 := by
  have hL : pbtFrame (α := α) z * holeInd 1 = pbtFrame z := by
    rw [pbtFrame, Matrix.mul_assoc, gramWeightOp_mul_holeInd_one]
  simp only [optPOVM, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_holeSector, hL]
  abel

end POVM

/-! ### The signals in the hole picture -/

omit [Fintype α] [DecidableEq α] in
theorem tail_comp_swap_eq_iff (i : Fin (m + 1)) (b b' : Fin (m + 1) → α) :
    Fin.tail (fun k => b (swap 0 i k)) = Fin.tail (fun k => b' (swap 0 i k)) ↔
      rest i b = rest i b' := by
  constructor
  · intro h
    funext ⟨l, hl⟩
    have hk : swap 0 i l ≠ 0 := by
      intro h0
      exact hl ((swap_apply_eq_iff.mp h0).trans (swap_apply_left 0 i))
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hk
    have := congrFun h j
    simp only [Fin.tail, hj, swap_apply_self] at this
    exact this
  · intro h
    funext j
    have hne : swap 0 i j.succ ≠ i := by
      intro h0
      exact Fin.succ_ne_zero j ((swap_apply_eq_iff.mp h0).trans (swap_apply_right 0 i))
    exact congrFun h ⟨swap 0 i j.succ, hne⟩

/-- **The signals are the port sectors seen through `J`**: `ηᵢ = d^{-N} J Πᵢ J†`. -/
theorem signal_eq_portEmbed (i : Fin (m + 1)) :
    signal (α := α) i = ((Fintype.card α : ℂ) ^ (m + 1))⁻¹ •
      (portEmbed * holeSector i * (portEmbed (α := α))ᴴ) := by
  have hX := portEmbed_mul_swap_mul_holeEmbed (α := α) (m := m) i
  rw [holeSector_eq, ← Matrix.mul_assoc, hX, Matrix.mul_assoc, ← conjTranspose_mul, hX]
  ext p q
  rw [signal_apply, Matrix.smul_apply, Matrix.mul_apply]
  simp only [conjTranspose_apply, one_kronecker_mul_apply, portEmbedHead, of_apply, smul_eq_mul]
  have hc (b : Fin (m + 1) → α) (c : α) (w : Fin m → α) :
      (fun k => b (swap 0 i k)) = Fin.cons c w ↔
        (b i = c ∧ Fin.tail (fun k => b (swap 0 i k)) = w) := by
    rw [fun_succ_eq_iff]
    simp
  simp only [hc]
  rw [Finset.sum_eq_single (Fin.tail fun k => p.2 (swap 0 i k))]
  · have e := tail_comp_swap_eq_iff i q.2 p.2
    simp only [e]
    by_cases h1 : p.2 i = p.1 <;> by_cases h2 : q.2 i = q.1 <;>
      by_cases h3 : rest i p.2 = rest i q.2 <;>
      simp [h1, h2, h3, eq_comm (a := rest i q.2)]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

/-! ### The fidelity of the frame measurement -/

/-- `O_c = ∑_λ c_λ P_λ` on Alice's ports. -/
noncomputable def isoComb (c : (m + 1).Partition → ℝ) :
    Matrix (Fin (m + 1) → α) (Fin (m + 1) → α) ℂ :=
  ∑ lam, ((c lam : ℝ) : ℂ) • isotypicProj α lam

/-- `O_c` on hole words: `∑_λ c_λ P_λ^{(Option α)}`. -/
noncomputable def holeIsoComb (c : (m + 1).Partition → ℝ) :
    Matrix (HoleWord α m) (HoleWord α m) ℂ :=
  ∑ lam, ((c lam : ℝ) : ℂ) • isotypicProj (Option α) lam

theorem portEmbed_mul_holeIsoComb (c : (m + 1).Partition → ℝ) :
    portEmbed (α := α) (m := m) * holeIsoComb c =
      ((1 : Matrix α α ℂ) ⊗ₖ isoComb c) * portEmbed := by
  rw [holeIsoComb, isoComb, one_kronecker_sum_smul, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, portEmbed_mul_isotypicProj]

theorem gramBlock_mul_isotypicProj (lam lam' : (m + 1).Partition) (mu : m.Partition) :
    gramBlock (α := α) lam mu * isotypicProj (Option α) lam' =
      if lam = lam' then gramBlock lam mu else 0 := by
  rw [gramBlock, Matrix.mul_assoc, ← isotypicProj_mul_holeInd_comm, ← Matrix.mul_assoc,
    isotypicProj_mul]
  split_ifs <;> simp

/-- The core `X = Z G O_c = L† J O_c` of the fidelity. -/
noncomputable def frameCore (z : (m + 1).Partition → m.Partition → ℝ)
    (c : (m + 1).Partition → ℝ) : Matrix (HoleWord α m) (HoleWord α m) ℂ :=
  gramWeightOp z * portGram * holeIsoComb c

theorem frameCore_eq_sum (z : (m + 1).Partition → m.Partition → ℝ)
    (c : (m + 1).Partition → ℝ) :
    frameCore (α := α) z c = ∑ lam, ∑ mu,
      (((z lam mu : ℝ) : ℂ) * gramEigen (Fintype.card α) lam mu * ((c lam : ℝ) : ℂ)) •
        gramBlock lam mu := by
  rw [frameCore, gramWeightOp, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun mu _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, gramBlock_mul_portGram, Matrix.smul_mul, holeIsoComb,
    Matrix.mul_sum]
  simp only [Matrix.mul_smul, gramBlock_mul_isotypicProj, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_smul]
  rw [mul_assoc]

theorem factorPermMat_mul_frameCore (z : (m + 1).Partition → m.Partition → ℝ)
    (c : (m + 1).Partition → ℝ) (σ : Perm (Fin (m + 1))) :
    ρ σ * frameCore (α := α) z c = frameCore z c * ρ σ := by
  rw [frameCore_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun mu _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, factorPermMat_mul_gramBlock]

open scoped Classical in
/-- The coefficient of `P_μ` in `ι₀† R_{λμ} ι₀`. -/
noncomputable def rimCoeff (lam : (m + 1).Partition) (mu : m.Partition) : ℚ :=
  if (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition mu) then
    (spechtDim lam : ℚ) / ((m + 1) * spechtDim mu) else 0

/-- **The core seen from the rest of a port**: `ι₀† X ι₀ = ∑_μ β_μ P_μ`. -/
theorem holeEmbed_conj_frameCore (z : (m + 1).Partition → m.Partition → ℝ)
    (c : (m + 1).Partition → ℝ) :
    ι₀ᴴ * frameCore (α := α) z c * ι₀ = ∑ mu : m.Partition,
      (∑ lam, ((z lam mu : ℝ) : ℂ) * gramEigen (Fintype.card α) lam mu * ((c lam : ℝ) : ℂ) *
        (rimCoeff lam mu : ℂ)) • isotypicProj α mu := by
  rw [frameCore_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    holeEmbed_conj_gramBlock, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  rfl

/-- `tr (W W†) = ∑_μ |β_μ|² f^μ m_μ` for `W = ∑_μ β_μ P_μ`. -/
theorem re_trace_sum_smul_isotypicProj_mul_conjTranspose (β : m.Partition → ℂ) :
    (trace ((∑ mu, β mu • isotypicProj α mu) * (∑ mu, β mu • isotypicProj α mu)ᴴ)).re =
      ∑ mu, Complex.normSq (β mu) * (spechtDim mu * weylDim (Fintype.card α) mu : ℕ) := by
  have hW : (∑ mu, β mu • isotypicProj α mu) * (∑ mu, β mu • isotypicProj α mu)ᴴ =
      ∑ mu, (β mu * star (β mu)) • isotypicProj α mu := by
    rw [conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun mu _ => ?_
    rw [Matrix.mul_sum]
    simp only [conjTranspose_smul, (isHermitian_isotypicProj _).eq, Matrix.smul_mul,
      Matrix.mul_smul, isotypicProj_mul, smul_ite, smul_zero, smul_smul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [mul_comm]
  rw [hW, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun mu _ => ?_
  rw [trace_smul, trace_isotypicProj, smul_eq_mul, Complex.star_def, Complex.mul_conj]
  simp

/-- `tr (L A A† L† S A A† S†) = tr (Y Y†)` with `Y = A† L† S A`. -/
theorem trace_sandwich {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (L S : Matrix ι κ ℂ) (A : Matrix κ ν ℂ) :
    trace (L * (A * Aᴴ) * Lᴴ * (S * (A * Aᴴ) * Sᴴ)) =
      trace ((Aᴴ * (Lᴴ * S) * A) * (Aᴴ * (Lᴴ * S) * A)ᴴ) := by
  have e : L * (A * Aᴴ) * Lᴴ * (S * (A * Aᴴ) * Sᴴ) =
      (L * A) * (Aᴴ * Lᴴ * S * A * Aᴴ * Sᴴ) := by simp only [Matrix.mul_assoc]
  rw [e, trace_mul_comm]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

section Fidelity

variable {z : (m + 1).Partition → m.Partition → ℝ}
  (hz : ∀ lam mu, (((z lam mu : ℝ) : ℂ) ^ 2 * gramEigen (Fintype.card α) lam mu) *
      (((z lam mu : ℝ) : ℂ) ^ 2 * gramEigen (Fintype.card α) lam mu) =
        ((z lam mu : ℝ) : ℂ) ^ 2 * gramEigen (Fintype.card α) lam mu)
include hz

/-- **One port**: `Re tr(Eᵢ (𝟙 ⊗ O) ηᵢ (𝟙 ⊗ O)†) ≥ d^{-N} Re tr(W W†)`. -/
theorem re_trace_optPOVM_signal_ge (c : (m + 1).Partition → ℝ) (i : Fin (m + 1)) :
    ((Fintype.card α : ℝ) ^ (m + 1))⁻¹ *
        (trace ((ι₀ᴴ * frameCore (α := α) z c * ι₀) * (ι₀ᴴ * frameCore z c * ι₀)ᴴ)).re ≤
      (trace (optPOVM (α := α) z i * (((1 : Matrix α α ℂ) ⊗ₖ isoComb c) * signal i *
        ((1 : Matrix α α ℂ) ⊗ₖ isoComb c)ᴴ))).re := by
  have hKJ := portEmbed_mul_holeIsoComb (α := α) (m := m) c
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Alice α (m + 1)) (HoleWord α m) ℂ,
      S = portEmbed * holeIsoComb c := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Matrix (HoleWord α m) (Fin m → α) ℂ, A = ρ (swap 0 i) * ι₀ := ⟨_, rfl⟩
  have e (K' : Matrix (Alice α (m + 1)) (Alice α (m + 1)) ℂ)
      (J' : Matrix (Alice α (m + 1)) (HoleWord α m) ℂ)
      (P : Matrix (HoleWord α m) (HoleWord α m) ℂ) :
      K' * (J' * P * J'ᴴ) * K'ᴴ = (K' * J') * P * (K' * J')ᴴ := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hM : ((1 : Matrix α α ℂ) ⊗ₖ isoComb c) * signal i * ((1 : Matrix α α ℂ) ⊗ₖ isoComb c)ᴴ =
      ((Fintype.card α : ℂ) ^ (m + 1))⁻¹ • (S * (A * Aᴴ) * Sᴴ) := by
    rw [signal_eq_portEmbed, Matrix.mul_smul, Matrix.smul_mul, e, ← hKJ, holeSector_eq, hS, hA]
  have hMpsd : (((1 : Matrix α α ℂ) ⊗ₖ isoComb c) * signal i *
      ((1 : Matrix α α ℂ) ⊗ₖ isoComb c)ᴴ).PosSemidef :=
    (posSemidef_signal (α := α) (N := m + 1) i).mul_mul_conjTranspose_same _
  -- the kernel completion contributes a nonnegative amount
  have hB : 0 ≤ (trace ((if i = 0 then 1 - pbtFrame z * (pbtFrame z)ᴴ else 0) *
      (((1 : Matrix α α ℂ) ⊗ₖ isoComb c) * signal i *
        ((1 : Matrix α α ℂ) ⊗ₖ isoComb c)ᴴ))).re := by
    split_ifs
    · refine re_trace_mul_nonneg_of_posSemidef ?_ hMpsd
      exact posSemidef_one_sub_of_idem (posSemidef_self_mul_conjTranspose _).isHermitian
        (frame_mul_conjTranspose_idem (frame_conjTranspose_mul_self_idem hz))
    · simp
  -- the main term is `d^{-N} tr (W W†)`
  have hcore : (pbtFrame (α := α) z)ᴴ * S = frameCore z c := by
    rw [hS, pbtFrame, conjTranspose_mul, (isHermitian_gramWeightOp z).eq, frameCore, portGram]
    simp only [Matrix.mul_assoc]
  have hY : Aᴴ * frameCore (α := α) z c * A = ι₀ᴴ * frameCore z c * ι₀ := by
    rw [hA, conjTranspose_mul, conjTranspose_factorPermMat_swap, Matrix.mul_assoc ι₀ᴴ,
      factorPermMat_mul_frameCore]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ρ (swap 0 i)) (ρ (swap 0 i)), factorPermMat_swap_mul_self,
      Matrix.one_mul]
  have hmain : trace (pbtFrame (α := α) z * holeSector i * (pbtFrame z)ᴴ *
      (((1 : Matrix α α ℂ) ⊗ₖ isoComb c) * signal i * ((1 : Matrix α α ℂ) ⊗ₖ isoComb c)ᴴ)) =
      ((Fintype.card α : ℂ) ^ (m + 1))⁻¹ *
        trace ((ι₀ᴴ * frameCore z c * ι₀) * (ι₀ᴴ * frameCore z c * ι₀)ᴴ) := by
    rw [hM, holeSector_eq, ← hA, Matrix.mul_smul, trace_smul, smul_eq_mul, trace_sandwich, hcore,
      hY]
  have hsplit : optPOVM (α := α) z i * (((1 : Matrix α α ℂ) ⊗ₖ isoComb c) * signal i *
      ((1 : Matrix α α ℂ) ⊗ₖ isoComb c)ᴴ) =
      pbtFrame z * holeSector i * (pbtFrame z)ᴴ * (((1 : Matrix α α ℂ) ⊗ₖ isoComb c) *
        signal i * ((1 : Matrix α α ℂ) ⊗ₖ isoComb c)ᴴ) +
      (if i = 0 then 1 - pbtFrame z * (pbtFrame z)ᴴ else 0) *
        (((1 : Matrix α α ℂ) ⊗ₖ isoComb c) * signal i * ((1 : Matrix α α ℂ) ⊗ₖ isoComb c)ᴴ) := by
    rw [optPOVM, Matrix.add_mul]
  rw [hsplit, trace_add, Complex.add_re, hmain]
  have hc : ((Fintype.card α : ℂ) ^ (m + 1))⁻¹ =
      ((((Fintype.card α : ℝ) ^ (m + 1))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul]
  linarith

/-- **All ports**: `∑ᵢ Re tr(Eᵢ (𝟙 ⊗ O) ηᵢ (𝟙 ⊗ O)†) ≥ (m+1) d^{-N} Re tr(W W†)`. -/
theorem sum_re_trace_optPOVM_signal_ge (c : (m + 1).Partition → ℝ) :
    ((m + 1 : ℕ) : ℝ) * (((Fintype.card α : ℝ) ^ (m + 1))⁻¹ *
        (trace ((ι₀ᴴ * frameCore (α := α) z c * ι₀) * (ι₀ᴴ * frameCore z c * ι₀)ᴴ)).re) ≤
      ∑ i, (trace (optPOVM (α := α) z i * (((1 : Matrix α α ℂ) ⊗ₖ isoComb c) * signal i *
        ((1 : Matrix α α ℂ) ⊗ₖ isoComb c)ᴴ))).re := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    re_trace_optPOVM_signal_ge (α := α) hz c i
  simpa using h

end Fidelity

/-! ### The optimized weights -/

open scoped Classical in
/-- **The measurement weights** `z_{λμ} = g_{λμ}^{-1/2} = √(f^λ m_μ / ((m+1) m_λ f^μ))` on the
blocks `μ ⊏ λ` (and `0` elsewhere): the square-root measurement. -/
noncomputable def pgmWeight (d : ℕ) (lam : (m + 1).Partition) (mu : m.Partition) : ℝ :=
  if (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition mu) then
    √((spechtDim lam * weylDim d mu : ℝ) / ((m + 1) * weylDim d lam * spechtDim mu))
  else 0

theorem weylDim_eq_zero_of_isRimHook {d : ℕ} {lam : (m + 1).Partition} {mu : m.Partition}
    (h : (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition mu))
    (hmu : weylDim d mu = 0) : weylDim d lam = 0 := by
  rw [weylDim_eq_zero_iff] at hmu ⊢
  exact hmu.trans_le (colLen_zero_le_of_le ((isRimHook_ofPartition_iff_le lam mu).mp h))

open scoped Classical in
/-- `t_{λμ} = z_{λμ}² g_{λμ}` is `1` on the blocks `μ ⊏ λ` with `m_λ m_μ ≠ 0`, and `0` elsewhere. -/
theorem pgmWeight_sq_mul_gramEigen (lam : (m + 1).Partition) (mu : m.Partition) :
    ((pgmWeight (Fintype.card α) lam mu : ℝ) : ℂ) ^ 2 * gramEigen (Fintype.card α) lam mu =
      if (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition mu) ∧
          weylDim (Fintype.card α) lam ≠ 0 ∧ weylDim (Fintype.card α) mu ≠ 0 then 1 else 0 := by
  by_cases h : (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition mu)
  · by_cases hmu : weylDim (Fintype.card α) mu = 0
    · simp [pgmWeight, h, hmu]
    · by_cases hlam : weylDim (Fintype.card α) lam = 0
      · simp [pgmWeight, h, hlam]
      · simp only [h, ne_eq, hlam, not_false_eq_true, hmu, and_self, ↓reduceIte]
        rw [gramEigen_eq h hmu]
        simp only [pgmWeight, h, ↓reduceIte]
        have hf : (0 : ℝ) < spechtDim lam := by exact_mod_cast spechtDim_pos lam
        have hf' : (0 : ℝ) < spechtDim mu := by exact_mod_cast spechtDim_pos mu
        have hm : (0 : ℝ) < weylDim (Fintype.card α) lam := by
          exact_mod_cast Nat.pos_of_ne_zero hlam
        have hm' : (0 : ℝ) < weylDim (Fintype.card α) mu := by
          exact_mod_cast Nat.pos_of_ne_zero hmu
        have hsq : (√((spechtDim lam * weylDim (Fintype.card α) mu : ℝ) /
            ((m + 1) * weylDim (Fintype.card α) lam * spechtDim mu))) ^ 2 =
            (spechtDim lam * weylDim (Fintype.card α) mu : ℝ) /
              ((m + 1) * weylDim (Fintype.card α) lam * spechtDim mu) :=
          Real.sq_sqrt (by positivity)
        rw [← Complex.ofReal_pow, hsq]
        have h1 : (spechtDim lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (spechtDim_pos lam).ne'
        have h2 : (spechtDim mu : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (spechtDim_pos mu).ne'
        have h3 : (weylDim (Fintype.card α) lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hlam
        have h4 : (weylDim (Fintype.card α) mu : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hmu
        have h5 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        push_cast
        field_simp
  · simp [pgmWeight, h]

theorem pgmWeight_idem (lam : (m + 1).Partition) (mu : m.Partition) :
    (((pgmWeight (Fintype.card α) lam mu : ℝ) : ℂ) ^ 2 * gramEigen (Fintype.card α) lam mu) *
      (((pgmWeight (Fintype.card α) lam mu : ℝ) : ℂ) ^ 2 * gramEigen (Fintype.card α) lam mu) =
        ((pgmWeight (Fintype.card α) lam mu : ℝ) : ℂ) ^ 2 * gramEigen (Fintype.card α) lam mu := by
  rw [pgmWeight_sq_mul_gramEigen]
  split_ifs <;> simp

/-- **The optimized POVM** on Alice's input and ports. -/
noncomputable def optEffect (α : Type) [Fintype α] [DecidableEq α] (m : ℕ) (i : Fin (m + 1)) :
    Matrix (Alice α (m + 1)) (Alice α (m + 1)) ℂ :=
  optPOVM (pgmWeight (Fintype.card α)) i

theorem posSemidef_optEffect (i : Fin (m + 1)) : (optEffect α m i).PosSemidef :=
  posSemidef_optPOVM pgmWeight_idem i

theorem sum_optEffect : ∑ i, optEffect α m i = 1 :=
  sum_optPOVM

/-- **The optimized instrument**: Kraus operators `√Eᵢ`. -/
noncomputable def optInstrument (α : Type) [Fintype α] [DecidableEq α] (m : ℕ) :
    FiniteKrausInstrument (Alice α (m + 1)) (Alice α (m + 1)) (Fin (m + 1)) Unit :=
  povmInstrument (optEffect α m) posSemidef_optEffect sum_optEffect

/-- **The resource coefficients** `c_λ = w_λ √(d^N / (f^λ m_λ))`. -/
noncomputable def optResCoeff {d : ℕ} (w : YoungRows d (m + 1) → ℝ) (lam : (m + 1).Partition) :
    ℝ :=
  liftYoungWeight w lam * √((d : ℝ) ^ (m + 1) / (spechtDim lam * weylDim d lam))

/-- **The optimized resource operator** `O_w = ∑_λ c_λ P_λ` on Alice's ports. -/
noncomputable def optResOp (w : YoungRows (Fintype.card α) (m + 1) → ℝ) :
    Matrix (Fin (m + 1) → α) (Fin (m + 1) → α) ℂ :=
  isoComb (optResCoeff w)

/-- **The optimized resource** `ψ_w = (O_w ⊗ 𝟙)|Φ⁺⟩^{⊗N}`. -/
noncomputable def optResource (w : YoungRows (Fintype.card α) (m + 1) → ℝ) :
    (Fin (m + 1) → α) × (Fin (m + 1) → α) → ℂ :=
  opResource (optResOp w)

theorem liftYoungWeight_eq_zero_of_weylDim {d n : ℕ} (w : YoungRows d n → ℝ) {lam : n.Partition}
    (h : weylDim d lam = 0) : liftYoungWeight w lam = 0 :=
  liftYoungWeight_of_lt w ((weylDim_eq_zero_iff d lam).mp h)

/-- `c_λ² f^λ m_λ = w̃_λ² d^N`. -/
theorem optResCoeff_sq_mul {d : ℕ} (w : YoungRows d (m + 1) → ℝ) (lam : (m + 1).Partition) :
    optResCoeff w lam ^ 2 * (spechtDim lam * weylDim d lam : ℕ) =
      liftYoungWeight w lam ^ 2 * (d : ℝ) ^ (m + 1) := by
  by_cases hm : weylDim d lam = 0
  · simp [optResCoeff, liftYoungWeight_eq_zero_of_weylDim w hm]
  · have hf : (0 : ℝ) < spechtDim lam := by exact_mod_cast spechtDim_pos lam
    have hm' : (0 : ℝ) < weylDim d lam := by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [optResCoeff, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    field_simp

theorem re_trace_isoComb_conjTranspose_mul_self (c : (m + 1).Partition → ℝ) :
    (trace ((isoComb (α := α) c)ᴴ * isoComb c)).re =
      ∑ lam, c lam ^ 2 * (spechtDim lam * weylDim (Fintype.card α) lam : ℕ) := by
  have hW : (isoComb (α := α) c)ᴴ * isoComb c =
      ∑ lam, ((c lam ^ 2 : ℝ) : ℂ) • isotypicProj α lam := by
    rw [isoComb, conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [Matrix.mul_sum]
    simp only [conjTranspose_smul, (isHermitian_isotypicProj _).eq, Matrix.smul_mul,
      Matrix.mul_smul, isotypicProj_mul, smul_ite, smul_zero, smul_smul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring_nf
  rw [hW, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [trace_smul, trace_isotypicProj, smul_eq_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **The optimized resource is normalized.** -/
theorem isUnitVector_optResource [Nonempty α] {w : YoungRows (Fintype.card α) (m + 1) → ℝ}
    (hw : w ⬝ᵥ w = 1) : IsUnitVector (optResource (α := α) w) := by
  refine isUnitVector_opResource ?_
  rw [optResOp, re_trace_isoComb_conjTranspose_mul_self]
  simp only [optResCoeff_sq_mul]
  rw [← Finset.sum_mul, show ∑ lam, liftYoungWeight w lam ^ 2 =
    ∑ lam, liftYoungWeight w lam * liftYoungWeight w lam from
      Finset.sum_congr rfl fun _ _ => sq _, sum_liftYoungWeight_mul_self, hw, one_mul]

/-! ### The fidelity formula -/

/-- The real identity behind the fidelity: `z g c r = √(d^N / ((m+1) f^μ m_μ))` with
`z = √(AD/(KBC))`, `g = KBC/(AD)`, `c = √(X/(AB))`, `r = A/(KC)`. -/
theorem sqrt_mul_mul_sqrt_mul_eq {A B C D K X : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hD : 0 < D) (hK : 0 < K) (hX : 0 ≤ X) :
    √(A * D / (K * B * C)) * (K * B * C / (A * D)) * √(X / (A * B)) * (A / (K * C)) =
      √(X / (K * C * D)) := by
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

/-- The square-root amplitude `s_μ = √(d^N / ((m+1) f^μ m_μ))`. -/
noncomputable def pbtAmp (d : ℕ) (mu : m.Partition) : ℝ :=
  √((d : ℝ) ^ (m + 1) / ((m + 1) * spechtDim mu * weylDim d mu))

open scoped Classical in
/-- **The terms of `β_μ`**: `z_{λμ} g_{λμ} c_λ r_{λμ} = [μ ⊏ λ] w̃_λ s_μ`. -/
theorem pgmWeight_mul_gramEigen_mul_optResCoeff (w : YoungRows (Fintype.card α) (m + 1) → ℝ)
    (lam : (m + 1).Partition) (mu : m.Partition) :
    ((pgmWeight (Fintype.card α) lam mu : ℝ) : ℂ) * gramEigen (Fintype.card α) lam mu *
        ((optResCoeff w lam : ℝ) : ℂ) * (rimCoeff lam mu : ℂ) =
      ((if (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition mu) then
        liftYoungWeight w lam * pbtAmp (Fintype.card α) mu else 0 : ℝ) : ℂ) := by
  by_cases h : (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition mu)
  · by_cases hmu : weylDim (Fintype.card α) mu = 0
    · have hlam := weylDim_eq_zero_of_isRimHook h hmu
      simp [pgmWeight, h, hmu, liftYoungWeight_eq_zero_of_weylDim w hlam]
    · by_cases hlam : weylDim (Fintype.card α) lam = 0
      · simp [pgmWeight, h, hlam, liftYoungWeight_eq_zero_of_weylDim w hlam]
      · rw [gramEigen_eq h hmu]
        simp only [pgmWeight, optResCoeff, rimCoeff, h, ↓reduceIte, pbtAmp]
        have hA : (0 : ℝ) < spechtDim lam := by exact_mod_cast spechtDim_pos lam
        have hC : (0 : ℝ) < spechtDim mu := by exact_mod_cast spechtDim_pos mu
        have hB : (0 : ℝ) < weylDim (Fintype.card α) lam := by
          exact_mod_cast Nat.pos_of_ne_zero hlam
        have hD : (0 : ℝ) < weylDim (Fintype.card α) mu := by
          exact_mod_cast Nat.pos_of_ne_zero hmu
        have hK : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have key := sqrt_mul_mul_sqrt_mul_eq hA hB hC hD hK
          (by positivity : (0 : ℝ) ≤ (Fintype.card α : ℝ) ^ (m + 1))
        rw [← key]
        push_cast
        ring_nf
  · simp [pgmWeight, h]

omit [DecidableEq α] in
open scoped Classical in
theorem sum_liftYoungWeight_eq_zero_of_weylDim (w : YoungRows (Fintype.card α) (m + 1) → ℝ)
    {mu : m.Partition} (hmu : weylDim (Fintype.card α) mu = 0) :
    (∑ lam : (m + 1).Partition,
      if (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition mu) then
        liftYoungWeight w lam else 0) = 0 := by
  refine Finset.sum_eq_zero fun lam _ => ?_
  split_ifs with h
  · exact liftYoungWeight_eq_zero_of_weylDim w (weylDim_eq_zero_of_isRimHook h hmu)
  · rfl

open scoped Classical in
/-- **The value of the fidelity bound**: `(m+1) d^{-N} tr(W W†) = ∑_ν (∑_{λ ⊐ ν} w̃_λ)²`. -/
theorem re_trace_optCore [Nonempty α] (w : YoungRows (Fintype.card α) (m + 1) → ℝ) :
    ((m + 1 : ℕ) : ℝ) * (((Fintype.card α : ℝ) ^ (m + 1))⁻¹ *
        (trace ((ι₀ᴴ * frameCore (α := α) (pgmWeight (Fintype.card α)) (optResCoeff w) * ι₀) *
          (ι₀ᴴ * frameCore (pgmWeight (Fintype.card α)) (optResCoeff w) * ι₀)ᴴ)).re) =
      ∑ mu : m.Partition, (∑ lam : (m + 1).Partition,
        if (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition mu) then
          liftYoungWeight w lam else 0) ^ 2 := by
  rw [holeEmbed_conj_frameCore]
  simp only [pgmWeight_mul_gramEigen_mul_optResCoeff]
  rw [re_trace_sum_smul_isotypicProj_mul_conjTranspose, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun mu _ => ?_
  rw [← Complex.ofReal_sum, Complex.normSq_ofReal]
  by_cases hmu : weylDim (Fintype.card α) mu = 0
  · rw [sum_liftYoungWeight_eq_zero_of_weylDim w hmu]
    simp [hmu]
  · have hsum : (∑ lam : (m + 1).Partition,
        if (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition mu) then
          liftYoungWeight w lam * pbtAmp (Fintype.card α) mu else 0) =
        (∑ lam : (m + 1).Partition,
          if (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition mu) then
            liftYoungWeight w lam else 0) * pbtAmp (Fintype.card α) mu := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun lam _ => ?_
      split_ifs <;> simp
    rw [hsum]
    have hC : (0 : ℝ) < spechtDim mu := by exact_mod_cast spechtDim_pos mu
    have hD : (0 : ℝ) < weylDim (Fintype.card α) mu := by exact_mod_cast Nat.pos_of_ne_zero hmu
    have hd : (0 : ℝ) < (Fintype.card α : ℝ) ^ (m + 1) := by
      have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
      positivity
    have hs : pbtAmp (Fintype.card α) mu ^ 2 =
        (Fintype.card α : ℝ) ^ (m + 1) / ((m + 1) * spechtDim mu * weylDim (Fintype.card α) mu) :=
      Real.sq_sqrt (by positivity)
    have e2 (x y : ℝ) : x * y * (x * y) = x ^ 2 * y ^ 2 := by ring
    rw [e2, hs]
    push_cast
    field_simp

open scoped Classical in
/-- **The fidelity of the optimized protocol** ([MSSH, Thm. `main1`], [YKSQM,
Lemma `lem:covariant_PBT`]): for every weight vector `w` on `𝕐^d_N`,
`F(genChannel ψ_w I) ≥ wᵀ (RᵀR) w / d²` with `R = R(N-1, d)` (`youngIncidence d m`).
The measurement `I` (`optInstrument`) does not depend on `w`. -/
theorem scoreU_optPBT_ge [Nonempty α] (w : YoungRows (Fintype.card α) (m + 1) → ℝ) :
    w ⬝ᵥ (((youngIncidence (Fintype.card α) m)ᵀ * youngIncidence (Fintype.card α) m) *ᵥ w) /
        (Fintype.card α : ℝ) ^ 2 ≤
      scoreU (1 : Matrix α α ℂ) (genChannel (optResource w) (optInstrument α m)) := by
  rw [optResource, optInstrument, scoreU_genChannel_opResource, optResOp,
    ← sum_sq_sum_liftYoungWeight]
  have h1 := sum_re_trace_optPOVM_signal_ge (α := α) (m := m) pgmWeight_idem (optResCoeff w)
  rw [re_trace_optCore] at h1
  have h2 : ∑ nu : m.Partition, (∑ lam : (m + 1).Partition,
      if YoungDiagram.ofPartition nu ≤ YoungDiagram.ofPartition lam then
        liftYoungWeight w lam else 0) ^ 2 =
      ∑ mu : m.Partition, (∑ lam : (m + 1).Partition,
        if (YoungDiagram.ofPartition lam).IsRimHook (YoungDiagram.ofPartition mu) then
          liftYoungWeight w lam else 0) ^ 2 := by
    refine Finset.sum_congr rfl fun mu _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    exact if_congr (isRimHook_ofPartition_iff_le lam mu).symm rfl rfl
  rw [h2, div_eq_inv_mul]
  have hd : (0 : ℝ) ≤ ((Fintype.card α : ℝ) ^ 2)⁻¹ := by positivity
  exact mul_le_mul_of_nonneg_left h1 hd

end NLQC.RepTheory
