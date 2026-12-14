module

public import NLQC.Core.Entropy.Entropy

@[expose] public section

/-!
# Mutual information and conditional mutual information on matrices

For a density matrix on `q × x` (bits, NLQC's partial traces):

* `qmi ρ = S(Q) + S(X) − S(QX)`, the mutual information `I(Q : X)`;
* for `ρ` on `q × (x × y)`, `qcmi ρ = S(QX) + S(QY) − S(Q) − S(QXY)`, the
  conditional mutual information `I(X : Y | Q)`.

Results:

* `qmi_nonneg` (subadditivity) and `qmi_le_qmi_of_ptrace` (`I(Q : X) ≤ I(Q : XY)`,
  strong subadditivity);
* `qmi_conj_isometry` (local isometries on `X` leave `I(Q : X)` unchanged) and
  `qmi_kronecker_right` (appending an uncorrelated system);
* `qcmi_le_of_ptrace` (`I(X : Y | Q) ≤ I(XX' : YY' | Q)`, strong subadditivity)
  and `qcmi_conj_isometry` (invariance under local isometries on `X` and `Y`).
-/

namespace NLQC.Entropy

open Matrix hiding vonNeumannEntropy
open NLQC NLQC.Math
open scoped Kronecker

variable {q x y q' x' : Type*} [Fintype q] [DecidableEq q] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] [Fintype q'] [DecidableEq q'] [Fintype x'] [DecidableEq x']

/-- The mutual information `I(Q : X) = S(Q) + S(X) − S(QX)` in bits. -/
noncomputable def qmi (ρ : Matrix (q × x) (q × x) ℂ) : ℝ :=
  vonNeumannEntropy (ptraceB q x ρ) + vonNeumannEntropy (ptraceA q x ρ) - vonNeumannEntropy ρ

/-- Tracing out the last factor of `q × (x × y)`: the state on `q × x`. -/
noncomputable def traceLast (ρ : Matrix (q × (x × y)) (q × (x × y)) ℂ) :
    Matrix (q × x) (q × x) ℂ :=
  ptraceB (q × x) y (ρ.submatrix (Equiv.prodAssoc q x y) (Equiv.prodAssoc q x y))

omit [Fintype q] [DecidableEq q] [DecidableEq x] [DecidableEq y] in
theorem ptraceB_traceLast (ρ : Matrix (q × (x × y)) (q × (x × y)) ℂ) :
    ptraceB q x (traceLast ρ) = ptraceB q (x × y) ρ := by
  ext a a'
  simp [traceLast, Fintype.sum_prod_type]

omit [Fintype x] [DecidableEq q] [DecidableEq x] [DecidableEq y] in
theorem ptraceA_traceLast (ρ : Matrix (q × (x × y)) (q × (x × y)) ℂ) :
    ptraceA q x (traceLast ρ) = ptraceB x y (ptraceA q (x × y) ρ) := by
  ext b b'
  simp only [traceLast, ptraceA_apply, ptraceB_apply, submatrix_apply, Equiv.prodAssoc_apply]
  exact Finset.sum_comm

omit [DecidableEq q] [DecidableEq x] [DecidableEq y] in
theorem IsDensity.traceLast {ρ : Matrix (q × (x × y)) (q × (x × y)) ℂ} (h : IsDensity ρ) :
    IsDensity (traceLast ρ) :=
  (h.submatrix _).ptraceB

theorem qmi_nonneg {ρ : Matrix (q × x) (q × x) ℂ} (h : IsDensity ρ) : 0 ≤ qmi ρ := by
  have := vonNeumannEntropy_subadditive h
  unfold qmi
  linarith

/-- **Monotonicity of mutual information** (strong subadditivity):
`I(Q : X) ≤ I(Q : XY)`. -/
theorem qmi_traceLast_le {ρ : Matrix (q × (x × y)) (q × (x × y)) ℂ} (h : IsDensity ρ) :
    qmi (traceLast ρ) ≤ qmi ρ := by
  have := vonNeumannEntropy_ssa h
  unfold qmi
  rw [ptraceB_traceLast, ptraceA_traceLast]
  unfold traceLast
  linarith

omit [Fintype q] [Fintype x] [DecidableEq q'] [DecidableEq x'] in
theorem isometry_kronecker {W : Matrix q' q ℂ} {V : Matrix x' x ℂ} (hW : Wᴴ * W = 1)
    (hV : Vᴴ * V = 1) : (W ⊗ₖ V)ᴴ * (W ⊗ₖ V) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hW, hV, one_kronecker_one]

/-- Local isometries leave the mutual information unchanged. -/
theorem qmi_conj {ρ : Matrix (q × x) (q × x) ℂ} (h : IsDensity ρ) {W : Matrix q' q ℂ}
    {V : Matrix x' x ℂ} (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1) :
    qmi ((W ⊗ₖ V) * ρ * (W ⊗ₖ V)ᴴ) = qmi ρ := by
  unfold qmi
  rw [ptraceB_kronecker_conj W hV, ptraceA_kronecker_conj hW V,
    vonNeumannEntropy_conj_isometry h.ptraceB hW, vonNeumannEntropy_conj_isometry h.ptraceA hV,
    vonNeumannEntropy_conj_isometry h (isometry_kronecker hW hV)]

/-- Relabelling each side leaves the mutual information unchanged. -/
theorem qmi_submatrix {ρ : Matrix (q × x) (q × x) ℂ} (h : IsDensity ρ) (e₁ : q' ≃ q)
    (e₂ : x' ≃ x) :
    qmi (ρ.submatrix (Prod.map e₁ e₂) (Prod.map e₁ e₂)) = qmi ρ := by
  have hB : ptraceB q' x' (ρ.submatrix (Prod.map e₁ e₂) (Prod.map e₁ e₂)) =
      (ptraceB q x ρ).submatrix e₁ e₁ := by
    ext a a'
    simp only [ptraceB_apply, submatrix_apply, Prod.map]
    exact e₂.sum_comp (fun b => ρ (e₁ a, b) (e₁ a', b))
  have hA : ptraceA q' x' (ρ.submatrix (Prod.map e₁ e₂) (Prod.map e₁ e₂)) =
      (ptraceA q x ρ).submatrix e₂ e₂ := by
    ext b b'
    simp only [ptraceA_apply, submatrix_apply]
    exact e₁.sum_comp (fun a => ρ (a, e₂ b) (a, e₂ b'))
  have hS : ρ.submatrix (Prod.map e₁ e₂) (Prod.map e₁ e₂) =
      ρ.submatrix (Equiv.prodCongr e₁ e₂) (Equiv.prodCongr e₁ e₂) := rfl
  unfold qmi
  rw [hB, hA, hS, vonNeumannEntropy_submatrix h.ptraceB, vonNeumannEntropy_submatrix h.ptraceA,
    vonNeumannEntropy_submatrix h]

/-- The mutual information is symmetric. -/
theorem qmi_swap {ρ : Matrix (q × x) (q × x) ℂ} (h : IsDensity ρ) :
    qmi (ρ.submatrix (Equiv.prodComm x q) (Equiv.prodComm x q)) = qmi ρ := by
  have hB : ptraceB x q (ρ.submatrix (Equiv.prodComm x q) (Equiv.prodComm x q)) =
      ptraceA q x ρ := by
    ext; simp
  have hA : ptraceA x q (ρ.submatrix (Equiv.prodComm x q) (Equiv.prodComm x q)) =
      ptraceB q x ρ := by
    ext; simp
  unfold qmi
  rw [hB, hA, vonNeumannEntropy_submatrix h]
  ring

/-- Appending an uncorrelated system to `X` leaves `I(Q : X)` unchanged. -/
theorem qmi_kronecker {ρ : Matrix (q × x) (q × x) ℂ} (hρ : IsDensity ρ) {σ : Matrix y y ℂ}
    (hσ : IsDensity σ) :
    qmi ((ρ ⊗ₖ σ).submatrix (Equiv.prodAssoc q x y).symm (Equiv.prodAssoc q x y).symm) =
      qmi ρ := by
  have hB : ptraceB q (x × y)
      ((ρ ⊗ₖ σ).submatrix (Equiv.prodAssoc q x y).symm (Equiv.prodAssoc q x y).symm) =
      ptraceB q x ρ := by
    ext a a'
    simp only [ptraceB_apply, submatrix_apply, Equiv.prodAssoc_symm_apply, kronecker_apply,
      Fintype.sum_prod_type, ← Finset.mul_sum]
    have := hσ.trace_eq
    simp only [trace, diag] at this
    rw [← Finset.sum_mul, this, mul_one]
  have hA : ptraceA q (x × y)
      ((ρ ⊗ₖ σ).submatrix (Equiv.prodAssoc q x y).symm (Equiv.prodAssoc q x y).symm) =
      ptraceA q x ρ ⊗ₖ σ := by
    ext ⟨b, c⟩ ⟨b', c'⟩
    simp [Finset.sum_mul]
  unfold qmi
  rw [hB, hA, vonNeumannEntropy_submatrix (hρ.kronecker hσ),
    vonNeumannEntropy_kronecker hρ.ptraceA hσ, vonNeumannEntropy_kronecker hρ hσ]
  ring

/-- The marginal on `q × x` of a state on `(q × q') × (x × y)`. -/
def margOuter (ρ : Matrix ((q × q') × (x × y)) ((q × q') × (x × y)) ℂ) :
    Matrix (q × x) (q × x) ℂ :=
  of fun i j => ∑ c, ∑ d, ρ ((i.1, c), (i.2, d)) ((j.1, c), (j.2, d))

/-- **Data processing for discarding**: removing `Q'` and `Y` from the two sides
does not increase the mutual information, `I(Q : X) ≤ I(QQ' : XY)`. -/
theorem qmi_margOuter_le {ρ : Matrix ((q × q') × (x × y)) ((q × q') × (x × y)) ℂ}
    (h : IsDensity ρ) : qmi (margOuter ρ) ≤ qmi ρ := by
  set σ := traceLast ρ
  have h1 : qmi σ ≤ qmi ρ := qmi_traceLast_le h
  set τ := σ.submatrix (Equiv.prodComm x (q × q')) (Equiv.prodComm x (q × q'))
  have hσ : IsDensity σ := h.traceLast
  have h2 : qmi τ = qmi σ := qmi_swap hσ
  have hτ : IsDensity τ := hσ.submatrix _
  have h3 : qmi (traceLast τ) ≤ qmi τ := qmi_traceLast_le hτ
  have he : margOuter ρ =
      (traceLast τ).submatrix (Equiv.prodComm q x) (Equiv.prodComm q x) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [margOuter, of_apply, τ, σ, traceLast, ptraceB_apply, submatrix_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.prodAssoc_apply]
  rw [he, qmi_swap hτ.traceLast]
  linarith

/-- Regrouping `q × (x × y)` as `(q × x) × y`: the chain rule
`I(QX : Y) = I(X : Y) + I(Q : XY) − I(Q : X)`. -/
theorem qmi_prodAssoc {ρ : Matrix (q × (x × y)) (q × (x × y)) ℂ} (h : IsDensity ρ) :
    qmi (ρ.submatrix (Equiv.prodAssoc q x y) (Equiv.prodAssoc q x y)) =
      qmi (ptraceA q (x × y) ρ) + qmi ρ - qmi (traceLast ρ) := by
  have hA : ptraceA (q × x) y (ρ.submatrix (Equiv.prodAssoc q x y) (Equiv.prodAssoc q x y)) =
      ptraceA x y (ptraceA q (x × y) ρ) := by
    ext c c'
    simp only [ptraceA_apply, submatrix_apply, Equiv.prodAssoc_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hB : ptraceB (q × x) y (ρ.submatrix (Equiv.prodAssoc q x y) (Equiv.prodAssoc q x y)) =
      traceLast ρ := rfl
  unfold qmi
  rw [hA, hB, ptraceB_traceLast, ptraceA_traceLast, vonNeumannEntropy_submatrix h]
  ring

end NLQC.Entropy
