module

public import NLQC.Math.PsdFunctions
public import NLQC.Core.Protocols.SchmidtMassBounds
public import NLQC.Core.Protocols.FiniteTable
public import NLQC.Core.Games.OrthogonalityBroadcasting

@[expose] public section

/-!
# The trace-distance/root-fidelity uncertainty relation
-/

namespace NLQC.Core.Broadcast

open Matrix NLQC NLQC.Math
open scoped ComplexOrder MatrixOrder Kronecker

/-! ### Root fidelity and trace distance -/

section Fidelity

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The root fidelity `F(ρ, σ) = ‖√ρ √σ‖₁`. -/
noncomputable def rootFidelity (ρ σ : Matrix X X ℂ) : ℝ := traceNorm (msqrt ρ * msqrt σ)

/-- The trace distance `½ ‖ρ - σ‖₁`. -/
noncomputable def traceDist (ρ σ : Matrix X X ℂ) : ℝ := traceNorm (ρ - σ) / 2

theorem msqrt_isHermitian (ρ : Matrix X X ℂ) : (msqrt ρ).IsHermitian := msqrt_psd.isHermitian

theorem rootFidelity_comm (ρ σ : Matrix X X ℂ) : rootFidelity ρ σ = rootFidelity σ ρ := by
  rw [rootFidelity, rootFidelity, ← traceNorm_conjTranspose, conjTranspose_mul,
    (msqrt_isHermitian σ).eq, (msqrt_isHermitian ρ).eq]

theorem rootFidelity_nonneg (ρ σ : Matrix X X ℂ) : 0 ≤ rootFidelity ρ σ := traceNorm_nonneg _

theorem opNorm_le_one_of_psd {Y : Type} [Fintype Y] [DecidableEq Y] {V : Matrix X Y ℂ}
    (h : (1 - V * Vᴴ).PosSemidef) : opNorm V ≤ 1 := by
  rw [← opNorm_conjTranspose]
  apply opNorm_le_of_conjTranspose_mul_self_le Vᴴ zero_le_one
  simpa only [one_pow, one_smul, conjTranspose_conjTranspose] using h

end Fidelity

/-! ### Marginals of rank-one operators on `X × Y` -/

section Marginals

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
theorem sum_rev3 {P Q R : Type} [Fintype P] [Fintype Q] [Fintype R] (f : P → Q → R → ℂ) :
    ∑ x, ∑ y, ∑ z, f x y z = ∑ z, ∑ y, ∑ x, f x y z := by
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A vector on `X × Y` as an `X × Y` matrix. -/
def vmat (u : X × Y → ℂ) : Matrix X Y ℂ := of fun a b => u (a, b)

/-- `Tr_Y |u⟩⟨v|`. -/
def margX (u v : X × Y → ℂ) : Matrix X X ℂ := ptraceB X Y (vecMulVec u (star v))

/-- `Tr_X |u⟩⟨v|`. -/
def margY (u v : X × Y → ℂ) : Matrix Y Y ℂ := ptraceA X Y (vecMulVec u (star v))

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem margX_eq (u v : X × Y → ℂ) : margX u v = vmat u * (vmat v)ᴴ := by
  ext a a'
  simp [margX, vmat, Matrix.mul_apply, vecMulVec_apply]

omit [DecidableEq X] [DecidableEq Y] in
theorem frobInner_margY (W : Matrix Y Y ℂ) (u v : X × Y → ℂ) :
    frobInner W (margY u v) = frobInner (vmat v) (vmat u * W.map star) := by
  simp only [frobInner, margY, ptraceA_apply, vecMulVec_apply, vmat, of_apply, Matrix.mul_apply,
    map_apply, Pi.star_apply, Finset.mul_sum]
  rw [sum_rev3]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- **Cross terms are bounded by the fidelity** (the easy direction of Uhlmann's theorem): for
a contraction `W` on `Y`, `|⟨W, Tr_X |u⟩⟨v|⟩| ≤ F(v^X, u^X)`. Each `vmat` factors as
`√(marginal) · V` with `V V† ≤ 1` (`NLQC.Math.exists_polar`). -/
theorem norm_frobInner_margY_le {W : Matrix Y Y ℂ} (hW : opNorm W ≤ 1) (u v : X × Y → ℂ) :
    ‖frobInner W (margY u v)‖ ≤ rootFidelity (margX v v) (margX u u) := by
  rw [frobInner_margY]
  obtain ⟨Vu, hu, hVu⟩ := exists_polar (vmat u)
  obtain ⟨Vv, hv, hVv⟩ := exists_polar (vmat v)
  rw [← margX_eq] at hu hv
  set Pu := msqrt (margX u u)
  set Pv := msqrt (margX v v)
  have hPv : Pvᴴ = Pv := (msqrt_isHermitian _).eq
  have key : frobInner (vmat v) (vmat u * W.map star) =
      frobInner (Vu * W.map star * Vvᴴ)ᴴ (Pv * Pu) := by
    rw [frobInner_eq_trace, frobInner_eq_trace, conjTranspose_conjTranspose, hv, hu,
      conjTranspose_mul, hPv]
    have e1 : (Vvᴴ * Pv * (Pu * Vu * W.map star)).trace =
        (Pu * (Vu * W.map star * Vvᴴ * Pv)).trace := by
      rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    have e2 : (Vu * W.map star * Vvᴴ * (Pv * Pu)).trace =
        ((Vu * W.map star * Vvᴴ * Pv) * Pu).trace := by simp only [Matrix.mul_assoc]
    rw [e1, e2, trace_mul_comm]
  rw [key]
  apply norm_frobInner_le_traceNorm
  rw [opNorm_conjTranspose]
  have h1 := opNorm_le_one_of_psd hVu
  have h2 : opNorm Vvᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact opNorm_le_one_of_psd hVv
  have h3 : opNorm (W.map star) ≤ 1 := by rw [opNorm_map_star]; exact hW
  have hab : opNorm (Vu * W.map star) ≤ 1 := (opNorm_mul_le _ _).trans
    (by nlinarith [opNorm_nonneg Vu, opNorm_nonneg (W.map star)])
  exact (opNorm_mul_le _ _).trans
    (by nlinarith [opNorm_nonneg (Vu * W.map star), opNorm_nonneg Vvᴴ])

/-- `‖z Tr_X |u⟩⟨v| + z̄ Tr_X |v⟩⟨u|‖₁ ≤ 2 |z| F(u^X, v^X)`. -/
theorem traceNorm_cross_le (z : ℂ) (u v : X × Y → ℂ) :
    traceNorm (z • margY u v + star z • margY v u) ≤
      2 * ‖z‖ * rootFidelity (margX u u) (margX v v) := by
  apply traceNorm_le
  intro W hW
  have hlin : frobInner W (z • margY u v + star z • margY v u) =
      z * frobInner W (margY u v) + star z * frobInner W (margY v u) := by
    simp only [frobInner_eq_trace, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul,
      smul_eq_mul]
  rw [hlin]
  have h1 := norm_frobInner_margY_le hW u v
  have h2 := norm_frobInner_margY_le hW v u
  rw [rootFidelity_comm] at h1
  calc ‖z * frobInner W (margY u v) + star z * frobInner W (margY v u)‖
      ≤ ‖z‖ * ‖frobInner W (margY u v)‖ + ‖z‖ * ‖frobInner W (margY v u)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_star]
    _ ≤ ‖z‖ * rootFidelity (margX u u) (margX v v) +
        ‖z‖ * rootFidelity (margX u u) (margX v v) := by gcongr
    _ = _ := by ring

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem margY_comb (α β : ℂ) (u v : X × Y → ℂ) :
    margY (α • u + β • v) (α • u + β • v) =
      (α * star α) • margY u u + (α * star β) • margY u v + (β * star α) • margY v u +
        (β * star β) • margY v v := by
  ext b b'
  simp only [margY, ptraceA_apply, vecMulVec_apply, Pi.add_apply, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul, star_add, star_mul', Matrix.add_apply, Matrix.smul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem exp_mul_star_exp (φ : ℝ) :
    Complex.exp (φ * Complex.I) * star (Complex.exp (φ * Complex.I)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

/-- **The uncertainty relation** (`lem:main-text-UR`, `eq:TD-F-uncertainty-relation`): for any
vectors `α₀`, `α₁` on `X × Y` and
`α_θ = cos(θ/2) α₀ + e^{iφ} sin(θ/2) α₁`, `α_ω = cos(ω/2) α₀ + e^{iφ'} sin(ω/2) α₁`,
`D(α_θ^Y, α_ω^Y) ≤ |z₁| F(α₀^X, α₁^X) + |z₂| D(α₀^Y, α₁^Y)` with
`z₁ = (sin θ e^{-iφ} - sin ω e^{-iφ'})/2` and `z₂ = (cos θ - cos ω)/2`. -/
theorem uncertainty_relation (a₀ a₁ : X × Y → ℂ) (θ ω φ φ' : ℝ) :
    traceDist
        (margY ((Real.cos (θ / 2) : ℂ) • a₀ +
            ((Real.sin (θ / 2) : ℂ) * Complex.exp (φ * Complex.I)) • a₁)
          ((Real.cos (θ / 2) : ℂ) • a₀ +
            ((Real.sin (θ / 2) : ℂ) * Complex.exp (φ * Complex.I)) • a₁))
        (margY ((Real.cos (ω / 2) : ℂ) • a₀ +
            ((Real.sin (ω / 2) : ℂ) * Complex.exp (φ' * Complex.I)) • a₁)
          ((Real.cos (ω / 2) : ℂ) • a₀ +
            ((Real.sin (ω / 2) : ℂ) * Complex.exp (φ' * Complex.I)) • a₁)) ≤
      ‖((Real.sin θ : ℂ) * Complex.exp (-(φ * Complex.I)) -
          (Real.sin ω : ℂ) * Complex.exp (-(φ' * Complex.I))) / 2‖ *
          rootFidelity (margX a₀ a₀) (margX a₁ a₁) +
        |(Real.cos θ - Real.cos ω) / 2| * traceDist (margY a₀ a₀) (margY a₁ a₁) := by
  set z₁ : ℂ := ((Real.sin θ : ℂ) * Complex.exp (-(φ * Complex.I)) -
    (Real.sin ω : ℂ) * Complex.exp (-(φ' * Complex.I))) / 2
  set z₂ : ℝ := (Real.cos θ - Real.cos ω) / 2
  have hstar : ∀ ψ : ℝ, star (Complex.exp (ψ * Complex.I)) = Complex.exp (-(ψ * Complex.I)) :=
    fun ψ => by rw [Complex.star_def, ← Complex.exp_conj]; simp
  have hdiff : margY ((Real.cos (θ / 2) : ℂ) • a₀ +
        ((Real.sin (θ / 2) : ℂ) * Complex.exp (φ * Complex.I)) • a₁)
        ((Real.cos (θ / 2) : ℂ) • a₀ +
        ((Real.sin (θ / 2) : ℂ) * Complex.exp (φ * Complex.I)) • a₁) -
      margY ((Real.cos (ω / 2) : ℂ) • a₀ +
        ((Real.sin (ω / 2) : ℂ) * Complex.exp (φ' * Complex.I)) • a₁)
        ((Real.cos (ω / 2) : ℂ) • a₀ +
        ((Real.sin (ω / 2) : ℂ) * Complex.exp (φ' * Complex.I)) • a₁) =
      (z₂ : ℂ) • (margY a₀ a₀ - margY a₁ a₁) +
        (z₁ • margY a₀ a₁ + star z₁ • margY a₁ a₀) := by
    have hstar' : ∀ ψ : ℝ,
        star (Complex.exp (-(ψ * Complex.I))) = Complex.exp (ψ * Complex.I) :=
      fun ψ => by rw [Complex.star_def, ← Complex.exp_conj]; simp
    have hcc : ∀ x : ℂ, Complex.cos (x / 2) * Complex.cos (x / 2) = 1 / 2 + Complex.cos x / 2 :=
      fun x => by rw [← sq, Complex.cos_sq, show 2 * (x / 2) = x by ring]
    have hss : ∀ x : ℂ, Complex.sin (x / 2) * Complex.sin (x / 2) = 1 / 2 - Complex.cos x / 2 :=
      fun x => by rw [← sq, Complex.sin_sq, Complex.cos_sq, show 2 * (x / 2) = x by ring]; ring
    have hsc : ∀ x : ℂ, Complex.sin x = 2 * Complex.sin (x / 2) * Complex.cos (x / 2) :=
      fun x => by rw [← Complex.sin_two_mul, show 2 * (x / 2) = x by ring]
    have hee : ∀ ψ : ℝ, Complex.exp (ψ * Complex.I) * Complex.exp (-(ψ * Complex.I)) = 1 :=
      fun ψ => by rw [← Complex.exp_add]; simp
    rw [margY_comb, margY_comb]
    simp only [star_mul', hstar, hstar', star_div₀, star_sub, Complex.star_def,
      Complex.conj_ofReal, map_ofNat, z₁, z₂]
    match_scalars
    · linear_combination hcc θ - hcc ω
    · linear_combination (-Complex.exp (-(φ * Complex.I)) / 2) * hsc θ +
        (Complex.exp (-(φ' * Complex.I)) / 2) * hsc ω
    · linear_combination (-Complex.exp (φ * Complex.I) / 2) * hsc θ +
        (Complex.exp (φ' * Complex.I) / 2) * hsc ω
    · linear_combination (Complex.sin (θ / 2) * Complex.sin (θ / 2)) * hee φ + hss θ -
        (Complex.sin (ω / 2) * Complex.sin (ω / 2)) * hee φ' - hss ω
  unfold traceDist
  rw [hdiff]
  have h1 := traceNorm_add_le ((z₂ : ℂ) • (margY a₀ a₀ - margY a₁ a₁))
    (z₁ • margY a₀ a₁ + star z₁ • margY a₁ a₀)
  have h2 := traceNorm_cross_le z₁ a₀ a₁
  rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
  have hF := rootFidelity_nonneg (margX a₀ a₀) (margX a₁ a₁)
  have hn : 0 ≤ ‖z₁‖ := norm_nonneg _
  nlinarith [abs_nonneg z₂]

end Marginals


/-! ### Perfect readouts: zero fidelity and unit trace distance -/

section Readouts

variable {X : Type} [Fintype X] [DecidableEq X]

theorem msqrt_commute (Q : Matrix X X ℂ) (hQ : Q.PosSemidef) : msqrt Q * Q = Q * msqrt Q := by
  calc msqrt Q * Q = msqrt Q * cfc (fun x : ℝ => x) Q := by rw [cfc_id_eq hQ]
    _ = cfc (fun x : ℝ => x) Q * msqrt Q := by
        rw [msqrt, cfc_mul_cfc, cfc_mul_cfc]
        exact cfc_congr fun x _ => mul_comm _ _
    _ = Q * msqrt Q := by rw [cfc_id_eq hQ]

/-- An effect killing `ρ` kills `√ρ`: `Tr(P ρ) = 0 ⇒ P √ρ = 0`. -/
theorem mul_msqrt_eq_zero {P ρ : Matrix X X ℂ} (hP : P.PosSemidef) (hρ : ρ.PosSemidef)
    (h : trace (P * ρ) = 0) : P * msqrt ρ = 0 := by
  set C := msqrt P
  set R := msqrt ρ
  have hC : Cᴴ = C := (msqrt_isHermitian P).eq
  have hR : Rᴴ = R := (msqrt_isHermitian ρ).eq
  have hD : C * R = 0 := by
    have htr : ((C * R)ᴴ * (C * R)ᴴᴴ).trace = 0 := by
      rw [conjTranspose_conjTranspose, conjTranspose_mul, hC, hR]
      have : R * C * (C * R) = R * (C * C) * R := by simp only [Matrix.mul_assoc]
      rw [this, msqrt_mul_self hP, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
        msqrt_mul_self hρ, h]
    have := (Matrix.trace_mul_conjTranspose_self_eq_zero_iff).mp htr
    simpa using congrArg conjTranspose this
  calc P * R = C * (C * R) := by rw [← Matrix.mul_assoc, msqrt_mul_self hP]
    _ = 0 := by rw [hD, Matrix.mul_zero]

/-- **Zero fidelity from a separating effect**: if `0 ≤ P ≤ 1`, `Tr(P ρ) = 0` and
`Tr((1 - P) σ) = 0`, then `F(ρ, σ) = 0`. -/
theorem rootFidelity_eq_zero {P ρ σ : Matrix X X ℂ} (hP : P.PosSemidef)
    (hP' : (1 - P).PosSemidef) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h1 : trace (P * ρ) = 0) (h2 : trace ((1 - P) * σ) = 0) : rootFidelity ρ σ = 0 := by
  have e1 := mul_msqrt_eq_zero hP hρ h1
  have e2 := mul_msqrt_eq_zero hP' hσ h2
  have e1' : msqrt ρ * P = 0 := by
    have := congrArg conjTranspose e1
    rwa [conjTranspose_mul, hP.isHermitian.eq, (msqrt_isHermitian ρ).eq,
      conjTranspose_zero] at this
  have : msqrt ρ * msqrt σ = 0 := by
    calc msqrt ρ * msqrt σ = msqrt ρ * (P + (1 - P)) * msqrt σ := by
          rw [add_sub_cancel, Matrix.mul_one]
      _ = msqrt ρ * P * msqrt σ + msqrt ρ * ((1 - P) * msqrt σ) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc (msqrt ρ) (1 - P)]
      _ = 0 := by rw [e1', e2, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  rw [rootFidelity, this, traceNorm_zero]

/-- Density matrices are at trace distance at most one. -/
theorem traceDist_le_one {ρ σ : Matrix X X ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : trace ρ = 1) (hσ1 : trace σ = 1) : traceDist ρ σ ≤ 1 := by
  unfold traceDist
  have := traceNorm_sub_le ρ σ
  rw [PosSemidef.traceNorm_eq_trace hρ, PosSemidef.traceNorm_eq_trace hσ, hρ1, hσ1,
    Complex.one_re] at this
  linarith

/-- `0 ≤ Q ≤ 1` makes `2Q - 1` a contraction. -/
theorem opNorm_two_mul_sub_one_le {Q : Matrix X X ℂ} (hQ : Q.PosSemidef)
    (hQ' : (1 - Q).PosSemidef) : opNorm (Q - (1 - Q)) ≤ 1 := by
  apply opNorm_le_of_conjTranspose_mul_self_le _ zero_le_one
  have hH : (Q - (1 - Q))ᴴ = Q - (1 - Q) := by
    rw [conjTranspose_sub, conjTranspose_sub, conjTranspose_one, hQ.isHermitian.eq]
  have hcomm := msqrt_commute Q hQ
  have hS : (msqrt Q)ᴴ = msqrt Q := (msqrt_isHermitian Q).eq
  have hpsd : (msqrt Q * (1 - Q) * msqrt Q).PosSemidef := by
    have := hQ'.mul_mul_conjTranspose_same (msqrt Q)
    rwa [hS] at this
  have heq : (1 : ℝ) ^ 2 • (1 : Matrix X X ℂ) - (Q - (1 - Q))ᴴ * (Q - (1 - Q)) =
      (4 : ℝ) • (msqrt Q * (1 - Q) * msqrt Q) := by
    have hR : msqrt Q * (1 - Q) * msqrt Q = Q - Q * Q := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, msqrt_mul_self hQ, Matrix.mul_assoc,
        ← hcomm, ← Matrix.mul_assoc, msqrt_mul_self hQ]
    rw [hH, hR, one_pow, one_smul,
      show (4 : ℝ) • (Q - Q * Q) = Q + Q + Q + Q - (Q * Q + Q * Q + Q * Q + Q * Q) by module]
    noncomm_ring
  rw [heq]
  exact hpsd.smul (by norm_num)

/-- **Perfect distinguishability gives trace distance one**: if a two-outcome measurement
`{Q, 1 - Q}` identifies the density matrices `ρ`, `σ` with certainty, `D(ρ, σ) ≥ 1`. -/
theorem one_le_traceDist {Q ρ σ : Matrix X X ℂ} (hQ : Q.PosSemidef) (hQ' : (1 - Q).PosSemidef)
    (hρ1 : trace ρ = 1) (hσ1 : trace σ = 1) (h1 : trace (Q * ρ) = 1)
    (h2 : trace ((1 - Q) * σ) = 1) : 1 ≤ traceDist ρ σ := by
  have hle := norm_frobInner_le_traceNorm (ρ - σ) _ (opNorm_two_mul_sub_one_le hQ hQ')
  have hval : frobInner (Q - (1 - Q)) (ρ - σ) = 2 := by
    rw [frobInner_eq_trace, conjTranspose_sub, conjTranspose_sub, conjTranspose_one,
      hQ.isHermitian.eq]
    have hρ' : trace ((1 - Q) * ρ) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, hρ1, h1, sub_self]
    have hσ' : trace (Q * σ) = 0 := by
      have : trace ((1 - Q) * σ) = trace σ - trace (Q * σ) := by
        rw [Matrix.sub_mul, Matrix.one_mul, trace_sub]
      rw [h2, hσ1] at this
      linear_combination this
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub, h1, h2,
      hρ', hσ']
    norm_num
  rw [hval] at hle
  unfold traceDist
  norm_num at hle
  linarith

end Readouts


/-! ### From broadcasting isometries to vector marginals -/

section Bridge

variable {ι A B E : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B] [Fintype E] [DecidableEq E]

/-- Regroup `(A × B) × E` as `(A × E) × B`: Bob's complement is Alice's system with the
environment. -/
def regroup (v : (A × B) × E → ℂ) : (A × E) × B → ℂ := fun p => v ((p.1.1, p.2), p.1.2)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem regroup_add (v w : (A × B) × E → ℂ) : regroup (v + w) = regroup v + regroup w := rfl

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem regroup_smul (c : ℂ) (v : (A × B) × E → ℂ) : regroup (c • v) = c • regroup v := rfl

omit [DecidableEq ι] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem channelOf_pureState (F : Matrix ((A × B) × E) ι ℂ) (ψ : ι → ℂ) :
    channelOf F (pureState ψ) = ptraceB (A × B) E (pureState (F *ᵥ ψ)) := by
  rw [channelOf_apply, pureState, pureState, mul_vecMulVec, vecMulVec_mul, star_mulVec]

omit [DecidableEq ι] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- Bob's reduced output is the `Y`-marginal of the regrouped output vector. -/
theorem ptraceA_channelOf_pureState (F : Matrix ((A × B) × E) ι ℂ) (ψ : ι → ℂ) :
    ptraceA A B (channelOf F (pureState ψ)) =
      margY (regroup (F *ᵥ ψ)) (regroup (F *ᵥ ψ)) := by
  rw [channelOf_pureState]
  ext b b'
  simp [margY, regroup, pureState, vecMulVec_apply, Fintype.sum_prod_type]

omit [DecidableEq A] in
theorem trace_mul_margX (M : Matrix A A ℂ) (u : A × B → ℂ) :
    trace (M * margX u u) = star u ⬝ᵥ ((M ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ u) := by
  rw [margX, trace_mul_ptraceB, ← pureState, trace_mul_pureState_eq]

omit [DecidableEq ι] [DecidableEq A] in
/-- Alice's Born probabilities, with the environment joined to her system. -/
theorem trace_mul_ptraceB_channelOf_pureState (F : Matrix ((A × B) × E) ι ℂ) (P : Matrix A A ℂ)
    (ψ : ι → ℂ) :
    trace (P * ptraceB A B (channelOf F (pureState ψ))) =
      trace ((P ⊗ₖ (1 : Matrix E E ℂ)) * margX (regroup (F *ᵥ ψ)) (regroup (F *ᵥ ψ))) := by
  rw [trace_mul_margX, channelOf_pureState, trace_mul_ptraceB, trace_mul_ptraceB,
    trace_mul_pureState_eq]
  simp only [regroup, dotProduct, mulVec, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Pi.star_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq ι] [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem star_regroup_dot (v : (A × B) × E → ℂ) : star (regroup v) ⬝ᵥ regroup v = star v ⬝ᵥ v := by
  simp only [regroup, dotProduct, Pi.star_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq A] [DecidableEq B] [DecidableEq E] in
theorem star_mulVec_dot_of_isometry {F : Matrix ((A × B) × E) ι ℂ} (hF : IsIsometry F)
    (ψ : ι → ℂ) : star (F *ᵥ ψ) ⬝ᵥ (F *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, show Fᴴ * F = 1 from hF, vecMul_one]

end Bridge

section Traces

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem margX_psd (u : X × Y → ℂ) : (margX u u).PosSemidef := by
  rw [margX_eq]; exact posSemidef_self_mul_conjTranspose _

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem margY_psd (u : X × Y → ℂ) : (margY u u).PosSemidef := by
  have : margY u u = (of fun b a => u (a, b) : Matrix Y X ℂ) *
      (of fun b a => u (a, b) : Matrix Y X ℂ)ᴴ := by
    ext b b'
    simp [margY, Matrix.mul_apply, vecMulVec_apply]
  rw [this]; exact posSemidef_self_mul_conjTranspose _

omit [DecidableEq X] [DecidableEq Y] in
theorem trace_margX (u : X × Y → ℂ) : trace (margX u u) = star u ⬝ᵥ u := by
  simp only [margX, trace, diag, ptraceB_apply, vecMulVec_apply, dotProduct, Pi.star_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq X] [DecidableEq Y] in
theorem trace_margY (u : X × Y → ℂ) : trace (margY u u) = star u ⬝ᵥ u := by
  simp only [margY, trace, diag, ptraceA_apply, vecMulVec_apply, dotProduct, Pi.star_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq X] in
/-- A real Born probability of positive operators: the trace is its real part. -/
theorem trace_eq_of_re {P ρ : Matrix X X ℂ} (hP : P.PosSemidef) (hρ : ρ.PosSemidef) {r : ℝ}
    (h : (trace (P * ρ)).re = r) : trace (P * ρ) = r :=
  Complex.ext (by simpa using h) (by simpa using trace_mul_im_eq_zero hP.isHermitian hρ.isHermitian)

end Traces

end NLQC.Core.Broadcast
