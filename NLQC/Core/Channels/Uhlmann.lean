module

public import NLQC.Core.Protocols.FidelityBounds
public import NLQC.Core.Protocols.SchmidtMassBounds
public import NLQC.Math.LinearAlgebra.IsometricCompletion

@[expose] public section

/-!
# Powers–Størmer, Uhlmann's theorem and purification distance
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Math NLQC.Core.Broadcast
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

/-! ### Powers–Størmer -/

section PowersStormer

variable {n : Type} [Fintype n] [DecidableEq n]

theorem trace_conj_unitary {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (M : Matrix n n ℂ) :
    trace (Uᴴ * M * U) = trace M := by
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- **Powers–Størmer**: for `A, B ≥ 0`, `Re Tr (A - B)² ≤ ‖A² - B²‖₁`. -/
theorem re_trace_sub_mul_sub_le_traceNorm {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : (trace ((A - B) * (A - B))).re ≤ traceNorm (A * A - B * B) := by
  have hS : (A - B).IsHermitian := hA.isHermitian.sub hB.isHermitian
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix n n ℂ, U = (hS.eigenvectorUnitary : Matrix n n ℂ) := ⟨_, rfl⟩
  have hU1 : Uᴴ * U = 1 := by
    rw [hUdef, ← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hU2 : U * Uᴴ = 1 := by
    rw [hUdef, ← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  obtain ⟨lam, hlamdef⟩ : ∃ lam : n → ℝ, lam = hS.eigenvalues := ⟨_, rfl⟩
  have hdiag : Uᴴ * (A - B) * U = diagonal (fun i => (lam i : ℂ)) := by
    have h := hS.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at h
    simp only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] at h
    rw [hUdef, hlamdef]
    exact h
  obtain ⟨A', hA'def⟩ : ∃ A' : Matrix n n ℂ, A' = Uᴴ * A * U := ⟨_, rfl⟩
  obtain ⟨B', hB'def⟩ : ∃ B' : Matrix n n ℂ, B' = Uᴴ * B * U := ⟨_, rfl⟩
  have hA' : A'.PosSemidef := by rw [hA'def]; exact hA.conjTranspose_mul_mul_same U
  have hB' : B'.PosSemidef := by rw [hB'def]; exact hB.conjTranspose_mul_mul_same U
  have hAB : A' - B' = diagonal (fun i => (lam i : ℂ)) := by
    rw [← hdiag, hA'def, hB'def, Matrix.mul_sub, Matrix.sub_mul]
  have hre : ∀ i, (lam i : ℂ) = A' i i - B' i i := fun i => by
    have := congrFun (congrFun hAB i) i
    simp only [Matrix.sub_apply, diagonal_apply_eq] at this
    exact this.symm
  have ha : ∀ i, 0 ≤ (A' i i).re ∧ (A' i i).im = 0 := fun i =>
    ⟨(Complex.nonneg_iff.mp (hA'.diag_nonneg (i := i))).1,
      (Complex.nonneg_iff.mp (hA'.diag_nonneg (i := i))).2.symm⟩
  have hb : ∀ i, 0 ≤ (B' i i).re ∧ (B' i i).im = 0 := fun i =>
    ⟨(Complex.nonneg_iff.mp (hB'.diag_nonneg (i := i))).1,
      (Complex.nonneg_iff.mp (hB'.diag_nonneg (i := i))).2.symm⟩
  have hlam : ∀ i, lam i = (A' i i).re - (B' i i).re := fun i => by
    have := congrArg Complex.re (hre i)
    simpa using this
  -- the sign test
  obtain ⟨sgn, hsgndef⟩ : ∃ sgn : n → ℝ, sgn = fun i => if 0 ≤ lam i then 1 else -1 :=
    ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : Matrix n n ℂ, D = diagonal (fun i => (sgn i : ℂ)) := ⟨_, rfl⟩
  have hsgn : ∀ i, |sgn i| ≤ 1 := fun i => by rw [hsgndef]; dsimp only; split_ifs <;> norm_num
  have hY : opNorm (U * D * Uᴴ) ≤ 1 := by
    have hUn : opNorm U ≤ 1 := (show IsIsometry U from hU1).opNorm_le_one
    have hD : opNorm D ≤ 1 := by rw [hDdef]; exact opNorm_diagonal_le_one sgn hsgn
    calc opNorm (U * D * Uᴴ) ≤ opNorm (U * D) * opNorm Uᴴ := opNorm_mul_le _ _
      _ ≤ (opNorm U * opNorm D) * opNorm Uᴴ :=
          mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
      _ ≤ 1 := by
          rw [opNorm_conjTranspose]
          have := opNorm_nonneg U; have := opNorm_nonneg D
          calc opNorm U * opNorm D * opNorm U ≤ 1 * 1 * 1 := by gcongr
            _ = 1 := by norm_num
  have hDh : Dᴴ = D := by
    rw [hDdef, diagonal_conjTranspose]
    congr 1; ext i; simp
  have hYh : (U * D * Uᴴ)ᴴ = U * D * Uᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hDh, Matrix.mul_assoc]
  -- `Uᴴ (A² - B²) U = A' Λ + Λ B'`
  have hsq : Uᴴ * (A * A - B * B) * U =
      A' * diagonal (fun i => (lam i : ℂ)) + diagonal (fun i => (lam i : ℂ)) * B' := by
    rw [← hdiag, hA'def, hB'def]
    have e1 : A * A - B * B = A * (A - B) + (A - B) * B := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    have e2 : Uᴴ * A * U * (Uᴴ * (A - B) * U) = Uᴴ * (A * (A - B)) * U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul]
    have e3 : Uᴴ * (A - B) * U * (Uᴴ * B * U) = Uᴴ * ((A - B) * B) * U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul]
    rw [e2, e3, e1, Matrix.mul_add, Matrix.add_mul]
  have htest : (frobInner (U * D * Uᴴ) (A * A - B * B)).re =
      ∑ i, sgn i * (lam i * ((A' i i).re + (B' i i).re)) := by
    rw [frobInner_eq_trace, hYh]
    have : trace (U * D * Uᴴ * (A * A - B * B)) = trace (D * (Uᴴ * (A * A - B * B) * U)) := by
      rw [Matrix.mul_assoc, trace_mul_comm, trace_mul_comm D]
      simp only [Matrix.mul_assoc]
    rw [this, hsq, Matrix.mul_add, trace_add, Complex.add_re, hDdef]
    simp only [trace, diag, diagonal_mul, mul_diagonal, Complex.re_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := (ha i).2; have h2 := (hb i).2
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h1, h2]
    ring
  have hsum : (trace ((A - B) * (A - B))).re = ∑ i, lam i ^ 2 := by
    have : trace ((A - B) * (A - B)) = trace ((Uᴴ * (A - B) * U) * (Uᴴ * (A - B) * U)) := by
      rw [← trace_conj_unitary hU2 ((A - B) * (A - B))]
      congr 1
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul]
    rw [this, hdiag, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
  have hterm : ∀ i, lam i ^ 2 ≤ sgn i * (lam i * ((A' i i).re + (B' i i).re)) := fun i => by
    have h1 := (ha i).1; have h2 := (hb i).1; have h3 := hlam i
    rw [hsgndef]
    dsimp only
    split_ifs with h
    · nlinarith
    · nlinarith
  calc (trace ((A - B) * (A - B))).re = ∑ i, lam i ^ 2 := hsum
    _ ≤ ∑ i, sgn i * (lam i * ((A' i i).re + (B' i i).re)) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (frobInner (U * D * Uᴴ) (A * A - B * B)).re := htest.symm
    _ ≤ ‖frobInner (U * D * Uᴴ) (A * A - B * B)‖ := Complex.re_le_norm _
    _ ≤ opNorm (U * D * Uᴴ) * traceNorm (A * A - B * B) :=
        norm_frobInner_le_opNorm_mul_traceNorm _ _
    _ ≤ traceNorm (A * A - B * B) := by
        have := traceNorm_nonneg (A * A - B * B); nlinarith

/-- **Fuchs–van de Graaf** (lower bound, affinity form): for density matrices,
`1 - D(ρ, τ) ≤ Re Tr √ρ √τ`. -/
theorem one_sub_traceDist_le {ρ τ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef)
    (hρ1 : trace ρ = 1) (hτ1 : trace τ = 1) :
    1 - traceDist ρ τ ≤ (trace (msqrt ρ * msqrt τ)).re := by
  have h := re_trace_sub_mul_sub_le_traceNorm (msqrt_psd (σ := ρ)) (msqrt_psd (σ := τ))
  rw [msqrt_mul_self hρ, msqrt_mul_self hτ] at h
  have e : trace ((msqrt ρ - msqrt τ) * (msqrt ρ - msqrt τ)) =
      trace ρ + trace τ - 2 * trace (msqrt ρ * msqrt τ) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, msqrt_mul_self hρ, msqrt_mul_self hτ,
      trace_sub, trace_sub, trace_sub, trace_mul_comm (msqrt τ) (msqrt ρ)]
    ring
  rw [e, hρ1, hτ1] at h
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re] at h
  norm_num at h
  unfold traceDist
  linarith

end PowersStormer

/-! ### Uhlmann's theorem -/

section Uhlmann

variable {X E G : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype G]

theorem supp_mul_pinvSqrt (σ : Matrix X X ℂ) : supp σ * pinvSqrt σ = pinvSqrt σ := by
  rw [supp, pinvSqrt, cfc_mul_cfc]
  congr 1
  ext x
  split_ifs with h
  · simp [h]
  · simp

theorem msqrt_mul_supp {σ : Matrix X X ℂ} (hσ : σ.PosSemidef) : msqrt σ * supp σ = msqrt σ := by
  have h := supp_mul_eq_of_mul_conjTranspose (σ := σ) (M := msqrt σ)
    (by rw [(msqrt_isHermitian σ).eq, msqrt_mul_self hσ])
  have h' := congrArg conjTranspose h
  rwa [conjTranspose_mul, (msqrt_isHermitian σ).eq, (supp_isHermitian (σ := σ)).eq] at h'

theorem supp_mul_msqrt {σ : Matrix X X ℂ} (hσ : σ.PosSemidef) : supp σ * msqrt σ = msqrt σ :=
  supp_mul_eq_of_mul_conjTranspose (by rw [(msqrt_isHermitian σ).eq, msqrt_mul_self hσ])

omit [DecidableEq E] in
/-- The polar factor `V = √ρ⁺ A` of `A`, `ρ = A A†`: `A = √ρ V` and `V V† = Π_ρ`. -/
theorem polar_facts (A : Matrix X E ℂ) :
    A = msqrt (A * Aᴴ) * (pinvSqrt (A * Aᴴ) * A) ∧
      (pinvSqrt (A * Aᴴ) * A) * (pinvSqrt (A * Aᴴ) * A)ᴴ = supp (A * Aᴴ) := by
  have hρ : (A * Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mul_assoc, msqrt_mul_pinvSqrt hρ, supp_mul_eq_of_mul_conjTranspose rfl]
  · rw [conjTranspose_mul, (pinvSqrt_isHermitian (σ := A * Aᴴ)).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc A, ← Matrix.mul_assoc, pinvSqrt_mul_mul_pinvSqrt hρ]

/-- `V† V ≤ 1` for the polar factor. -/
theorem one_sub_polar_conjTranspose_mul_psd (A : Matrix X E ℂ) :
    (1 - (pinvSqrt (A * Aᴴ) * A)ᴴ * (pinvSqrt (A * Aᴴ) * A)).PosSemidef := by
  set V := pinvSqrt (A * Aᴴ) * A
  have hVV := (polar_facts A).2
  have hP : (Vᴴ * V) * (Vᴴ * V) = Vᴴ * V := by
    have hsV : supp (A * Aᴴ) * V = V := by
      simp only [V, ← Matrix.mul_assoc, supp_mul_pinvSqrt]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hVV, hsV]
  have hPh : (Vᴴ * V)ᴴ = Vᴴ * V := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have : 1 - Vᴴ * V = (1 - Vᴴ * V)ᴴ * (1 - Vᴴ * V) := by
    rw [conjTranspose_sub, conjTranspose_one, hPh, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP]
    abel
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

/-- **Uhlmann's theorem** (hard direction, contraction form). For `ρ = A A†` and `τ = B B†`
there is a contraction `K` with `⟨B, A K⟩ = Tr √τ √ρ`. -/
theorem exists_uhlmann_contraction (A : Matrix X E ℂ) (B : Matrix X G ℂ) :
    ∃ K : Matrix E G ℂ, (1 - K * Kᴴ).PosSemidef ∧
      frobInner B (A * K) = trace (msqrt (B * Bᴴ) * msqrt (A * Aᴴ)) := by
  have hρ : (A * Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
  have hτ : (B * Bᴴ).PosSemidef := posSemidef_self_mul_conjTranspose B
  obtain ⟨hA, hVA⟩ := polar_facts A
  obtain ⟨hB, hVB⟩ := polar_facts B
  have hPA := one_sub_polar_conjTranspose_mul_psd A
  obtain ⟨VA, hVAdef⟩ : ∃ V, V = pinvSqrt (A * Aᴴ) * A := ⟨_, rfl⟩
  obtain ⟨VB, hVBdef⟩ : ∃ V, V = pinvSqrt (B * Bᴴ) * B := ⟨_, rfl⟩
  rw [← hVAdef] at hA hVA hPA
  rw [← hVBdef] at hB hVB
  refine ⟨VAᴴ * VB, ?_, ?_⟩
  · have e : 1 - VAᴴ * VB * (VAᴴ * VB)ᴴ =
        (1 - VAᴴ * VA) + VAᴴ * (1 - supp (B * Bᴴ)) * VA := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc VAᴴ VB,
        ← Matrix.mul_assoc VB, hVB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
      abel
    rw [e]
    exact hPA.add ((one_sub_supp_psd hτ).conjTranspose_mul_mul_same VA)
  · have hAK : A * (VAᴴ * VB) = msqrt (A * Aᴴ) * VB := by
      conv_lhs => rw [hA]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc VA, hVA, ← Matrix.mul_assoc, msqrt_mul_supp hρ]
    rw [frobInner_eq_trace, hAK]
    conv_lhs => rw [hB]
    rw [conjTranspose_mul, (msqrt_isHermitian (B * Bᴴ)).eq, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc, Matrix.mul_assoc (msqrt (A * Aᴴ)) VB, hVB, ← Matrix.mul_assoc,
      trace_mul_comm, ← Matrix.mul_assoc, supp_mul_msqrt hτ]

/-- **Purifications with close marginals have a large overlap after an isometry on the
purifying system.** For normalized `A : X → E`, `B : X → G` there is an isometry
`T : E → G ⊕ E` with `Re ⟨B, (A Tᵀ)_G⟩ ≥ 1 - D(A A†, B B†)`. -/
theorem exists_isometry_overlap_ge (A : Matrix X E ℂ) (B : Matrix X G ℂ)
    (hA1 : trace (A * Aᴴ) = 1) (hB1 : trace (B * Bᴴ) = 1) :
    ∃ T : Matrix (G ⊕ E) E ℂ, IsIsometry T ∧
      1 - traceDist (A * Aᴴ) (B * Bᴴ) ≤
        (∑ x, ∑ g, star (B x g) * (A * Tᵀ) x (Sum.inl g)).re := by
  have hρ : (A * Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
  have hτ : (B * Bᴴ).PosSemidef := posSemidef_self_mul_conjTranspose B
  obtain ⟨K, hK, hKF⟩ := exists_uhlmann_contraction A B
  have hC : (1 - (Kᵀ)ᴴ * Kᵀ).PosSemidef := by
    have : 1 - (Kᵀ)ᴴ * Kᵀ = (1 - K * Kᴴ)ᵀ := by
      rw [transpose_sub, transpose_one, transpose_mul]; rfl
    rw [this]
    exact hK.transpose
  obtain ⟨T, hT, htop⟩ := exists_isometric_completion Kᵀ hC
  refine ⟨T, hT, ?_⟩
  have h3 : ∑ x, ∑ g, star (B x g) * (A * Tᵀ) x (Sum.inl g) = frobInner B (A * K) := by
    simp only [frobInner]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ => ?_
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := congrFun (congrFun htop g) e
    simp only [Matrix.submatrix_apply, id, Matrix.transpose_apply] at this
    rw [this]
  have h4 := one_sub_traceDist_le hρ hτ hA1 hB1
  rw [h3, hKF, trace_mul_comm]
  exact h4

/-- **Purifications with close marginals are close up to an isometry on the purifying
system.** For normalized `A : X → E`, `B : X → G` there is an isometry `T : E → G ⊕ E` with
`‖A Tᵀ - (B, 0)‖² ≤ 2 D(A A†, B B†)`. -/
theorem exists_isometry_frob_le (A : Matrix X E ℂ) (B : Matrix X G ℂ)
    (hA1 : trace (A * Aᴴ) = 1) (hB1 : trace (B * Bᴴ) = 1) :
    ∃ T : Matrix (G ⊕ E) E ℂ, IsIsometry T ∧
      ‖A * Tᵀ - Matrix.fromCols B 0‖ ^ 2 ≤ 2 * traceDist (A * Aᴴ) (B * Bᴴ) := by
  obtain ⟨T, hT, hov⟩ := exists_isometry_overlap_ge A B hA1 hB1
  refine ⟨T, hT, ?_⟩
  have hTT : Tᵀ * (Tᵀ)ᴴ = 1 := by
    have e : Tᵀ * (Tᵀ)ᴴ = (Tᴴ * T)ᵀ := by
      ext i j; simp [Matrix.mul_apply, mul_comm]
    rw [e, hT.conjTranspose_mul_self, transpose_one]
  have h1 : ‖A * Tᵀ‖ ^ 2 = 1 := by
    have h := frobInner_self_eq_norm_sq (A * Tᵀ)
    rw [frobInner_eq_trace, trace_mul_comm, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Tᵀ, hTT, Matrix.one_mul, hA1] at h
    exact_mod_cast h.symm
  have h2 : ‖Matrix.fromCols B (0 : Matrix X E ℂ)‖ ^ 2 = 1 := by
    have h := frobInner_self_eq_norm_sq B
    rw [frobInner_eq_trace, trace_mul_comm, hB1] at h
    have e : ‖Matrix.fromCols B (0 : Matrix X E ℂ)‖ ^ 2 = ‖B‖ ^ 2 := by
      rw [frobNorm_sq, frobNorm_sq]
      simp [Fintype.sum_sum_type]
    rw [e]
    exact_mod_cast h.symm
  have h3 : frobInner (Matrix.fromCols B (0 : Matrix X E ℂ)) (A * Tᵀ) =
      ∑ x, ∑ g, star (B x g) * (A * Tᵀ) x (Sum.inl g) := by
    simp only [frobInner, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.zero_apply, star_zero, zero_mul, Finset.sum_const_zero,
      add_zero]
  rw [frobNorm_sub_sq, h1, h2, h3]
  linarith

end Uhlmann

end NLQC.Core
