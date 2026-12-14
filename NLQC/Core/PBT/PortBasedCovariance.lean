module

public import NLQC.Core.PBT.PortBasedTeleportation
public import NLQC.Core.Channels.KrausMaps
public import NLQC.Core.Protocols.Truncation
public import NLQC.Math.KroneckerPi
public import NLQC.Math.UnitaryCovariantMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

@[expose] public section

/-!
# Port-based teleportation is unitarily covariant

For a unitary `U` on the input, `𝒰 = U ⊗ Ū^{⊗N}` (`aliceConj`) fixes every signal `ηᵢ`
(`aliceConj_mul_signal_mul`), hence commutes with the pretty good measurement and its square
roots (`commute_aliceConj_msqrt_pgm`). The Kraus operators of the teleportation channel then
satisfy `Kₖ U = ∑ₗ Vₖₗ U Kₗ` for a unitary `V` on the Kraus labels of each outcome, so
`E(U X U†) = U E(X) U†` (`channel_pgm_covariant`). By `NLQC.Math.exists_eq_smul_add_trace_smul_one`
the channel is depolarizing, `E = p·id + (1 - p)·Tr(·)𝟙/d`, which gives the linear bound
`½‖E - id‖⋄ ≤ 1 - p = d²(1 - F)/(d² - 1) ≤ d²/(N + d² - 1)` (`diamondError_pgm_le_linear`)
instead of `d √(1 - F)`.
-/

namespace NLQC.Core.PortBased

open Matrix NLQC NLQC.Math
open scoped Kronecker ComplexOrder MatrixOrder

variable {α : Type} [Fintype α] [DecidableEq α] {N : ℕ}

/-- `𝒰 = U ⊗ Ū^{⊗N}` on Alice's input and port halves. -/
noncomputable def aliceConj (U : Matrix α α ℂ) : Matrix (Alice α N) (Alice α N) ℂ :=
  U ⊗ₖ kroneckerPi (fun _ : Fin N => U.map star)

omit [Fintype α] [DecidableEq α] in
theorem aliceConj_apply (U : Matrix α α ℂ) (p q : Alice α N) :
    aliceConj U p q = U p.1 q.1 * ∏ m, star (U (p.2 m) (q.2 m)) := by
  simp [aliceConj, kroneckerMap_apply]

theorem sum_mul_star_unitary {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) (c c' : α) :
    ∑ x, U c x * star (U c' x) = if c = c' then 1 else 0 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff.mp hU) c) c'
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.one_apply] at h
  exact h

theorem sum_star_mul_unitary {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) (c c' : α) :
    ∑ x, star (U x c) * U x c' = if c = c' then 1 else 0 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.mp hU) c) c'
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.one_apply] at h
  exact h

theorem map_star_mem_unitaryGroup {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) :
    U.map star ∈ unitaryGroup α ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, map_apply, star_star]
  rw [show (∑ x, star (U a x) * U b x) = ∑ x, U b x * star (U a x) from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, sum_mul_star_unitary hU, Matrix.one_apply]
  simp [eq_comm]

theorem aliceConj_mem_unitaryGroup {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) :
    aliceConj (N := N) U ∈ unitaryGroup (Alice α N) ℂ :=
  kronecker_mem_unitaryGroup hU (kroneckerPi_mem_unitaryGroup fun _ => map_star_mem_unitaryGroup hU)

omit [Fintype α] [DecidableEq α] in
/-- `∏ₘ f m = f i · ∏_{m ≠ i} f m`. -/
theorem prod_eq_mul_prod_ne (i : Fin N) (f : Fin N → ℂ) :
    ∏ m, f m = f i * ∏ m : {m // m ≠ i}, f m := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  congr 1
  exact Finset.prod_subtype _ (fun m => by simp) f

/-- `𝒰 |vᵢ,w⟩` in closed form. -/
theorem aliceConj_mulVec_portVec {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) (i : Fin N)
    (w : Rest α N i) (p : Alice α N) :
    (aliceConj U *ᵥ portVec i w) p =
      if p.2 i = p.1 then ∏ m : {m // m ≠ i}, star (U (p.2 m) (w m)) else 0 := by
  simp only [mulVec, dotProduct, aliceConj_apply, portVec, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [fun c' => prod_eq_mul_prod_ne i (fun m => star (U (p.2 m) (join i c' w m))),
    join_apply_self]
  have hj : ∀ c' (m : {m // m ≠ i}), join i c' w m = w m := fun c' m => join_apply_of_ne _ _ _ m.2
  simp only [hj]
  rw [show (∑ c', U p.1 c' * (star (U (p.2 i) c') * ∏ m : {m // m ≠ i}, star (U (p.2 m) (w m))))
      = (∑ c', U p.1 c' * star (U (p.2 i) c')) * ∏ m : {m // m ≠ i}, star (U (p.2 m) (w m)) by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
  rw [sum_mul_star_unitary hU]
  by_cases h : p.2 i = p.1
  · simp [h]
  · simp [h, Ne.symm h]

omit [DecidableEq α] in
theorem aliceConj_conj_vecMulVec (U : Matrix α α ℂ) (v : Alice α N → ℂ) :
    aliceConj U * vecMulVec v (star v) * (aliceConj U)ᴴ =
      vecMulVec (aliceConj U *ᵥ v) (star (aliceConj U *ᵥ v)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- **The signals are invariant**: `𝒰 ηᵢ 𝒰† = ηᵢ`. -/
theorem aliceConj_mul_signal_mul {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) (i : Fin N) :
    aliceConj U * signal i * (aliceConj U)ᴴ = signal i := by
  rw [signal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  simp only [aliceConj_conj_vecMulVec]
  ext p q
  have hsig := signal_apply (α := α) i p q
  rw [signal, Matrix.smul_apply] at hsig
  rw [Matrix.smul_apply, Matrix.smul_apply, hsig]
  simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, aliceConj_mulVec_portVec hU,
    apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
  have hprod : ∑ w : Rest α N i, (∏ m : {m // m ≠ i}, star (U (p.2 m) (w m))) *
      star (∏ m : {m // m ≠ i}, star (U (q.2 m) (w m))) =
      if rest i p.2 = rest i q.2 then 1 else 0 := by
    simp only [star_prod, star_star, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (m : {m : Fin N // m ≠ i}) (x : α) =>
      star (U (p.2 m) x) * U (q.2 m) x)]
    have : ∀ m : {m // m ≠ i}, (∑ x, star (U (p.2 m) x) * U (q.2 m) x) =
        if p.2 m = q.2 m then 1 else 0 := fun m => by
      rw [show (∑ x, star (U (p.2 m) x) * U (q.2 m) x) = ∑ x, U (q.2 m) x * star (U (p.2 m) x)
        from Finset.sum_congr rfl fun _ _ => mul_comm _ _, sum_mul_star_unitary hU]
      simp [eq_comm]
    simp only [this, Finset.prod_boole, Finset.mem_univ, true_implies]
    congr 1
    exact propext ⟨fun h => funext h, fun h m => congrFun h m⟩
  by_cases h1 : p.2 i = p.1 <;> by_cases h2 : q.2 i = q.1 <;>
    simp only [h1, h2, ↓reduceIte, Finset.sum_const_zero, true_and, false_and, smul_zero]
  rw [hprod]
  split_ifs <;> simp

omit [DecidableEq α] in
theorem commute_of_mul_mul_conjTranspose_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {W M : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ) (h : W * M * Wᴴ = M) : Commute W M := by
  have hWW : Wᴴ * W = 1 := by
    have := mem_unitaryGroup_iff'.mp hW; rwa [star_eq_conjTranspose] at this
  calc W * M = W * M * (Wᴴ * W) := by rw [hWW, Matrix.mul_one]
    _ = M * W := by rw [← Matrix.mul_assoc, h]

theorem commute_aliceConj_signal {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) (i : Fin N) :
    Commute (aliceConj U) (signal i) :=
  commute_of_mul_mul_conjTranspose_eq (aliceConj_mem_unitaryGroup hU)
    (aliceConj_mul_signal_mul hU i)

theorem commute_aliceConj_pgm {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) (i : Fin N) :
    Commute (aliceConj U) (pgm (α := α) i) := by
  have hY : Commute (aliceConj U) (∑ j, signal (α := α) (N := N) j) :=
    Commute.sum_right _ _ _ fun j _ => commute_aliceConj_signal hU j
  have hP : Commute (aliceConj U) (pinvSqrt (∑ j, signal (α := α) (N := N) j)) :=
    (Commute.cfc_real hY.symm _).symm
  have hS : Commute (aliceConj U) (supp (∑ j, signal (α := α) (N := N) j)) :=
    (Commute.cfc_real hY.symm _).symm
  unfold pgm pgmEffect
  refine Commute.add_right (Commute.mul_right (Commute.mul_right hP
    (commute_aliceConj_signal hU i)) hP) (Commute.smul_right (Commute.sub_right
    (Commute.one_right _) hS) _)

theorem commute_aliceConj_msqrt_pgm {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) (i : Fin N) :
    Commute (aliceConj U) (msqrt (pgm (α := α) i)) :=
  (Commute.cfc_real (commute_aliceConj_pgm hU i).symm _).symm

/-- The Kraus operator `K_{i,w,y}` of `channel E`. -/
noncomputable def krausOp (E : Fin N → Matrix (Alice α N) (Alice α N) ℂ) (i : Fin N)
    (w : Rest α N i) (y : Alice α N) : Matrix α α ℂ :=
  Matrix.of fun x c => stine E (x, (⟨i, w⟩, y)) c

/-- `U^{⊗(N-1)}` on the other ports. -/
noncomputable def restPow (U : Matrix α α ℂ) (i : Fin N) : Matrix (Rest α N i) (Rest α N i) ℂ :=
  kroneckerPi fun _ : {m // m ≠ i} => U

/-- **Kraus covariance**: `K_{i,w,y} U = ∑_{w',p} (U^{⊗(N-1)})_{w w'} 𝒰_{y p} U K_{i,w',p}`. -/
theorem krausOp_mul_unitary {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ)
    {E : Fin N → Matrix (Alice α N) (Alice α N) ℂ}
    (hE : ∀ i, Commute (aliceConj U) (msqrt (E i))) (i : Fin N) (w : Rest α N i)
    (y : Alice α N) :
    krausOp E i w y * U = ∑ q : Rest α N i × Alice α N,
      (restPow U i w q.1 * aliceConj U y q.2) • (U * krausOp E i q.1 q.2) := by
  set S := msqrt (E i)
  set W := aliceConj (N := N) U
  set s : ℂ := (((√((Fintype.card α : ℝ) ^ N))⁻¹ : ℝ) : ℂ)
  have hWW : W * Wᴴ = 1 := by
    have := mem_unitaryGroup_iff.mp (aliceConj_mem_unitaryGroup (N := N) hU)
    rwa [star_eq_conjTranspose] at this
  set T := W * S with hTdef
  have hS : S = T * Wᴴ := by
    rw [hTdef, (hE i).eq, Matrix.mul_assoc, hWW, Matrix.mul_one]
  have hSe : ∀ q, S y q = ∑ q', T y q' * star (W q q') := fun q => by
    conv_lhs => rw [hS]
    simp [Matrix.mul_apply, conjTranspose_apply]
  -- the conjugate entries of `𝒰`
  have hWc : ∀ (c' : α) (b : Fin N → α) (q : Alice α N),
      star (W (c', b) q) = star (U c' q.1) * ∏ m, U (b m) (q.2 m) := fun c' b q => by
    simp [W, aliceConj_apply, star_prod]
  ext x c
  simp only [Matrix.mul_apply, krausOp, of_apply, stine, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hP : ∀ (x' : α) (w' : Rest α N i),
      ∏ m, U (join i x w m) (join i x' w' m) = U x x' * restPow U i w w' := fun x' w' => by
    rw [prod_eq_mul_prod_ne i, join_apply_self, join_apply_self]
    congr 1
    simp only [restPow, kroneckerPi_apply]
    exact Finset.prod_congr rfl fun m _ => by rw [join_apply_of_ne _ _ _ m.2,
      join_apply_of_ne _ _ _ m.2]
  have hT : ∀ q, T y q = ∑ p, W y p * msqrt (E i) p q := fun q => by
    simp [hTdef, Matrix.mul_apply, S]
  -- common form
  have hR : ∑ q : Rest α N i × Alice α N, restPow U i w q.1 * W y q.2 *
        ∑ j, U x j * (s * msqrt (E i) q.2 (c, join i j q.1)) =
      s * ∑ j, ∑ w', U x j * restPow U i w w' * T y (c, join i j w') := by
    calc ∑ q : Rest α N i × Alice α N, restPow U i w q.1 * W y q.2 *
          ∑ j, U x j * (s * msqrt (E i) q.2 (c, join i j q.1))
        = ∑ w' : Rest α N i, ∑ p : Alice α N, ∑ j, restPow U i w w' * W y p *
            (U x j * (s * msqrt (E i) p (c, join i j w'))) := by
          rw [Fintype.sum_prod_type]; simp only [Finset.mul_sum]
      _ = ∑ w' : Rest α N i, ∑ j, ∑ p : Alice α N, restPow U i w w' * W y p *
            (U x j * (s * msqrt (E i) p (c, join i j w'))) :=
          Finset.sum_congr rfl fun w' _ => Finset.sum_comm
      _ = ∑ j, ∑ w' : Rest α N i, ∑ p : Alice α N, restPow U i w w' * W y p *
            (U x j * (s * msqrt (E i) p (c, join i j w'))) := Finset.sum_comm
      _ = s * ∑ j, ∑ w', U x j * restPow U i w w' * T y (c, join i j w') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w' _ => ?_
          rw [hT, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
  have hL : ∑ j, s * msqrt (E i) y (j, join i x w) * U j c =
      s * ∑ j, ∑ w', U x j * restPow U i w w' * T y (c, join i j w') := by
    have e1 : ∀ j, s * msqrt (E i) y (j, join i x w) * U j c =
        s * ∑ q' : Alice α N, T y q' * (∏ m, U (join i x w m) (q'.2 m)) *
          (star (U j q'.1) * U j c) := fun j => by
      rw [show msqrt (E i) y (j, join i x w) = S y (j, join i x w) from rfl, hSe]
      simp only [hWc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q' _ => ?_
      ring
    simp only [e1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_star_mul_unitary hU, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
    · simp only [↓reduceIte]
      rw [← sum_join i (fun q2 => T y (c, q2) * ∏ m, U (join i x w m) (q2 m))]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w' _ => ?_
      rw [hP]; ring
    · intro b _ hb; simp [hb]
    · simp
  rw [hL, hR]

omit [DecidableEq α] in
/-- **Unitary freedom of Kraus operators**: if `A_l = ∑_{l'} V_{l l'} B_{l'}` with `V` unitary,
the two Kraus families define the same map. -/
theorem sum_mul_mul_conjTranspose_eq_of_mix {L κ : Type} [Fintype L] [DecidableEq L]
    (A B : L → Matrix κ α ℂ) {V : Matrix L L ℂ} (hV : V ∈ unitaryGroup L ℂ)
    (h : ∀ l, A l = ∑ l', V l l' • B l') (X : Matrix α α ℂ) :
    ∑ l, A l * X * (A l)ᴴ = ∑ l, B l * X * (B l)ᴴ := by
  have hV' : ∀ c c', ∑ x, star (V x c) * V x c' = if c = c' then 1 else 0 := by
    intro c c'
    have h1 := congrFun (congrFun (mem_unitaryGroup_iff'.mp hV) c) c'
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.one_apply] at h1
    exact h1
  simp only [h, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  calc ∑ l, ∑ l'', ∑ l', (star (V l l'') * V l l') • (B l' * X * (B l'')ᴴ)
      = ∑ l'', ∑ l', (∑ l, star (V l l'') * V l l') • (B l' * X * (B l'')ᴴ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l'' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [Finset.sum_smul]
    _ = ∑ l, B l * X * (B l)ᴴ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l' _ => ?_
        simp only [hV', ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]

theorem channel_eq_sum_krausOp (E : Fin N → Matrix (Alice α N) (Alice α N) ℂ)
    (X : Matrix α α ℂ) :
    channel E X = ∑ i, ∑ q : Rest α N i × Alice α N,
      krausOp E i q.1 q.2 * X * (krausOp E i q.1 q.2)ᴴ := by
  rw [channel, channelOf_eq_krausSum, krausSum_apply, sum_krausLabel]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- **Covariance**: if `𝒰` commutes with every `√Eᵢ`, then `E(U X U†) = U E(X) U†`. -/
theorem channel_covariant {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ)
    {E : Fin N → Matrix (Alice α N) (Alice α N) ℂ}
    (hE : ∀ i, Commute (aliceConj U) (msqrt (E i))) (X : Matrix α α ℂ) :
    channel E (U * X * Uᴴ) = U * channel E X * Uᴴ := by
  rw [channel_eq_sum_krausOp, channel_eq_sum_krausOp, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  have hV : restPow U i ⊗ₖ aliceConj (N := N) U ∈ unitaryGroup (Rest α N i × Alice α N) ℂ :=
    kronecker_mem_unitaryGroup (kroneckerPi_mem_unitaryGroup fun _ => hU)
      (aliceConj_mem_unitaryGroup hU)
  have key := sum_mul_mul_conjTranspose_eq_of_mix
    (fun q : Rest α N i × Alice α N => krausOp E i q.1 q.2 * U)
    (fun q => U * krausOp E i q.1 q.2) hV
    (fun q => by rw [krausOp_mul_unitary hU hE]; rfl) X
  simp only [conjTranspose_mul, Matrix.mul_assoc] at key ⊢
  exact key

theorem isUnitarilyCovariant_channel_pgm :
    IsUnitarilyCovariant (channel (pgm (α := α) (N := N))) :=
  fun _ hU X => channel_covariant hU (fun i => commute_aliceConj_msqrt_pgm hU i) X

/-! ### Depolarizing form and the linear diamond bound -/

/-- Stinespring matrix of the completely depolarizing channel `X ↦ Tr(X) 𝟙/d`:
`|c⟩ ↦ d^{-1/2} ∑ₐ |a⟩ ⊗ |a, c⟩`. -/
noncomputable def depStine (α : Type) [Fintype α] [DecidableEq α] : Matrix (α × (α × α)) α ℂ :=
  Matrix.of fun q c => if q.2 = (q.1, c) then (((√(Fintype.card α : ℝ))⁻¹ : ℝ) : ℂ) else 0

omit [DecidableEq α] in
theorem depStine_sq :
    (((√(Fintype.card α : ℝ))⁻¹ : ℝ) : ℂ) * (((√(Fintype.card α : ℝ))⁻¹ : ℝ) : ℂ) =
      ((Fintype.card α : ℂ))⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; rfl

theorem isIsometry_depStine [Nonempty α] : IsIsometry (depStine α) := by
  have hd : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold IsIsometry
  ext c c'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hx : ∀ x : α, ∑ e : α × α, (depStine α)ᴴ c (x, e) * depStine α (x, e) c' =
      if c = c' then ((Fintype.card α : ℂ))⁻¹ else 0 := fun x => by
    rw [Finset.sum_eq_single (x, c)]
    · simp only [conjTranspose_apply, depStine, of_apply, ↓reduceIte, Prod.mk.injEq, true_and]
      by_cases h : c = c'
      · subst h
        simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        exact depStine_sq
      · simp [h]
    · intro e _ he
      simp [conjTranspose_apply, depStine, he]
    · simp
  simp only [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Matrix.one_apply]
  split_ifs
  · field_simp
  · simp

theorem channelOf_depStine (X : Matrix α α ℂ) :
    channelOf (depStine α) X = ((Fintype.card α : ℂ)⁻¹ * trace X) • (1 : Matrix α α ℂ) := by
  ext x y
  simp only [channelOf_apply, ptraceB_apply, Matrix.mul_apply, conjTranspose_apply, depStine, of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, trace, diag]
  set t : ℂ := (((√(Fintype.card α : ℝ))⁻¹ : ℝ) : ℂ) with ht
  have ht2 : t * star t = ((Fintype.card α : ℂ))⁻¹ := by
    rw [ht, Complex.star_def, Complex.conj_ofReal]; exact depStine_sq
  have h1 : ∀ (e : α × α) (j : α), (∑ j₁, (if e = (x, j₁) then t else 0) * X j₁ j) =
      if e.1 = x then t * X e.2 j else 0 := fun e j => by
    rw [Finset.sum_eq_single e.2]
    · by_cases h : e.1 = x
      · have : e = (x, e.2) := Prod.ext h rfl
        simp [h, ← this]
      · have : e ≠ (x, e.2) := fun h' => h (by rw [h'])
        simp [h, this]
    · intro c _ hc
      have : e ≠ (x, c) := fun h' => hc (by rw [h'])
      simp [this]
    · simp
  have h2 : ∀ e : α × α, (∑ j, (if e.1 = x then t * X e.2 j else 0) *
      star (if e = (y, j) then t else 0)) =
      if e.1 = x ∧ e.1 = y then (t * star t) * X e.2 e.2 else 0 := fun e => by
    rw [Finset.sum_eq_single e.2]
    · by_cases hx : e.1 = x <;> by_cases hy : e.1 = y
      · have : e = (y, e.2) := Prod.ext hy rfl
        have hxy : x = y := hx.symm.trans hy
        simp [hx, ← this, hxy]; ring
      · have : e ≠ (y, e.2) := fun h' => hy (by rw [h'])
        have hxy : ¬x = y := fun h => hy (hx.trans h)
        simp [hx, this, hxy]
      · simp [hx]
      · simp [hx]
    · intro c _ hc
      have : e ≠ (y, c) := fun h' => hc (by rw [h'])
      simp [this]
    · simp
  simp only [h1, h2, Fintype.sum_prod_type, ht2]
  by_cases hxy : x = y
  · subst hxy
    simp [Finset.mul_sum]
  · have : ∀ a : α, ¬(a = x ∧ a = y) := fun a h => hxy (h.1.symm.trans h.2)
    simp [this, hxy]

/-- The entanglement fidelity of `X ↦ p X + r Tr(X) 𝟙` is `Re(p + r/d)`. -/
theorem scoreU_one_of_eq [Nonempty α] {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ} {p r : ℂ}
    (h : ∀ X, Φ X = p • X + (r * trace X) • (1 : Matrix α α ℂ)) :
    scoreU (1 : Matrix α α ℂ) Φ = (p + r / Fintype.card α).re := by
  have hd : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hdiag : ∀ a b : α, Φ (single a b 1) a b = p + (if a = b then r else 0) := by
    intro a b
    rw [h, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      single_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp [trace_single_eq_same]
    · simp [hab, trace_single_eq_of_ne a b (1 : ℂ) hab]
  have hsum : ∀ M : Matrix (α × α) (α × α) ℂ, (∑ q₁ : α × α, ∑ q₂ : α × α,
      star ((1 : Matrix α α ℂ) q₁.1 q₁.2) * M q₁ q₂ * (1 : Matrix α α ℂ) q₂.1 q₂.2) =
      ∑ a, ∑ b, M (a, a) (b, b) := fun M => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  unfold scoreU
  rw [hsum]
  simp only [choiMatrix_apply, hdiag, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  congr 1
  field_simp

/-- **Port-based teleportation with the pretty good measurement is depolarizing**:
`E = p·id + (1 - p)·Tr(·)𝟙/d` with real `p`, and `F = p + (1 - p)/d²`. -/
theorem exists_depolarizing_pgm [Nonempty α] (hd : 1 < Fintype.card α) (hN : 0 < N) :
    ∃ p : ℝ, (∀ X, channel (pgm (α := α) (N := N)) X =
        (p : ℂ) • X + (((1 - p) / Fintype.card α : ℝ) * trace X) • (1 : Matrix α α ℂ)) ∧
      scoreU (1 : Matrix α α ℂ) (channel (pgm (α := α) (N := N))) =
        p + (1 - p) / (Fintype.card α : ℝ) ^ 2 := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hd
  obtain ⟨p, r, hpr⟩ := exists_eq_smul_add_trace_smul_one
    (isUnitarilyCovariant_channel_pgm (α := α) (N := N)) hab
  have hdc : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  -- trace preservation: `p + r d = 1`
  have hTP : p + r * Fintype.card α = 1 := by
    have h := (isChannel_channel (posSemidef_pgm (α := α) (N := N)) sum_pgm).trace_eq
      (single a a 1)
    rw [hpr, trace_add, trace_smul, trace_smul, trace_one, trace_single_eq_same, smul_eq_mul,
      smul_eq_mul] at h
    simpa [mul_comm] using h
  -- `p` is real: the Choi matrix is Hermitian
  have hreal : (starRingEnd ℂ) p = p := by
    have hH := (posSemidef_choiMatrix_channelOf (stine (pgm (α := α) (N := N)))).isHermitian
    have e := congrFun (congrFun hH (a, a)) (b, b)
    rw [conjTranspose_apply] at e
    change star (choiMatrix (channel pgm) (b, b) (a, a)) = choiMatrix (channel pgm) (a, a) (b, b)
      at e
    simp only [choiMatrix_apply, hpr, Matrix.add_apply, Matrix.smul_apply, single_apply,
      smul_eq_mul, trace_single_eq_of_ne a b (1 : ℂ) hab,
      trace_single_eq_of_ne b a (1 : ℂ) (Ne.symm hab), Matrix.one_apply, hab,
      Ne.symm hab, and_self, ↓reduceIte, mul_one, mul_zero, add_zero, star_mul',
      Complex.star_def, map_inv₀, map_natCast] at e
    exact mul_left_cancel₀ (inv_ne_zero hdc) e
  set p' : ℝ := p.re
  have hp : p = (p' : ℂ) := Complex.ext rfl (by
    have := congrArg Complex.im hreal; simp at this; simp [p']; linarith)
  have hr : r = (((1 - p') / Fintype.card α : ℝ) : ℂ) := by
    push_cast
    rw [← hp, eq_div_iff hdc]
    linear_combination hTP
  refine ⟨p', fun X => by rw [hpr, hp, hr], ?_⟩
  rw [scoreU_one_of_eq hpr, hp, hr,
    show ((Fintype.card α : ℂ)) = ((Fintype.card α : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_div, ← Complex.ofReal_add, Complex.ofReal_re]
  have hd : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem diamondNorm_depStine_sub_le [Nonempty α] :
    diamondNorm (channelOf (depStine α) - adConj (1 : Matrix α α ℂ)) ≤ 2 := by
  have h1 : diamondNorm (channelOf (depStine α)) ≤ 1 := by
    have := diamondNorm_channelOf_le_of_gram (t := 1) zero_le_one
      (F := depStine α) (by rw [isIsometry_depStine]; simp)
    exact_mod_cast this
  have h2 : diamondNorm (adConj (1 : Matrix α α ℂ)) ≤ 1 :=
    diamondNorm_adConj_le_one (by simp [IsIsometry])
  rw [sub_eq_add_neg]
  refine (diamondNorm_add_le _ _).trans ?_
  rw [diamondNorm_neg]
  linarith

/-- **Linear diamond bound** (covariance): with the pretty good measurement and `d ≥ 2`,
`½‖E - id‖⋄ ≤ 1 - p = d²(1 - F)/(d² - 1)`, where `E = p·id + (1 - p)·Tr(·)𝟙/d`. -/
theorem diamondError_pgm_le_one_sub [Nonempty α] (hd : 1 < Fintype.card α) (hN : 0 < N) :
    ∃ p : ℝ, scoreU (1 : Matrix α α ℂ) (channel (pgm (α := α) (N := N))) =
        p + (1 - p) / (Fintype.card α : ℝ) ^ 2 ∧
      0 ≤ 1 - p ∧ diamondError (channel (pgm (α := α) (N := N))) (adConj 1) ≤ 1 - p := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨p, hΦ, hF⟩ := exists_depolarizing_pgm (α := α) hd hN
  have hD : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hd
  have hd2 : (1 : ℝ) < (Fintype.card α : ℝ) ^ 2 := by nlinarith
  have hdc : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hle1 : scoreU (1 : Matrix α α ℂ) (channel (pgm (α := α) (N := N))) ≤ 1 :=
    scoreU_le_one (by simp [IsIsometry]) (isIsometry_stine posSemidef_pgm sum_pgm)
  have hp1 : 0 ≤ 1 - p := by
    rw [hF] at hle1
    have : (1 - p) * (1 - 1 / (Fintype.card α : ℝ) ^ 2) ≥ 0 := by
      have e : (1 - p) * (1 - 1 / (Fintype.card α : ℝ) ^ 2) =
          1 - (p + (1 - p) / (Fintype.card α : ℝ) ^ 2) := by ring
      linarith
    have hpos : 0 < 1 - 1 / (Fintype.card α : ℝ) ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; exact hd2
    exact nonneg_of_mul_nonneg_left this hpos
  refine ⟨p, hF, hp1, ?_⟩
  have hdiff : channel (pgm (α := α) (N := N)) - adConj (1 : Matrix α α ℂ) =
      (((1 - p : ℝ)) : ℂ) • (channelOf (depStine α) - adConj (1 : Matrix α α ℂ)) := by
    ext X : 1
    rw [LinearMap.sub_apply, hΦ, LinearMap.smul_apply, LinearMap.sub_apply, channelOf_depStine,
      adConj_apply]
    simp only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  unfold diamondError
  rw [hdiff, diamondNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp1]
  have := diamondNorm_depStine_sub_le (α := α)
  nlinarith

/-- **Port-based teleportation, linear diamond bound**: `½‖E - id‖⋄ ≤ d²/(N + d² - 1)` for
`d ≥ 2` (full diamond norm `≤ 2d²/(N + d² - 1)`), improving the `√N` decay of
`diamondError_pgm_le`. -/
theorem diamondError_pgm_le_linear [Nonempty α] (hd : 1 < Fintype.card α) (hN : 0 < N) :
    diamondError (channel (pgm (α := α) (N := N))) (adConj (1 : Matrix α α ℂ)) ≤
      (Fintype.card α : ℝ) ^ 2 / (N + (Fintype.card α : ℝ) ^ 2 - 1) := by
  obtain ⟨p, hF, hp1, hdia⟩ := diamondError_pgm_le_one_sub (α := α) (N := N) hd hN
  have hFge := scoreU_pgm_ge (α := α) hN
  rw [hF] at hFge
  set D : ℝ := (Fintype.card α : ℝ) ^ 2
  have hD : 1 < D := by
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hd
    simp only [D]; nlinarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) + D - 1 := by linarith
  refine hdia.trans ?_
  rw [le_div_iff₀ hpos]
  -- `(1 - p)(D - 1)/D ≤ 1 - N/(N + D - 1) = (D - 1)/(N + D - 1)`
  have h1 : (1 - p) * (D - 1) / D ≤ (D - 1) / (N + D - 1) := by
    have e1 : (1 - p) * (D - 1) / D = 1 - (p + (1 - p) / D) := by field_simp; ring
    have e2 : (D - 1) / (N + D - 1) = 1 - N / (N + D - 1) := by field_simp; ring
    rw [e1, e2]; linarith
  rw [div_le_div_iff₀ (by linarith) hpos] at h1
  nlinarith

end NLQC.Core.PortBased
