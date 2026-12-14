module

public import NLQC.Core.PBT.PortBasedCovariance

@[expose] public section

/-!
# Port-based teleportation with a general resource and instrument
-/

namespace NLQC.Core.PortBased

open Matrix NLQC NLQC.Math ClassicalCommunication
open scoped ComplexOrder MatrixOrder

variable {α : Type} [Fintype α] [DecidableEq α] {N : ℕ} {κ ω : Type} [Fintype κ] [Fintype ω]

/-- Environment labels of general port-based teleportation: the outcome `i` with Bob's
discarded ports `w`, and Alice's Kraus label `k` and discarded output `o`. -/
abbrev GenLabel (α : Type) (N : ℕ) (κ ω : Type) : Type := (Σ i : Fin N, Rest α N i) × (κ × ω)

/-- **The Stinespring matrix of general port-based teleportation**: resource `ψ` on
`A' × B'` (Alice's and Bob's port halves), instrument `I` on Alice's input and port halves.
Row `(x, (⟨i, w⟩, (k, o)))`: Bob's port `i` holds `x`, his other ports `w`. -/
noncomputable def genStine (ψ : (Fin N → α) × (Fin N → α) → ℂ)
    (I : FiniteKrausInstrument (Alice α N) ω (Fin N) κ) :
    Matrix (α × GenLabel α N κ ω) α ℂ :=
  of fun p c => ∑ a, I.operator p.2.1.1 p.2.2.1 p.2.2.2 (c, a) * ψ (a, join p.2.1.1 p.1 p.2.1.2)

/-- **General port-based teleportation**: Alice applies the instrument `I` to her input and
her halves of `ψ`, and Bob keeps port `i`. -/
noncomputable def genChannel (ψ : (Fin N → α) × (Fin N → α) → ℂ)
    (I : FiniteKrausInstrument (Alice α N) ω (Fin N) κ) : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ :=
  channelOf (genStine ψ I)

omit [DecidableEq α] in
/-- Sums over the rows of `genStine` as sums over the outcome, Alice's label and Bob's ports. -/
theorem sum_genLabel {M : Type*} [AddCommMonoid M] (g : α × GenLabel α N κ ω → M) :
    ∑ p, g p = ∑ i : Fin N, ∑ ko : κ × ω, ∑ z : Fin N → α, g (z i, (⟨i, rest i z⟩, ko)) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ko _ => ?_
  rw [Finset.sum_comm, ← sum_join i (fun z => g (z i, (⟨i, rest i z⟩, ko)))]
  simp only [join_apply_self, rest_join]

theorem genStine_apply_join (ψ : (Fin N → α) × (Fin N → α) → ℂ)
    (I : FiniteKrausInstrument (Alice α N) ω (Fin N) κ) (i : Fin N) (ko : κ × ω)
    (z : Fin N → α) (c : α) :
    genStine ψ I (z i, (⟨i, rest i z⟩, ko)) c = ∑ a, I.operator i ko.1 ko.2 (c, a) * ψ (a, z) := by
  simp only [genStine, of_apply, join_rest]

/-- `∑_{i,k,o} ⟨o|K_{i,k}|q⟩^* ⟨o|K_{i,k}|q'⟩ = δ_{q q'}`: the instrument is normalized. -/
theorem sum_star_operator_mul (I : FiniteKrausInstrument (Alice α N) ω (Fin N) κ)
    (q q' : Alice α N) :
    ∑ i, ∑ ko : κ × ω, star (I.operator i ko.1 ko.2 q) * I.operator i ko.1 ko.2 q' =
      if q = q' then 1 else 0 := by
  rw [← Matrix.one_apply, ← I.normalized]
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type]

/-- **General port-based teleportation is an isometric dilation** for every normalized
resource `ψ` and every instrument `I`. -/
theorem isIsometry_genStine {ψ : (Fin N → α) × (Fin N → α) → ℂ} (hψ : IsUnitVector ψ)
    (I : FiniteKrausInstrument (Alice α N) ω (Fin N) κ) : IsIsometry (genStine ψ I) := by
  unfold IsIsometry
  ext c' c
  rw [Matrix.mul_apply, sum_genLabel (M := ℂ)]
  simp only [conjTranspose_apply, genStine_apply_join]
  set K := fun (i : Fin N) (ko : κ × ω) (q : Alice α N) => I.operator i ko.1 ko.2 q
  have hK : ∀ q q', ∑ i, ∑ ko, star (K i ko q) * K i ko q' = if q = q' then 1 else 0 :=
    sum_star_operator_mul I
  calc ∑ i : Fin N, ∑ ko : κ × ω, ∑ z : Fin N → α,
        star (∑ a, K i ko (c', a) * ψ (a, z)) * ∑ b, K i ko (c, b) * ψ (b, z)
      = ∑ a, ∑ b, (∑ i : Fin N, ∑ ko : κ × ω, star (K i ko (c', a)) * K i ko (c, b)) *
          ∑ z : Fin N → α, star (ψ (a, z)) * ψ (b, z) := by
        have step : ∀ i ko, ∑ z : Fin N → α,
            star (∑ a, K i ko (c', a) * ψ (a, z)) * ∑ b, K i ko (c, b) * ψ (b, z) =
            ∑ a, ∑ b, star (K i ko (c', a)) * K i ko (c, b) *
              ∑ z : Fin N → α, star (ψ (a, z)) * ψ (b, z) := fun i ko => by
          simp only [star_sum, star_mul', Finset.sum_mul]
          simp only [Finset.mul_sum]
          exact Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
            (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => by ring))
        simp only [step, Finset.sum_mul]
        rw [← Fintype.sum_prod_type' (f := fun i ko => ∑ a, ∑ b, star (K i ko (c', a)) *
          K i ko (c, b) * ∑ z : Fin N → α, star (ψ (a, z)) * ψ (b, z))]
        simp only [← Fintype.sum_prod_type' (f := fun a b => _)]
        exact Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)) _ _
          fun _ => rfl
    _ = ∑ a, ∑ b, (if ((c', a) : Alice α N) = (c, b) then (1 : ℂ) else 0) *
          ∑ z : Fin N → α, star (ψ (a, z)) * ψ (b, z) := by
        simp only [hK]
    _ = (1 : Matrix α α ℂ) c' c := by
        simp only [Matrix.one_apply, Prod.mk.injEq, ite_mul, one_mul, zero_mul]
        by_cases h : c' = c
        · subst h
          simp only [true_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          have h1 := hψ
          unfold IsUnitVector at h1
          rw [Fintype.sum_prod_type] at h1
          rw [← Complex.ofReal_one, ← h1, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Complex.normSq_eq_conj_mul_self]
          rfl
        · simp [h]

theorem isChannel_genChannel {ψ : (Fin N → α) × (Fin N → α) → ℂ} (hψ : IsUnitVector ψ)
    (I : FiniteKrausInstrument (Alice α N) ω (Fin N) κ) : IsChannel (genChannel ψ I) :=
  isChannel_channelOf (isIsometry_genStine hψ I)

/-- The Kraus operator of `genChannel ψ I` at outcome `i`, Bob's discarded ports `w`, Alice's
Kraus label `k` and discarded output `o`. -/
noncomputable def genKraus (ψ : (Fin N → α) × (Fin N → α) → ℂ)
    (I : FiniteKrausInstrument (Alice α N) ω (Fin N) κ) (i : Fin N) (w : Rest α N i) (k : κ)
    (o : ω) : Matrix α α ℂ :=
  of fun x c => ∑ a, I.operator i k o (c, a) * ψ (a, join i x w)

theorem genChannel_eq_sum_genKraus (ψ : (Fin N → α) × (Fin N → α) → ℂ)
    (I : FiniteKrausInstrument (Alice α N) ω (Fin N) κ) (X : Matrix α α ℂ) :
    genChannel ψ I X = ∑ i, ∑ w : Rest α N i, ∑ k, ∑ o,
      genKraus ψ I i w k o * X * (genKraus ψ I i w k o)ᴴ := by
  rw [genChannel, channelOf_eq_krausSum, krausSum_apply, Fintype.sum_prod_type,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-! ### The maximally entangled resource with a POVM -/

/-- The instrument with Kraus operators `√Eᵢ` of a POVM `E`. -/
noncomputable def povmInstrument (E : Fin N → Matrix (Alice α N) (Alice α N) ℂ)
    (hE : ∀ i, (E i).PosSemidef) (hsum : ∑ i, E i = 1) :
    FiniteKrausInstrument (Alice α N) (Alice α N) (Fin N) Unit where
  operator i _ := msqrt (E i)
  normalized := by
    simp only [Fintype.sum_unique, fun i => (msqrt_psd (σ := E i)).isHermitian.eq,
      fun i => msqrt_mul_self (hE i)]
    exact hsum

omit [Fintype α] [DecidableEq α] in
theorem invSqrtCard_fun_eq (γ : Type) [Fintype γ] :
    (invSqrtCard (Fin N → γ) : ℂ) = (((√((Fintype.card γ : ℝ) ^ N))⁻¹ : ℝ) : ℂ) := by
  simp only [invSqrtCard, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- With `ψ = Φ⁺^{⊗N}` and the instrument `√E`, the general Stinespring matrix is the EPR
`stine E` with its environment relabelled. -/
theorem genStine_maxEntangled_povmInstrument (E : Fin N → Matrix (Alice α N) (Alice α N) ℂ)
    (hE : ∀ i, (E i).PosSemidef) (hsum : ∑ i, E i = 1) :
    genStine (maxEntangled (Fin N → α)) (povmInstrument E hE hsum) =
      (stine E).submatrix
        (Equiv.prodCongr (Equiv.refl α)
          (Equiv.prodCongr (Equiv.refl _) (Equiv.punitProd (Alice α N)))) id := by
  ext ⟨x, ⟨i, w⟩, ⟨_, y⟩⟩ c
  simp only [genStine, povmInstrument, maxEntangled, of_apply, submatrix_apply, id,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, Equiv.punitProd_apply, stine,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, invSqrtCard_fun_eq]
  ring

/-- **The EPR PBT channel is a special case**: `channel E` is general port-based
teleportation with the resource `Φ⁺^{⊗N}` and the instrument `√E`. -/
theorem genChannel_maxEntangled_povmInstrument (E : Fin N → Matrix (Alice α N) (Alice α N) ℂ)
    (hE : ∀ i, (E i).PosSemidef) (hsum : ∑ i, E i = 1) :
    genChannel (maxEntangled (Fin N → α)) (povmInstrument E hE hsum) = channel E := by
  rw [genChannel, genStine_maxEntangled_povmInstrument, channelOf_submatrix_env, channel]

end NLQC.Core.PortBased
