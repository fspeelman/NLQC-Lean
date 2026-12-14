module

public import NLQC.Core.PBT.OptimizedPBT

@[expose] public section

/-!
# Covariance of the optimized port-based teleportation protocol

The channel `genChannel ψ_w I` of `NLQC.Core.PBT.OptimizedPBT` is unitarily covariant
(`isUnitarilyCovariant_optPBT`). In the hole picture, `U ⊗ Ū^{⊗N}` on Alice's input and ports
corresponds to `(Ū ⊕ 1)^{⊗N}` on hole words (`aliceConj_mul_portEmbed`): the input is
contracted with the port that holds the hole. This operator commutes with the isotypic
projectors, the induced operators and the port sectors, hence with the frame and the effects
(`commute_aliceConj_optEffect`); the resource operator `O_w` commutes with `Ū^{⊗N}`.
-/

namespace NLQC.RepTheory

open Matrix NLQC.Math NLQC.Core.PortBased Equiv NLQC ClassicalCommunication
open scoped Kronecker ComplexOrder MatrixOrder

variable {α : Type} [Fintype α] [DecidableEq α] {m : ℕ}

set_option hygiene false in
local notation "ρ" => factorPermMat (α := Option α)

set_option hygiene false in
local notation "ι₀" => holeEmbed (α := α) (m := m)

set_option hygiene false in
local notation "π" => factorPermMat (α := α)

/-! ### `W ⊕ 1` on `Option α` -/

/-- `W ⊕ 1`: `W` on the letters, `1` on the hole. -/
def optionLift (W : Matrix α α ℂ) : Matrix (Option α) (Option α) ℂ :=
  Matrix.of fun a b => Option.elim a (Option.elim b 1 fun _ => 0) fun x =>
    Option.elim b 0 fun y => W x y

omit [Fintype α] [DecidableEq α] in
@[simp] theorem optionLift_none_none (W : Matrix α α ℂ) : optionLift W none none = 1 := rfl

omit [Fintype α] [DecidableEq α] in
@[simp] theorem optionLift_none_some (W : Matrix α α ℂ) (y : α) :
    optionLift W none (some y) = 0 := rfl

omit [Fintype α] [DecidableEq α] in
@[simp] theorem optionLift_some_none (W : Matrix α α ℂ) (x : α) :
    optionLift W (some x) none = 0 := rfl

omit [Fintype α] [DecidableEq α] in
@[simp] theorem optionLift_some_some (W : Matrix α α ℂ) (x y : α) :
    optionLift W (some x) (some y) = W x y := rfl

omit [Fintype α] [DecidableEq α] in
theorem conjTranspose_optionLift (W : Matrix α α ℂ) : (optionLift W)ᴴ = optionLift Wᴴ := by
  ext a b
  cases a <;> cases b <;> simp [conjTranspose_apply]

omit [DecidableEq α] in
theorem optionLift_mul (W W' : Matrix α α ℂ) :
    optionLift W * optionLift W' = optionLift (W * W') := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_option]
  cases a <;> cases b <;> simp [Matrix.mul_apply]

omit [Fintype α] in
theorem optionLift_one : optionLift (1 : Matrix α α ℂ) = 1 := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.one_apply]

theorem optionLift_mem_unitaryGroup {W : Matrix α α ℂ} (hW : W ∈ unitaryGroup α ℂ) :
    optionLift W ∈ unitaryGroup (Option α) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_optionLift, optionLift_mul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hW, optionLift_one]

/-- `(W ⊕ 1)^{⊗(m+1)} ι₀ = ι₀ W^{⊗m}`: the rest of port `0` is invariant. -/
theorem kroneckerPi_optionLift_mul_holeEmbed (W : Matrix α α ℂ) :
    kroneckerPi (fun _ : Fin (m + 1) => optionLift W) * ι₀ =
      ι₀ * kroneckerPi (fun _ : Fin m => W) := by
  ext z w
  rw [Matrix.mul_apply, Finset.sum_eq_single (holeCons w), Matrix.mul_apply]
  · simp only [holeEmbed, of_apply, ↓reduceIte, mul_one, kroneckerPi_apply]
    by_cases hz : ∃ a, z = holeCons a
    · obtain ⟨a, rfl⟩ := hz
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, one_mul]
        rw [Fin.prod_univ_succ]
        simp [holeCons_zero, holeCons_succ]
      · intro b _ hb
        simp [holeCons_injective.ne (Ne.symm hb)]
      · simp
    · rw [Finset.sum_eq_zero fun b _ => by simp [show z ≠ holeCons b from fun h => hz ⟨b, h⟩]]
      by_cases h0 : z 0 = none
      · have : ∃ j : Fin m, z j.succ = none := by
          by_contra hall
          push Not at hall
          refine hz ⟨fun j => (z j.succ).get (Option.isSome_iff_ne_none.mpr (hall j)),
            funext fun k => ?_⟩
          cases k using Fin.cases with
          | zero => simp [h0, holeCons_zero]
          | succ j => simp [holeCons_succ]
        obtain ⟨j, hj⟩ := this
        exact Finset.prod_eq_zero (Finset.mem_univ j.succ) (by simp [hj, holeCons_succ])
      · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h0
        exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [ha, holeCons_zero])
  · intro z' _ hz'
    simp [holeEmbed, hz']
  · simp

theorem holeEmbed_conjTranspose_mul_kroneckerPi_optionLift (W : Matrix α α ℂ) :
    ι₀ᴴ * kroneckerPi (fun _ : Fin (m + 1) => optionLift W) =
      kroneckerPi (fun _ : Fin m => W) * ι₀ᴴ := by
  have h := congrArg conjTranspose (kroneckerPi_optionLift_mul_holeEmbed (α := α) (m := m) Wᴴ)
  simpa [conjTranspose_mul, conjTranspose_kroneckerPi, conjTranspose_optionLift] using h

/-- `(W ⊕ 1)^{⊗(m+1)}` commutes with `Ind B` when `B` commutes with `W^{⊗m}`. -/
theorem kroneckerPi_optionLift_mul_holeInd (W : Matrix α α ℂ) {B : Matrix (Fin m → α) (Fin m → α) ℂ}
    (hB : kroneckerPi (fun _ : Fin m => W) * B = B * kroneckerPi (fun _ : Fin m => W)) :
    kroneckerPi (fun _ : Fin (m + 1) => optionLift W) * holeInd B =
      holeInd B * kroneckerPi (fun _ : Fin (m + 1) => optionLift W) := by
  rw [holeInd, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := kroneckerPi_mul_factorPermMat (optionLift W) (swap (0 : Fin (m + 1)) i)
  calc kroneckerPi (fun _ : Fin (m + 1) => optionLift W) *
        (ρ (swap 0 i) * ι₀ * B * ι₀ᴴ * ρ (swap 0 i))
      = ρ (swap 0 i) * (kroneckerPi (fun _ : Fin (m + 1) => optionLift W) * ι₀) * B * ι₀ᴴ *
          ρ (swap 0 i) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1]
        simp only [Matrix.mul_assoc]
    _ = ρ (swap 0 i) * ι₀ * (kroneckerPi (fun _ : Fin m => W) * B) * ι₀ᴴ * ρ (swap 0 i) := by
        rw [kroneckerPi_optionLift_mul_holeEmbed]; simp only [Matrix.mul_assoc]
    _ = ρ (swap 0 i) * ι₀ * B * (ι₀ᴴ * kroneckerPi (fun _ : Fin (m + 1) => optionLift W)) *
          ρ (swap 0 i) := by
        rw [hB, holeEmbed_conjTranspose_mul_kroneckerPi_optionLift]; simp only [Matrix.mul_assoc]
    _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [h1]

theorem kroneckerPi_optionLift_mul_holeSector (W : Matrix α α ℂ) (i : Fin (m + 1)) :
    kroneckerPi (fun _ : Fin (m + 1) => optionLift W) * holeSector i =
      holeSector i * kroneckerPi (fun _ : Fin (m + 1) => optionLift W) := by
  have h1 := kroneckerPi_mul_factorPermMat (optionLift W) (swap (0 : Fin (m + 1)) i)
  rw [holeSector]
  calc kroneckerPi (fun _ : Fin (m + 1) => optionLift W) * (ρ (swap 0 i) * ι₀ * ι₀ᴴ *
        ρ (swap 0 i))
      = ρ (swap 0 i) * (kroneckerPi (fun _ : Fin (m + 1) => optionLift W) * ι₀) * ι₀ᴴ *
          ρ (swap 0 i) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1]
        simp only [Matrix.mul_assoc]
    _ = ρ (swap 0 i) * ι₀ * (ι₀ᴴ * kroneckerPi (fun _ : Fin (m + 1) => optionLift W)) *
          ρ (swap 0 i) := by
        rw [kroneckerPi_optionLift_mul_holeEmbed,
          holeEmbed_conjTranspose_mul_kroneckerPi_optionLift]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [h1]

theorem kroneckerPi_optionLift_mul_gramWeightOp (W : Matrix α α ℂ)
    (z : (m + 1).Partition → m.Partition → ℝ) :
    kroneckerPi (fun _ : Fin (m + 1) => optionLift W) * gramWeightOp z =
      gramWeightOp z * kroneckerPi (fun _ : Fin (m + 1) => optionLift W) := by
  rw [gramWeightOp, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun mu _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, gramBlock, ← Matrix.mul_assoc,
    ← isotypicProj_mul_kroneckerPi_comm, Matrix.mul_assoc,
    kroneckerPi_optionLift_mul_holeInd W (isotypicProj_mul_kroneckerPi_comm mu W).symm,
    Matrix.mul_assoc]

/-! ### `U ⊗ Ū^{⊗N}` in the hole picture -/

/-- `U ⊗ Ū^{⊗N}` on the columns of port `0`: `𝒰 J₀ = J₀ Ū^{⊗m}`. -/
theorem aliceConj_mul_portEmbedHead {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) :
    aliceConj (N := m + 1) U * portEmbedHead (α := α) (m := m) =
      portEmbedHead * kroneckerPi (fun _ : Fin m => U.map star) := by
  ext p w
  have hl : (aliceConj (N := m + 1) U * portEmbedHead (α := α) (m := m)) p w =
      (∑ c, U p.1 c * star (U (p.2 0) c)) * ∏ j : Fin m, star (U (p.2 j.succ) (w j)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (Fin.cons c w)]
    · rw [aliceConj_apply, Fin.prod_univ_succ]
      simp only [portEmbedHead, of_apply, ↓reduceIte, mul_one, Fin.cons_zero, Fin.cons_succ]
      ring
    · intro b _ hb
      simp [portEmbedHead, hb]
    · simp
  have hr : (portEmbedHead (α := α) (m := m) * kroneckerPi (fun _ : Fin m => U.map star)) p w =
      if p.1 = p.2 0 then ∏ j : Fin m, star (U (p.2 j.succ) (w j)) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.tail p.2)]
    · have hp : (p.2 = Fin.cons p.1 (Fin.tail p.2)) ↔ p.1 = p.2 0 := by
        rw [fun_succ_eq_iff]
        simp [eq_comm]
      have e1 : portEmbedHead (α := α) (m := m) p (Fin.tail p.2) =
          if p.1 = p.2 0 then 1 else 0 := by
        simp only [portEmbedHead, of_apply]
        exact if_congr hp rfl rfl
      have e2 : kroneckerPi (fun _ : Fin m => U.map star) (Fin.tail p.2) w =
          ∏ j : Fin m, star (U (p.2 j.succ) (w j)) := by
        simp [kroneckerPi_apply, Fin.tail]
      rw [e1, e2]
      split_ifs <;> simp
    · intro b _ hb
      have : ¬ p.2 = Fin.cons p.1 b := by
        intro h
        exact hb (by rw [h]; simp)
      simp [portEmbedHead, this]
    · simp
  rw [hl, hr, sum_mul_star_unitary hU]
  by_cases h : p.1 = p.2 0 <;> simp [h]

theorem kronecker_one_factorPermMat_comm_aliceConj (U : Matrix α α ℂ)
    (σ : Perm (Fin (m + 1))) :
    ((1 : Matrix α α ℂ) ⊗ₖ π σ) * aliceConj (N := m + 1) U =
      aliceConj U * ((1 : Matrix α α ℂ) ⊗ₖ π σ) := by
  unfold aliceConj
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    kroneckerPi_mul_factorPermMat]

/-- **`U ⊗ Ū^{⊗N}` is `(Ū ⊕ 1)^{⊗N}` on hole words**: `𝒰 J = J (Ū ⊕ 1)^{⊗N}`. -/
theorem aliceConj_mul_portEmbed {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) :
    aliceConj (N := m + 1) U * portEmbed (α := α) (m := m) =
      portEmbed * kroneckerPi (fun _ : Fin (m + 1) => optionLift (U.map star)) := by
  have hJ : portEmbed (α := α) (m := m) = ∑ i : Fin (m + 1),
      ((1 : Matrix α α ℂ) ⊗ₖ π (swap 0 i)) * portEmbedHead * ι₀ᴴ * ρ (swap 0 i) := by
    conv_lhs => rw [← portEmbed_mul_holeInd_one]
    rw [holeInd, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← portEmbed_mul_swap_mul_holeEmbed, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [hJ, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := kroneckerPi_mul_factorPermMat (optionLift (U.map star)) (swap (0 : Fin (m + 1)) i)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← kronecker_one_factorPermMat_comm_aliceConj, Matrix.mul_assoc _ (aliceConj U),
    aliceConj_mul_portEmbedHead hU]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (kroneckerPi fun _ : Fin m => U.map star),
    ← holeEmbed_conjTranspose_mul_kroneckerPi_optionLift, Matrix.mul_assoc _ _ (ρ (swap 0 i)), h1]

/-! ### Covariance -/

theorem aliceConj_mul_pbtFrame {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ)
    (z : (m + 1).Partition → m.Partition → ℝ) :
    aliceConj (N := m + 1) U * pbtFrame (α := α) z =
      pbtFrame z * kroneckerPi (fun _ : Fin (m + 1) => optionLift (U.map star)) := by
  rw [pbtFrame, ← Matrix.mul_assoc, aliceConj_mul_portEmbed hU, Matrix.mul_assoc,
    kroneckerPi_optionLift_mul_gramWeightOp, ← Matrix.mul_assoc]

/-- **The effects are invariant**: `𝒰 Eᵢ 𝒰† = Eᵢ` for `𝒰 = U ⊗ Ū^{⊗N}`. -/
theorem aliceConj_mul_optPOVM_mul {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ)
    (z : (m + 1).Partition → m.Partition → ℝ) (i : Fin (m + 1)) :
    aliceConj (N := m + 1) U * optPOVM (α := α) z i * (aliceConj U)ᴴ = optPOVM z i := by
  obtain ⟨V, hVdef⟩ : ∃ V : Matrix (HoleWord α m) (HoleWord α m) ℂ,
      V = kroneckerPi (fun _ : Fin (m + 1) => optionLift (U.map star)) := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a : Matrix (Alice α (m + 1)) (Alice α (m + 1)) ℂ,
      a = aliceConj (N := m + 1) U := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : Matrix (Alice α (m + 1)) (HoleWord α m) ℂ, L = pbtFrame z :=
    ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Matrix (HoleWord α m) (HoleWord α m) ℂ, S = holeSector i :=
    ⟨_, rfl⟩
  have hV : V * Vᴴ = 1 := by
    have := mem_unitaryGroup_iff.mp (kroneckerPi_mem_unitaryGroup (L := Fin (m + 1))
      fun _ => optionLift_mem_unitaryGroup (map_star_mem_unitaryGroup hU))
    rwa [star_eq_conjTranspose, ← hVdef] at this
  have hA : a * aᴴ = 1 := by
    have := mem_unitaryGroup_iff.mp (aliceConj_mem_unitaryGroup (N := m + 1) hU)
    rwa [star_eq_conjTranspose, ← hadef] at this
  have hL : a * L = L * V := by rw [hadef, hLdef, hVdef, aliceConj_mul_pbtFrame hU]
  have hLh : Lᴴ * aᴴ = Vᴴ * Lᴴ := by rw [← conjTranspose_mul, hL, conjTranspose_mul]
  have hS : V * S = S * V := by rw [hVdef, hSdef, kroneckerPi_optionLift_mul_holeSector]
  have h1 : a * (L * S * Lᴴ) * aᴴ = L * S * Lᴴ := by
    calc a * (L * S * Lᴴ) * aᴴ = (a * L) * S * (Lᴴ * aᴴ) := by simp only [Matrix.mul_assoc]
      _ = L * (V * S) * Vᴴ * Lᴴ := by rw [hL, hLh]; simp only [Matrix.mul_assoc]
      _ = L * S * (V * Vᴴ) * Lᴴ := by rw [hS]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]
  have h2 : a * (L * Lᴴ) * aᴴ = L * Lᴴ := by
    calc a * (L * Lᴴ) * aᴴ = (a * L) * (Lᴴ * aᴴ) := by simp only [Matrix.mul_assoc]
      _ = L * (V * Vᴴ) * Lᴴ := by rw [hL, hLh]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]
  rw [← hadef, optPOVM, ← hLdef, ← hSdef, Matrix.mul_add, Matrix.add_mul, h1]
  congr 1
  split_ifs
  · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hA, h2]
  · simp

theorem commute_aliceConj_optEffect {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ)
    (i : Fin (m + 1)) : Commute (aliceConj (N := m + 1) U) (optEffect α m i) :=
  commute_of_mul_mul_conjTranspose_eq (aliceConj_mem_unitaryGroup hU)
    (aliceConj_mul_optPOVM_mul hU _ i)

theorem commute_kroneckerPi_isoComb (W : Matrix α α ℂ) (c : (m + 1).Partition → ℝ) :
    Commute (kroneckerPi fun _ : Fin (m + 1) => W) (isoComb (α := α) c) := by
  unfold Commute SemiconjBy
  rw [isoComb, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, isotypicProj_mul_kroneckerPi_comm]

/-- **The optimized protocol is unitarily covariant**: `𝓔(U X U†) = U 𝓔(X) U†`. -/
theorem isUnitarilyCovariant_optPBT (w : YoungRows (Fintype.card α) (m + 1) → ℝ) :
    IsUnitarilyCovariant (genChannel (optResource w) (optInstrument α m)) :=
  isUnitarilyCovariant_genChannel_opResource _ _ _ _
    (fun _ _ => commute_kroneckerPi_isoComb _ _)
    (fun _ hU i => commute_aliceConj_optEffect hU i)

end NLQC.RepTheory
