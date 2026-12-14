module

public import NLQC.Core.Games.CloningRouting

@[expose] public section

/-!
# Prepare-and-measure routing is not `3/4`-sound without pre-shared entanglement

Escolà-Farràs–Colisson Palais–Speelman, arXiv:2410.22157v1, `thm:routing_3/4`, states that the
routing protocol in which the verifier sends one of the BB84 states `|0⟩, |1⟩, |+⟩, |-⟩` and the
receiving verifier measures in its basis is `3/4`-sound against attackers without pre-shared
entanglement. The Bell-test (purified) version is `3/4`-sound
(`NLQC.Core.CloningGame.isGreatest_routingValue_noPE`), but the prepare-and-measure acceptance
is a different test: the BB84 states lie on one great circle, and a phase-covariant cloner
clones all of them with fidelity `1/2 + √2/4 > 3/4`.

* `bb84Fidelity Λ`: the acceptance probability `¼ Σ_φ ⟨φ|Λ(|φ⟩⟨φ|)|φ⟩` of the BB84 test.
* `pcCloner`: the phase-covariant cloner for the `xz` great circle, a symmetric isometry
  `Q → Q ⊗ Q` (`isIsometry_pcCloner`).
* `pcProtocol`: the No-PE attack (Alice clones, keeps one copy and sends the other);
  `pcProtocol_bb84RoutingValue`: its prepare-and-measure value is `1/2 + √2/4`, and
  `exists_noPE_bb84RoutingValue_gt`: some No-PE attack beats `3/4`.
-/

namespace NLQC.Core.CloningGame

open Matrix NLQC NLQC.Math Complex
open scoped ComplexOrder Kronecker

/-- `1/√2`. -/
noncomputable def pmCoeff : ℝ := (√2)⁻¹

theorem pmCoeff_mul_self : pmCoeff * pmCoeff = 1 / 2 := by
  rw [pmCoeff, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

theorem one_half_add_sqrt_two_div_four : (1 + pmCoeff) / 2 = 1 / 2 + √2 / 4 := by
  have h : pmCoeff = √2 / 2 := by
    rw [pmCoeff]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [h]
  ring

/-- The BB84 states `|0⟩, |1⟩, |+⟩, |-⟩`, indexed by (basis, bit). -/
noncomputable def bb84State : Bool × Bool → Fin 2 → ℂ
  | (false, false) => ![1, 0]
  | (false, true) => ![0, 1]
  | (true, false) => ![(pmCoeff : ℂ), (pmCoeff : ℂ)]
  | (true, true) => ![(pmCoeff : ℂ), -(pmCoeff : ℂ)]

/-- **The prepare-and-measure acceptance** of a qubit channel: the BB84 state `φ` is sent and the
output is measured in the basis of `φ`; `¼ Σ_φ ⟨φ|Λ(|φ⟩⟨φ|)|φ⟩`. -/
noncomputable def bb84Fidelity (Λ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    ℝ :=
  (∑ k, (star (bb84State k) ⬝ᵥ (Λ (pureState (bb84State k)) *ᵥ bb84State k)).re) / 4

/-- **The prepare-and-measure routing value** with a uniform choice of the receiving party. -/
noncomputable def bb84RoutingValue (P : ControlledNLQC Unit Bool (Fin 2) Unit (Fin 2) (Fin 2)) :
    ℝ :=
  (bb84Fidelity (P.routeOutput false () false) + bb84Fidelity (P.routeOutput true () true)) / 2

/-- **The phase-covariant cloner for the `xz` great circle**, `(U ⊗ U) V U†` for the equatorial
cloner `V|0⟩ = |00⟩`, `V|1⟩ = (|01⟩ + |10⟩)/√2` and `U = (1 - iX)/√2`. -/
noncomputable def pcCloner : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  let c : ℂ := pmCoeff
  of fun p q => ![![![(1 + c) / 2, -I * (1 - c) / 2], ![-I * c / 2, c / 2]],
    ![![-I * c / 2, c / 2], ![(1 - c) / 2, -I * (1 + c) / 2]]] p.1 p.2 q

theorem pcCloner_symm (a b q : Fin 2) : pcCloner (a, b) q = pcCloner (b, a) q := by
  fin_cases a <;> fin_cases b <;> fin_cases q <;> rfl

theorem isIsometry_pcCloner : IsIsometry pcCloner := by
  have hc : (pmCoeff : ℂ) * pmCoeff = 1 / 2 := by
    rw [← ofReal_mul, pmCoeff_mul_self]
    push_cast
    ring
  have hc' : (starRingEnd ℂ) (pmCoeff : ℂ) = pmCoeff := conj_ofReal _
  have hc2 : (pmCoeff : ℂ) ^ 2 = 1 / 2 := by rw [sq, hc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pcCloner, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      conjTranspose_apply, hc'] <;>
    ring_nf <;>
    simp only [map_ofNat, I_sq, hc2] <;>
    ring

theorem bb84Fidelity_pcCloner :
    bb84Fidelity (ptraceB (Fin 2) (Fin 2) ∘ₗ adConj pcCloner) = (1 + pmCoeff) / 2 := by
  have hc' : (starRingEnd ℂ) (pmCoeff : ℂ) = pmCoeff := conj_ofReal _
  have h2 : pmCoeff ^ 2 = 1 / 2 := by rw [sq, pmCoeff_mul_self]
  have h4 : pmCoeff ^ 4 = 1 / 4 := by
    rw [show pmCoeff ^ 4 = (pmCoeff ^ 2) ^ 2 by ring, h2]
    norm_num
  have h5 : pmCoeff ^ 5 = pmCoeff / 4 := by rw [pow_succ, h4]; ring
  have h6 : pmCoeff ^ 6 = 1 / 8 := by
    rw [show pmCoeff ^ 6 = (pmCoeff ^ 2) ^ 3 by ring, h2]
    norm_num
  simp [bb84Fidelity, bb84State, pcCloner, Fintype.sum_prod_type, Fin.sum_univ_two,
    dotProduct, mulVec, ptraceB_apply, adConj_apply, Matrix.mul_apply, pureState_apply,
    conjTranspose_apply, hc', map_ofNat]
  ring_nf
  simp only [h2, h4, h5, h6]
  ring

/-- The two clones of `pcCloner` have the same reduced channel. -/
theorem ptraceA_comp_adConj_pcCloner :
    ptraceA (Fin 2) (Fin 2) ∘ₗ adConj pcCloner = ptraceB (Fin 2) (Fin 2) ∘ₗ adConj pcCloner := by
  ext Z i j
  simp only [LinearMap.comp_apply, ptraceA_apply, ptraceB_apply, adConj_apply, Matrix.mul_apply,
    conjTranspose_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [pcCloner_symm a i, pcCloner_symm a j]

/-- **The phase-covariant No-PE attack**: Alice applies `pcCloner` to the intercepted qubit,
keeps one clone and sends the other to Bob, who prepares nothing; the receiving party returns
its clone. -/
noncomputable def pcProtocol : ControlledNLQC Unit Bool (Fin 2) Unit (Fin 2) (Fin 2) where
  RA := Unit
  RB := Unit
  KA := Fin 2
  KB := Unit
  MA := Fin 2
  MB := Unit
  EA := Unit
  EB := Unit
  resource _ := 1
  resource_unit := by simp [IsUnitVector]
  encA _ := pcCloner.submatrix id (Equiv.prodPUnit (Fin 2))
  encB _ := 1
  decA _ _ := 1
  decB _ _ := (1 : Matrix (Fin 2) (Fin 2) ℂ).submatrix (Equiv.prodPUnit _) (Equiv.punitProd _)
  encA_isometry _ := isIsometry_pcCloner.submatrix_equiv (Equiv.refl _) _
  encB_isometry _ := isIsometry_one
  decA_isometry _ _ := isIsometry_one
  decB_isometry _ _ := isIsometry_one.submatrix_equiv _ _

theorem pcProtocol_noPE : NoPE pcProtocol :=
  ⟨fun _ => 1, fun _ => 1, show ∑ _ : Unit, Complex.normSq 1 = 1 by simp,
    show ∑ _ : Unit, Complex.normSq 1 = 1 by simp, fun _ => by simp [pcProtocol]⟩

theorem pcProtocol_routeOutput_false (y : Bool) :
    pcProtocol.routeOutput false () y = ptraceB (Fin 2) (Fin 2) ∘ₗ adConj pcCloner := by
  rw [ControlledNLQC.routeOutput_false]
  show channelOf (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ) ∘ₗ channelOf
      ((((pcCloner.submatrix id (Equiv.prodPUnit (Fin 2)) ⊗ₖ
        (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ)) *
          insertResource (Fin 2) Unit (fun _ : Unit × Unit => (1 : ℂ))).submatrix id
            (Equiv.prodUnique (Fin 2) Unit).symm).submatrix
              (exchangeEquiv (Fin 2) (Fin 2) Unit Unit) id) = _
  ext Z i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Finset.sum_ite_eq']

theorem pcProtocol_routeOutput_true (y : Bool) :
    pcProtocol.routeOutput true () y = ptraceB (Fin 2) (Fin 2) ∘ₗ adConj pcCloner := by
  rw [← ptraceA_comp_adConj_pcCloner, ControlledNLQC.routeOutput_true]
  show channelOf ((1 : Matrix (Fin 2) (Fin 2) ℂ).submatrix (Equiv.prodPUnit _)
      (Equiv.punitProd _)) ∘ₗ channelOf
      (((((pcCloner.submatrix id (Equiv.prodPUnit (Fin 2)) ⊗ₖ
        (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ)) *
          insertResource (Fin 2) Unit (fun _ : Unit × Unit => (1 : ℂ))).submatrix id
            (Equiv.prodUnique (Fin 2) Unit).symm).submatrix
              (exchangeEquiv (Fin 2) (Fin 2) Unit Unit) id).submatrix (Equiv.prodComm _ _) id) = _
  ext Z i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **The phase-covariant attack has prepare-and-measure routing value `1/2 + √2/4`.** -/
theorem pcProtocol_bb84RoutingValue : bb84RoutingValue pcProtocol = 1 / 2 + √2 / 4 := by
  rw [bb84RoutingValue, pcProtocol_routeOutput_false, pcProtocol_routeOutput_true,
    bb84Fidelity_pcCloner, ← one_half_add_sqrt_two_div_four]
  ring

/-- **`thm:routing_3/4` fails for the prepare-and-measure protocol**: a routing attack without
pre-shared entanglement passes the BB84 test with probability `1/2 + √2/4 > 3/4`. The
`3/4` bound holds for the Bell test of the purified protocol
(`isGreatest_routingValue_noPE`), which is not equivalent to the BB84 test. -/
theorem exists_noPE_bb84RoutingValue_gt :
    ∃ P : ControlledNLQC Unit Bool (Fin 2) Unit (Fin 2) (Fin 2), NoPE P ∧
      3 / 4 < bb84RoutingValue P := by
  refine ⟨pcProtocol, pcProtocol_noPE, ?_⟩
  rw [pcProtocol_bb84RoutingValue]
  have : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end NLQC.Core.CloningGame
