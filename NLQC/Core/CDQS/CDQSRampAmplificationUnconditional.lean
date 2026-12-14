module

public import NLQC.Core.CDQS.CDQSRampAmplification
public import NLQC.Math.RampCodeExistence

@[expose] public section

/-!
# CDQS amplification with linear overhead, unconditionally

`NLQC.Math.hasRobustRampCodes_sixteen` proves the coding hypothesis
`HasRobustRampCodes 16 16 34` of `CDQSRampAmplification.lean` (random binary coset codes of
length `16k`, privacy threshold `k + 1`, error `2^{-k}` at crossover `2^{-34}`). Hence, with
polarization depth `J = 2 · 16 + 34 + 1 = 67`:

* `exists_amplified_of_rampCodes_two_mul`: the amplification of `exists_amplified_of_rampCodes`
  before its final weakening, i.e. with errors `2^{-2k}` (half norm);
* `exists_amplified_linear`: from a qubit protocol with CDQS' errors `0.09`, for every `k ≥ 1` a
  `k`-qubit CDQS with errors `2^{-2k}` (half norm) from `6^70 m` instances, `m ≤ 32k`;
  in particular errors `2^{-k}` (`exists_amplified_linear_of_le`) or full-norm errors `2^{-k}`
  (`2 · 2^{-2k} ≤ 2^{-k}`).
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Math NLQC.Core.Broadcast

namespace CDQS

variable {X Y : Type}

/-- **CDQS amplification from robust ramp codes, errors `2^{-2k}`**: as
`exists_amplified_of_rampCodes`, keeping the errors `2^{-2k}` of the `2k` coded one-time-pad
key bits. -/
theorem exists_amplified_of_rampCodes_two_mul {C : CDQS X Y (Fin 2)} {f : X → Y → Bool}
    (hc : C.CorrectC f (9 / 100)) (hs : C.SecureC f (9 / 100)) {c q E : ℕ}
    (hcodes : HasRobustRampCodes c q E) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (C' : CDQS X Y (Fin k → Fin 2)) (m : ℕ), m ≤ c * (2 * k) ∧
      C'.Correct f ((1 / 2) ^ (2 * k)) ∧ C'.Secure f ((1 / 2) ^ (2 * k)) ∧
      resCard C' = resCard C ^ (6 ^ (3 + (2 * q + E + 1)) * m) ∧
      msgCard C' = 2 ^ k * msgCard C ^ (6 ^ (3 + (2 * q + E + 1)) * m) := by
  set J := 2 * q + E + 1 with hJ
  set B := (C.polarIter 3).polarIter J
  obtain ⟨hcB, hsB⟩ := polarBit_correct_secure hc hs J
  obtain ⟨hJE, hJq⟩ := polarDepth_bounds q E
  obtain ⟨n, d, R, _, _, _, enc, dec, hkn, hnc, hnq, hcode⟩ := hcodes (2 * k) (by omega)
  set P := (B.bitPow n).randPre enc
  set t : ℝ := (1 / 2) ^ (2 * q)
  have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hcP : P.CorrectC f ((1 / 2) ^ (2 * k)) := hcB.rampCode hJE hcode
  have hsP : P.SecureC f (2 ^ (n + 1) * t ^ d) := hsB.rampCode hJq ht1 hcode
  -- the security error is at most `2^{-(n+1)} ≤ 2^{-2k}`
  have hsec : 2 ^ (n + 1) * t ^ d ≤ ((1 : ℝ) / 2) ^ (2 * k) := by
    have h1 : t ^ d ≤ ((1 : ℝ) / 2) ^ (2 * (n + 1)) := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    have h2 : (2 : ℝ) ^ (n + 1) * ((1 : ℝ) / 2) ^ (2 * (n + 1)) = (1 / 2) ^ (n + 1) := by
      have h22 : (2 : ℝ) ^ (n + 1) * (1 / 2) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
      rw [two_mul, pow_add ((1 : ℝ) / 2), ← mul_assoc, h22, one_mul]
    have h3 : ((1 : ℝ) / 2) ^ (n + 1) ≤ (1 / 2) ^ (2 * k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hkn
    calc 2 ^ (n + 1) * t ^ d ≤ 2 ^ (n + 1) * ((1 : ℝ) / 2) ^ (2 * (n + 1)) := by gcongr
      _ ≤ _ := by rw [h2]; exact h3
  have hcard : Fintype.card (ZMod (2 ^ k) × ZMod (2 ^ k)) =
      Fintype.card (Fin (2 * k) → Fin 2) := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ]
    rw [← pow_add, two_mul]
  have hcardQ : Fintype.card (ZMod (2 ^ k)) = Fintype.card (Fin k → Fin 2) := by
    simp [ZMod.card]
  set P' := P.relabelSecret (Fintype.equivOfCardEq hcard)
  set Eb := (clockShiftBasis (2 ^ k)).reindex (Fintype.equivOfCardEq hcardQ)
  refine ⟨otp P' Eb, n + 1, hnc, otp_correct P' Eb (hcP.relabelSecret _),
    otp_secure P' Eb ((hsP.relabelSecret _).mono hsec), ?_, ?_⟩
  · change resCard (B.bitPow n) = _
    rw [resCard_bitPow, resCard_polarIter, resCard_polarIter, ← pow_mul, ← pow_mul]
    ring
  · have : msgCard (otp P' Eb) = Fintype.card (Fin k → Fin 2) * msgCard (B.bitPow n) := by
      simp only [msgCard, Fintype.card_prod]
      ring
    rw [this, msgCard_bitPow, msgCard_polarIter, msgCard_polarIter, ← pow_mul, ← pow_mul]
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    ring

/-- **CDQS amplification with linear overhead** (unconditional): from a qubit protocol with
CDQS' errors `0.09`, for every `k ≥ 1` a `k`-qubit CDQS with errors `2^{-2k}` (half norm) built
from `6^70 m` instances, `m ≤ 32k`, with the robust ramp codes of
`NLQC.Math.hasRobustRampCodes_sixteen` (`c = q = 16`, `E = 34`, depth `J = 67`). -/
theorem exists_amplified_linear {C : CDQS X Y (Fin 2)} {f : X → Y → Bool}
    (hc : C.CorrectC f (9 / 100)) (hs : C.SecureC f (9 / 100)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (C' : CDQS X Y (Fin k → Fin 2)) (m : ℕ), m ≤ 32 * k ∧
      C'.Correct f ((1 / 2) ^ (2 * k)) ∧ C'.Secure f ((1 / 2) ^ (2 * k)) ∧
      resCard C' = resCard C ^ (6 ^ 70 * m) ∧
      msgCard C' = 2 ^ k * msgCard C ^ (6 ^ 70 * m) := by
  obtain ⟨C', m, hm, hC, hS, hR, hM⟩ :=
    exists_amplified_of_rampCodes_two_mul hc hs hasRobustRampCodes_sixteen hk
  exact ⟨C', m, by omega, hC, hS, hR, hM⟩

/-- `exists_amplified_linear` with errors `2^{-k}`, the form of
`exists_amplified_of_rampCodes`. -/
theorem exists_amplified_linear_of_le {C : CDQS X Y (Fin 2)} {f : X → Y → Bool}
    (hc : C.CorrectC f (9 / 100)) (hs : C.SecureC f (9 / 100)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (C' : CDQS X Y (Fin k → Fin 2)) (m : ℕ), m ≤ 32 * k ∧
      C'.Correct f ((1 / 2) ^ k) ∧ C'.Secure f ((1 / 2) ^ k) ∧
      resCard C' = resCard C ^ (6 ^ 70 * m) ∧
      msgCard C' = 2 ^ k * msgCard C ^ (6 ^ 70 * m) := by
  obtain ⟨C', m, hm, hC, hS, hR, hM⟩ := exists_amplified_linear hc hs hk
  have hkk : ((1 : ℝ) / 2) ^ (2 * k) ≤ (1 / 2) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact ⟨C', m, hm, hC.mono' hkk, hS.mono' hkk, hR, hM⟩

end CDQS

end NLQC.Core
